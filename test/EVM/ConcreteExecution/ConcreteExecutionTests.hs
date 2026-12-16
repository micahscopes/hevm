{-# LANGUAGE QuasiQuotes #-}
{-# LANGUAGE ImplicitParams #-}

module EVM.ConcreteExecution.ConcreteExecutionTests (tests) where

import Control.Monad (forM_, when)
import Control.Monad.ST (stToIO)
import Control.Monad.State.Strict (execStateT, liftIO)
import Data.Bits (bit, testBit, xor)
import Data.ByteString (ByteString)
import Data.ByteString qualified as BS
import Data.ByteString.Char8 qualified as C8
import System.Environment (lookupEnv)
import Data.Functor ((<&>))
import Data.Maybe (fromMaybe, isNothing, mapMaybe)
import Data.Map qualified as Map
import Data.Set qualified as Set
import Data.String.Here
import Data.Text (Text)
import Data.Text qualified as T
import Data.Tree (flatten)
import Data.Vector qualified as V
import Data.Word (Word64)
import Witch (into, unsafeInto)

import EVM.ABI
import EVM.Assembler (assemble)
import EVM.Concrete qualified as Concrete
import EVM.ConsoleLog (formatConsoleLog)
import EVM.Effects qualified as Effects
import EVM.Exec (vmForEthrunCreation)
import EVM.Expr (maybeLitByteSimp)
import EVM.Fetch qualified as Fetch
import EVM.FrameProofs (resolveWideProofs, wideSigningHash, ClaimFormat(..), FrameBudget(..), FrameSettlement(..), frameBudget, settleFrames, applyFrameSettlement, validateFrameTransaction)
import EVM.RLP qualified as RLP
import EVM.Precompiled (execute)
import EVM.Solidity (solcRuntime)
import EVM.Stepper qualified
import EVM.SymExec
import EVM.Transaction (initTx)
import EVM.Types
import EVM qualified
import EVM (initialContract, makeVm, defaultVMOpts, traceForest)
import EVM.Test.Helpers
import Test.Tasty
import Test.Tasty.HUnit

type SourceCode = Text
type ContractName = Text
type FunctionName = Text
type Args = [AbiValue]
type ExecResult = Either EvmError (Expr Buf)

compileOneContract :: SourceCode -> ContractName -> IO ByteString
compileOneContract sourceCode contractName =
  solcRuntime contractName sourceCode <&> fromMaybe (internalError $ "Contract " <> (show contractName) <> " not present in the given source code")


-- | Set up and run a single contract call, returning the final VM state.
setupAndRunCall :: SourceCode -> ContractName -> FunctionName -> Args -> EVM.Stepper.Stepper Concrete a -> IO a
setupAndRunCall sourceCode contractName functionName abiArgs stepper = do
  runtimeCode <- compileOneContract sourceCode contractName
  let functionSignature = functionName <> "(" <> T.intercalate "," (map (abiTypeSolidity . abiValueType) abiArgs) <> ")"
  let callData = abiMethod functionSignature (AbiTuple $ V.fromList abiArgs)
  let contractWithCode = initialContract (RuntimeCode $ ConcreteRuntimeCode runtimeCode)
  initialVM <- stToIO $ makeVm $ defaultVMOpts
    { contract = contractWithCode
    , calldata = (ConcreteBuf callData, [])
    }
  let withInitializedTransactionVM = EVM.Transaction.initTx initialVM
  let fetcher = Fetch.noRpcConcreteFetcher
  Effects.runApp $ EVM.Stepper.interpret fetcher withInitializedTransactionVM stepper

executeSingleCall :: SourceCode -> ContractName -> FunctionName -> Args -> IO ExecResult
executeSingleCall src name func args = setupAndRunCall src name func args EVM.Stepper.execFully

executeSingleCallVM :: SourceCode -> ContractName -> FunctionName -> Args -> IO (VM Concrete)
executeSingleCallVM src name func args = setupAndRunCall src name func args EVM.Stepper.runFully

frameWithClaims :: VerifiedClaims -> Map.Map W256 W256 -> TransactionFrameContext
frameWithClaims claims parameters = TransactionFrameContext claims parameters
  (V.singleton (FrameInfo 0 0 0 0 0 (VerifyInput mempty) Nothing)) 0 False 0 PendingApproval

runFrameCode :: Maybe TransactionFrameContext -> ByteString -> ByteString -> IO (VM Concrete)
runFrameCode = runFrameCodeWithGas 1000

runFrameCodeWithGas :: Word64 -> Maybe TransactionFrameContext -> ByteString -> ByteString -> IO (VM Concrete)
runFrameCodeWithGas limit context input code = do
  let contractWithCode = initialContract (RuntimeCode (ConcreteRuntimeCode code))
  start <- stToIO $ makeVm $ (defaultVMOpts :: VMOpts Concrete)
    { contract = contractWithCode
    , calldata = (ConcreteBuf input, [])
    , frameContext = context
    , gas = toGas limit
    }
  Effects.runApp $ EVM.Stepper.interpret Fetch.noRpcConcreteFetcher (initTx start)
    EVM.Stepper.runFully

-- Mirror check() in the pinned LeanSphincs.t.sol. All offsets include the selector.
sphincsMutations :: ByteString -> [(String, Bool, ByteString)]
sphincsMutations cd =
  [flipAt (4 + idx `div` 8) (idx `mod` 8) | idx <- [0..1023]]
  <> [ ("low bytes " <> show (mask, pos), False, lowBytes mask pos)
     | mask <- [1..7 :: Int], pos <- Nothing : map Just [8..31]
     , testBit mask 2 || maybe True (>= 20) pos ]
  <> [flipAt (196 + idx) (idx `mod` 8) | idx <- [0..6771]]
  <> [flipAt (196 + counter + idx `div` 8) (idx `mod` 8)
     | counter <- [3760,4664,5568], idx <- [0..31]]
  <> [ ("offset", True, BS.take 132 cd <> word256Bytes 192 <> BS.replicate 32 255 <> BS.drop 164 cd)
     , ("padding", True, replace 6968 (BS.singleton 1))
     , ("trailing", True, BS.snoc cd 1)
     , ("declared short", False, replace 164 (word256Bytes 6771))
     , ("declared long", False, replace 164 (word256Bytes 6773))
     , ("encoded short", False, encodeSig (BS.init sig))
     , ("encoded long", False, encodeSig (BS.snoc sig 0)) ]
  where
    sig = BS.take 6772 (BS.drop 196 cd)
    encodeSig s = BS.take 164 cd <> word256Bytes (unsafeInto (BS.length s)) <> s
      <> BS.replicate (6784 - BS.length s) 0
    replace idx bytes = BS.take idx cd <> bytes <> BS.drop (idx + BS.length bytes) cd
    flipAt idx b = ("bit " <> show (idx,b), False, replace idx (BS.singleton (BS.index cd idx `xor` bit b)))
    lowBytes mask pos = BS.take 4 cd <> field 0 4 20 <> field 1 36 20
      <> BS.take 32 (BS.drop 68 cd) <> field 2 100 8 <> BS.drop 132 cd
      where
        field n start used = BS.pack
          [ if testBit mask n && idx >= used && maybe True (== idx) pos
            then maybe 255 (const 0x5a) pos else BS.index cd (start + idx)
          | idx <- [0..31] ]

tests :: TestTree
tests = testGroup "Concrete execution tests"
  [ testCase "return-updated-input-argument" $ expectValue (AbiUInt 8 3) =<< executeSingleCall simpleUncheckedArithmeticExample "C" "a" [AbiUInt 8 1]
  , testCase "silent-overflow-in-unchecked-arithmetic" $ expectValue (AbiUInt 8 245) =<< executeSingleCall simpleUncheckedArithmeticExample "C" "a" [AbiUInt 8 250]
  , testCase "revert-on-arithmetic-overflow" $ expectRevert =<< executeSingleCall simpleCheckedArithmeticExample "C" "a" [AbiUInt 8 250]
  , testCase "unaligned-mload-survives-overwrite" $ do
      let original = AbiBytes 32 (BS.pack [0..31])
          replacement = AbiBytes 32 (BS.pack [32..63])
      res <- executeSingleCall unalignedMemoryExample "C" "overwrite" [original, replacement]
      expectValue (AbiTuple (V.fromList [replacement, original])) res
  , testCase "byte-index-counts-from-the-most-significant-byte" $ do
      let input = word (BS.pack [1..32])
          bytesAt = map (`Concrete.byteAt` input)
      assertEqual "all four limbs" [1..32] (bytesAt [0..31])
      assertEqual "out-of-range indexes" (replicate 5 0)
        (bytesAt [32, bit 64, bit 128, bit 192, maxBound])
  , testCase "frame claim encodings and TXPARAM selectors" $ do
      let fixed = frameWithClaims (FixedClaims (Set.singleton (0x81a1, 0x12, 0x5a))) params
          claim = BS.pack [32, 32] <> word256Bytes 0x12 <> word256Bytes 0x5a
          variable = frameWithClaims (VariableClaims (Set.singleton (0x81a1, claim))) params
          params = Map.singleton 0x08 0x5a
          legacy = BS.pack [0x60, 8, 0xb0, 0x60, 0x12, 0x61, 0x81, 0xa1, 0xb4]
          copyClaim = BS.pack [0x60, 66, 0x5f, 0x5f, 0x37]
          lookupClaim = BS.pack [0x60, 66, 0x5f, 0x61, 0x81, 0xa1, 0xb4]
          expectStack label expected vm = do
            case vm.result of
              Just (VMSuccess _) -> pure ()
              other -> assertFailure ("expected success, got " <> show other)
            assertEqual label [expected] vm.state.stack

      disabled <- runFrameCode Nothing mempty legacy
      case disabled.result of
        Just (VMFailure (UnrecognizedOpcode 0xb0)) -> pure ()
        other -> assertFailure ("expected disabled TXPARAM, got " <> show other)
      expectStack "fixed claim" 1 =<< runFrameCode (Just fixed) mempty legacy
      expectStack "variable claim" 1 =<< runFrameCode (Just variable) claim (copyClaim <> lookupClaim)
      let zeroKey = BS.pack [32, 32] <> word256Bytes 0 <> word256Bytes 0x5a
          malformed = frameWithClaims (VariableClaims (Set.singleton (0x81a1, zeroKey))) params
      expectStack "zero key" 0 =<< runFrameCode (Just malformed) zeroKey (copyClaim <> lookupClaim)

      miss <- runFrameCode (Just variable) mempty lookupClaim
      expectStack "missing claim" 0 miss
      assertEqual "memory expands on miss" 96 miss.state.memorySize
      assertEqual "three pushes, HASCLAIM and memory expansion" (Just (1000 - (3 + 2 + 3 + 3 + 9 + 9))) (gasWord miss.state.gas)

      let oversized = BS.pack [0x60, 131, 0x7f] <> BS.replicate 32 0xff <>
                      BS.pack [0x61, 0x81, 0xa1, 0xb4]
      invalidLength <- runFrameCode (Just variable) mempty oversized
      expectStack "length outside range" 0 invalidLength
      assertEqual "invalid length skips memory access" 0 invalidLength.state.memorySize
      assertEqual "only base charge" (Just (1000 - 12)) (gasWord invalidLength.state.gas)

      forM_ [0x05, 0x10, 0x108] $ \parameterId -> do
        let code = BS.pack [0x61, unsafeInto (parameterId `div` 256), unsafeInto (parameterId `mod` 256), 0xb0]
        badSelector <- runFrameCode (Just variable) mempty code
        case badSelector.result of
          Just (VMFailure (InvalidFrameParameter actual)) -> assertEqual "invalid selector" parameterId actual
          other -> assertFailure ("expected invalid TXPARAM selector, got " <> show other)
  , testCase "frame leanSPHINCS bytecode vectors when configured" $ do
      path <- lookupEnv "HEVM_SPHINCS_VECTORS"
      forM_ path $ \file -> do
        rows <- C8.lines <$> BS.readFile file
        case rows of
          runtime:cases | length cases == 37 -> do
            let code = hex runtime
            forM_ cases $ \row -> case C8.words row of
              [label, expected, input] | expected == "0" || expected == "1" -> do
                let cd = hex input
                    good = expected == "1"
                    variants = if good then sphincsMutations cd else []
                assertEqual "calldata size" 6980 (BS.length cd)
                forM_ (("original", good, cd) : variants) $ \(name, valid, bytes) -> do
                  vm <- runFrameCodeWithGas 30000000 Nothing bytes code
                  let context = C8.unpack label <> " " <> name
                  case vm.result of
                    Just (VMSuccess (ConcreteBuf actual)) ->
                      assertEqual context (word256Bytes (if valid then 1 else 0)) actual
                    other -> assertFailure (context <> show other)
              _ -> assertFailure "invalid verifier vector"
          _ -> assertFailure "expected runtime and 37 verifier vectors"
  , testCase "frame wide signing hash" $ do
      let prefix = 0x3cde9d5eea3a052b4ad849a32c94c9f169778df2d0a101e232716b49d662d2fd
          suffix = 0xfcc48bb28249abbe
          -- Resolved leanSPHINCS claim from ethereum/EIPs#12932 at ee55b43689c992616afdf5c4f83bf369ebd63d88.
          claim = hex ("28287738fcd7f59fb18e3bbc9fd651c118d08f24fa60061fe4e5792cf79cf3fd4b17397b1206a7a180c2"
                   <> "3cde9d5eea3a052b4ad849a32c94c9f169778df2d0a101e232716b49d662d2fdfcc48bb28249abbe")
          claims = Set.singleton (0x81a3, claim)
          params = Map.singleton 0x08 prefix
          -- solc 0.8.33, optimized Yul. Reassemble the 40-byte signing hash and query HASCLAIM.
          code = hex "602a5f80376008b0602a526010b060325260525f6181a3b45f5260205ff3"
          runClaim format = runFrameCode (Just (frameWithClaims format params)) (BS.take 42 claim) code
          expectWord value vm = case vm.result of
            Just (VMSuccess (ConcreteBuf actual)) -> assertEqual "lookup result" (word256Bytes value) actual
            other -> assertFailure ("expected success, got " <> show other)
      narrow <- runClaim (VariableClaims claims)
      case narrow.result of
        Just (VMFailure (InvalidFrameParameter 0x10)) -> pure ()
        other -> assertFailure ("expected disabled wide signing selector, got " <> show other)
      expectWord 1 =<< runClaim (WideClaims claims suffix)
      expectWord 0 =<< runClaim (WideClaims claims (suffix - 1))
  , testCase "frame compiled claim queries" $ do
      -- Sonatina fae1e95a, variable_claim_query.sntn at -O2 and ethereum/EIPs#12932.
      let sonatina = hex "60606040523660208110156015575f5f5260205ff35b6020900380602060603760605f35b45f5260205ff3"
          -- FEVM native/conformance/claims, Classic and Core Solidity fallback runtimes.
          classic = hex "608060405260203610156010575f5ffd5b36601f190160828111156021575f5ffd5b608260206080378060805f35b45f5260205ff3"
          coreQuery = hex "60a060405261012060405261012060405260405160a0810180821115603257634e487b7160e01b5f52604160045260245ffd5b60405260203610156042575b5f5ffd5b6020360360828111603e5780602083375f35919091b45f5260205ff3"
          first = hex "20200000000000000000000000007e5f4552091a69125d5dfcb7b8c2659029395bdf3cde9d5eea3a052b4ad849a32c94c9f169778df2d0a101e232716b49d662d2fd"
          second = hex "28287738fcd7f59fb18e3bbc9fd651c118d08f24fa60061fe4e5792cf79cf3fd4b17397b1206a7a180c23cde9d5eea3a052b4ad849a32c94c9f169778df2d0a101e232716b49d662d2fdfcc48bb28249abbe"
          claims = Set.fromList [(0x81a1, first), (0x81a3, second)]
          ctx = Just (frameWithClaims (VariableClaims claims) mempty)
          check code addr claim expected = do
            vm <- runFrameCode ctx (word256Bytes addr <> claim) code
            case vm.result of
              Just (VMSuccess (ConcreteBuf actual)) -> assertEqual "claim" (word256Bytes expected) actual
              other -> assertFailure ("expected success, got " <> show other)
      forM_ [sonatina, classic, coreQuery] $ \code ->
        forM_ [(0x81a1, first), (0x81a3, second)] $ \(addr, claim) -> do
          check code addr claim 1
          check code addr (BS.init claim <> BS.singleton (BS.last claim `xor` 1)) 0
          check code (addr + bit 160) claim 0
      -- Fe MixedClaim.run() reconstructs the first claim using TXPARAM(8).
      let account = hex "6060604052600436106025575f3560e01c63c04062268114601e576025565b5034156029575b5f5ffd5b60206060536020606153737e5f4552091a69125d5dfcb7b8c2659029395bdf6062526008b0608252604260606181a1b41560635760016065565b5f5b5f5260205ff3"
          runAccount digest expected = do
            let context = frameWithClaims (VariableClaims claims) (Map.singleton 8 digest)
            vm <- runFrameCode (Just context) (hex "c0406226") account
            case vm.result of
              Just (VMSuccess (ConcreteBuf actual)) -> assertEqual "Fe claim" (word256Bytes expected) actual
              other -> assertFailure ("expected success, got " <> show other)
          signingHash = 0x3cde9d5eea3a052b4ad849a32c94c9f169778df2d0a101e232716b49d662d2fd
      runAccount signingHash 1
      runAccount (signingHash `xor` 1) 0
  , testCase "frame wide signing vectors when configured" $ do
      vectors <- lookupEnv "HEVM_WIDE_VECTORS"
      forM_ vectors $ \file -> do
        rows <- C8.lines <$> BS.readFile file
        assertEqual "wide signing vector count" 18 (length rows)
        forM_ rows $ \row -> do
          [label, raw, expected] <- pure (C8.words row)
          Just (6, payload) <- pure (BS.uncons (hex raw))
          assertEqual (C8.unpack label) (Just (hex expected)) (RLP.rlpdecode payload >>= wideSigningHash)
  , testCase "frame chain ID and approval boundaries" $ do
      let empty = RLP.BS mempty
          nil = RLP.List []
          sender = RLP.BS (BS.replicate 20 1)
          envelope cid = RLP.List
            [ RLP.rlpWord256 cid, nil, empty, sender
            , RLP.List [RLP.List [empty, RLP.rlpWord256 3, empty, RLP.List [empty, empty], empty, empty]]
            , RLP.List [empty, empty], nil
            ]
          validate = validateFrameTransaction FixedClaim
          lastId = 0xffffffffffffffff
      Just _ <- pure (validate False (envelope lastId))
      Nothing <- pure (validate False (envelope (lastId + 1)))
      Nothing <- pure (validate True (envelope lastId))
      pure ()
  , testCase "frame static resolution from execution specs when configured" $ do
      vectors <- lookupEnv "HEVM_TRANSACTION_VECTORS"
      forM_ vectors $ \file -> do
        rows <- C8.lines <$> BS.readFile file
        assertEqual "transaction cases" 78 (length rows)
        forM_ rows $ \row -> do
          [label,raw,expected,sender,gas,digest] <- pure (C8.words row)
          Just (6, payload) <- pure (BS.uncons (hex raw))
          let actual = RLP.rlpdecode payload >>= validateFrameTransaction FixedClaim False
              wanted = if expected == "valid"
                then Just (truncateToAddr (word (hex sender)), toInteger (word (hex gas)), hex digest)
                else Nothing
          assertEqual (C8.unpack label) wanted actual
  , testCase "frame fee resolution from execution specs when configured" $ do
      vectors <- lookupEnv "HEVM_FEE_VECTORS"
      forM_ vectors $ \file -> do
        rows <- C8.lines <$> BS.readFile file
        assertEqual "fee budget cases" 28 (length rows)
        forM_ rows $ \row -> do
          (fixture:action:raw:base:blob:expected) <- pure (C8.words row)
          Just (6, payload) <- pure (BS.uncons (hex raw))
          Just envelope <- pure (RLP.rlpdecode payload)
          let amount = word . hex
              decode format = frameBudget format (amount base) (Just (amount blob)) envelope
          case (action, decode FixedClaim) of
            ("short", Nothing) -> pure ()
            ("funded", Just _) -> pure () -- This case fails later during execution.
            ("settle", Just budget) -> do
              [cost, price, used, expectedReward, startBalance, endBalance, e1, s1, e2, s2, e3, s3] <- pure expected
              when (cost /= "-") $ assertEqual "escrow" (amount cost) budget.escrow
              when (price /= "-") $ assertEqual "gas price" (amount price) budget.gasPrice
              let gas e s = (toInteger (amount e), toInteger (amount s))
              Just paid <- pure (settleFrames budget [gas e1 s1, gas e2 s2, gas e3 s3] 0)
              assertEqual "receipt gas" (toInteger (amount used)) paid.payerGas
              assertEqual "coinbase" (amount expectedReward) paid.reward
              assertEqual "payer" (amount endBalance) (amount startBalance - budget.escrow + paid.payerRefund)
              assertEqual "conservation" budget.escrow (paid.burned + paid.reward + paid.payerRefund)
              when (fixture == "tip_products_beyond_256_bits.json") $ do
                Nothing <- pure (decode VariableClaim)
                pure ()
            _ -> assertFailure ("unexpected fee result in " <> C8.unpack fixture)
  , testCase "frame settlement caps refunds and preserves block gas" $ do
      let frame = FrameInfo 1 95 100 0 0 (DefaultInput mempty) Nothing
          budget = FrameBudget [frame] 1000 5 5 10 2 0 3
      Just paid <- pure (settleFrames budget [(75,20)] 90)
      assertEqual "payer gas" 80 paid.payerGas
      assertEqual "block execution" 80 paid.blockExecutionGas
      assertEqual "block state" 20 paid.blockStateGas
      assertEqual "tip" 240 paid.reward
      assertEqual "refund" 600 paid.payerRefund
      Just floored <- pure (settleFrames budget [(0,100)] 99)
      assertEqual "state gas plus floor" 110 floored.payerGas
      Nothing <- pure (settleFrames budget [(96,0)] 0)
      Nothing <- pure (settleFrames budget [(0,101)] 0)
      pure ()
  , testCase "frame payment resolution caps oversized tips" $ do
      let empty = RLP.BS mempty
          nil = RLP.List []
          sender = RLP.BS (BS.replicate 20 1)
          limits = RLP.List [RLP.rlpWord256 10000, RLP.rlpWord256 5]
          frame = RLP.List [empty,empty,empty,limits,empty,empty]
          budget cap tip blobs price =
            let fees = RLP.List [RLP.rlpWord256 cap, RLP.rlpWord256 tip]
                envelope = RLP.List [empty,nil,empty,sender,RLP.List [frame],fees,blobs]
            in (\b -> b.escrow) <$> frameBudget VariableClaim 2 price envelope
          blob = RLP.List [RLP.BS (BS.replicate 32 1)]
      assertEqual "execution and state gas" (Just (22480 * 5)) (budget 200000 3 nil Nothing)
      assertEqual "tip cap" (Just 200000) (budget 200000 maxBound nil Nothing)
      assertEqual "insufficient base payment" Nothing (budget 44959 0 nil Nothing)
      assertEqual "missing blob fee" Nothing (budget 200000 0 blob Nothing)
      assertEqual "blob payment" (Just (44960 + 131072)) (budget 200000 0 blob (Just 1))
  , testCase "frame mixed proof resolution and account approval when configured" $ do
      mixed <- lookupEnv "HEVM_MIXED_VECTOR"
      forM_ mixed $ \file -> do
        [raw, preimage, wide, first, second, sonatina, fe, classic, coreQuery, code] <-
          map hex . C8.lines <$> BS.readFile file
        Just corpus <- lookupEnv "HEVM_SPHINCS_VECTORS"
        (verifier:_) <- map hex . C8.lines <$> BS.readFile corpus
        let checkSphincs key message sig = do
              let padded b = b <> BS.replicate (32 - BS.length b) 0
                  cd = hex "f2fd7e98" <> padded (BS.take 20 key) <> padded (BS.drop 20 key)
                    <> BS.take 32 message <> padded (BS.drop 32 message)
                    <> word256Bytes 160 <> word256Bytes 6772 <> sig <> BS.replicate 12 0
              result <- runFrameCodeWithGas 30000000 Nothing cd verifier
              case result.result of
                Just (VMSuccess (ConcreteBuf out)) -> pure (out == word256Bytes 1)
                other -> assertFailure (show other)
        assertEqual "typed transaction" 6 (BS.head raw)
        Just envelope@(RLP.List [chain,keys,nonce,senderField@(RLP.BS sender),RLP.List frames,fees,blobs]) <-
          pure (RLP.rlpdecode (BS.tail raw))
        Just (actual, digest, verified@(WideClaims claims _)) <- resolveWideProofs checkSphincs envelope
        assertEqual "signing preimage" preimage actual
        assertEqual "wide digest" wide digest
        assertEqual "claims" (Set.fromList [(0x81a1,first),(0x81a3,second)]) claims
        forM_ [0,1 :: Int] $ \idx -> do
          let change (RLP.List [m,f,t,g,v,RLP.BS d]) =
                RLP.List [m,f,t,g,v,RLP.BS (BS.init d <> BS.singleton (BS.last d `xor` 1))]
              change _ = error "expected a proof"
              altered = take idx frames <> [change (frames !! idx)] <> drop (idx + 1) frames
          refused <- resolveWideProofs checkSphincs (RLP.List [chain,keys,nonce,senderField,RLP.List altered,fees,blobs])
          assertBool "tampered proof" (isNothing refused)
        Just budget <- pure (frameBudget VariableClaim 0 Nothing envelope)
        let cost = budget.escrow
            metadata = budget.metadata
        assertEqual "priority price" 1000000000 budget.gasPrice
        assertEqual "calldata floor binds" ((12000 + 64 * 0x1bb9) * 1000000000) cost
        let addr = truncateToAddr (word sender)
            contractAt runtime = initialContract (RuntimeCode (ConcreteRuntimeCode runtime))
            others = zip (map LitAddr [0x123456..0x123459]) (map contractAt [sonatina,fe,classic,coreQuery])
            params = Map.fromList [(2,word sender),(8,word (BS.take 32 digest))]
            context = TransactionFrameContext verified params (V.fromList metadata) 2 False cost PendingApproval
        initial <- stToIO $ makeVm $ (defaultVMOpts :: VMOpts Concrete)
          { contract = (contractAt code) { balance = Lit (10^ (18 :: Int)), nonce = Just 7 }
          , address = LitAddr addr, origin = LitAddr addr, otherContracts = others
          , gas = toGas 60000, frameContext = Just context }
        final <- Effects.runApp $ EVM.Stepper.interpret Fetch.noRpcConcreteFetcher (initTx initial)
          EVM.Stepper.runFully
        case final.result of
          Just (VMSuccess _) -> pure ()
          other -> assertFailure (show other)
        assertEqual "approval" (PaymentApproved addr 0) final.tx.subState.frameApproval
        let paid = final.env.contracts Map.! LitAddr addr
        assertEqual "nonce" (Just 8) paid.nonce
        assertEqual "escrow" (Lit (10^ (18 :: Int) - cost)) paid.balance
  , testCase "frame APPROVE payment and refusal" $ do
      let target = LitAddr 0xacab
          run prior sender flags budget balance code = do
            let info = FrameInfo 0xacab 1000 budget flags 0 (VerifyInput mempty) Nothing
                ctx = TransactionFrameContext (FixedClaims mempty) (Map.singleton 2 sender)
                  (V.singleton info) 0 True 64 prior
                account = initialContract (RuntimeCode (ConcreteRuntimeCode (hex code)))
            start <- stToIO $ makeVm $ (defaultVMOpts :: VMOpts Concrete)
              { contract = account { balance = Lit balance, nonce = Just 0 }
              , origin = forceEWordToEAddr (Lit sender)
              , address = target
              , frameContext = Just ctx
              , gas = toGas 1000 }
            Effects.runApp $ EVM.Stepper.interpret Fetch.noRpcConcreteFetcher (initTx start)
              EVM.Stepper.runFully
          checkAccount vm amount count = do
            let account = vm.env.contracts Map.! target
            assertEqual "balance" (Lit amount) account.balance
            assertEqual "nonce" (Just count) account.nonce
          both = "602a5f53600360015faafe"
          pay = "60015f5faa"
      disabled <- runFrameCode Nothing mempty (hex pay)
      case disabled.result of
        Just (VMFailure (UnrecognizedOpcode 0xaa)) -> pure ()
        other -> assertFailure (show other)
      ok <- run PendingApproval 0xacab 3 0 100 both
      case ok.result of
        Just (VMSuccess (ConcreteBuf returned)) -> assertEqual "terminal output" (hex "2a") returned
        other -> assertFailure (show other)
      checkAccount ok 36 1
      assertEqual "payer" (PaymentApproved 0xacab 0) ok.tx.subState.frameApproval
      let split = FrameSettlement 10 10 0 20 30 14
      Just settled <- pure (applyFrameSettlement split ok)
      checkAccount settled 50 1
      assertEqual "coinbase reward" (Lit 30) (settled.env.contracts Map.! ok.block.coinbase).balance
      Nothing <- pure (applyFrameSettlement split settled)
      Nothing <- pure (applyFrameSettlement (split { payerRefund = 15 }) ok)
      let shared = (ok :: VM Concrete) { block = (ok.block :: Block) { coinbase = target } }
      Just combined <- pure (applyFrameSettlement split shared)
      checkAccount combined 80 1
      -- A self-call with one byte of calldata approves. The outer frame
      -- reverts only if the call succeeded, otherwise it executes INVALID.
      rolled <- run PendingApproval 0xacab 3 0 100 "3615600a5760035f5faa5b5f5f60015f5f305af1601857fe5b5f5ffd"
      case rolled.result of
        Just (VMFailure (Revert (ConcreteBuf ""))) -> pure ()
        other -> assertFailure (show other)
      checkAccount rolled 100 0
      Nothing <- pure (applyFrameSettlement split rolled)
      assertEqual "approval rolled back" PendingApproval rolled.tx.subState.frameApproval
      forM_ [(PendingApproval,3,63,both), (PendingApproval,1,100,pay),
             (PendingApproval,2,100,both), (SenderApproved,3,100,both),
             (PaymentApproved 0xacab 0,1,100,pay)] $ \(prior,flags,amount,code) -> do
        refused <- run prior 0xacab flags 0 amount code
        case refused.result of
          Just (VMFailure (Revert (ConcreteBuf ""))) -> pure ()
          other -> assertFailure (show other)
        checkAccount refused amount 0
        assertEqual "unchanged approval" prior refused.tx.subState.frameApproval
      short <- run SenderApproved 0x1111 1 183599 100 pay
      case short.result of
        Just (VMFailure (OutOfGas 183599 183600)) -> pure ()
        other -> assertFailure (show other)
      checkAccount short 100 0
      sponsored <- run SenderApproved 0x1111 1 183600 100 pay
      checkAccount sponsored 36 0
      Just reimbursed <- pure (applyFrameSettlement split sponsored)
      checkAccount reimbursed 50 0
      assertEqual "sponsored sender" (Just 1) (sponsored.env.contracts Map.! LitAddr 0x1111).nonce
      assertEqual "state gas" (PaymentApproved 0xacab 183600) sponsored.tx.subState.frameApproval
  , testCase "frame approval scope" $ do
      let first = FrameInfo 0 0 0 3 0 (VerifyInput mempty) Nothing
          sender = FrameInfo 0 0 0 1 0 (SenderInput mempty) Nothing
          run restricted later = do
            let context = TransactionFrameContext (WideClaims mempty 1) (Map.singleton 8 0)
                  (V.fromList [first, later]) 0 restricted 0 PendingApproval
            vm <- runFrameCode (Just context) mempty (hex "00")
            case vm.result of
              Just (VMSuccess _) -> pure True
              Just (VMFailure InvalidFrameContext) -> pure False
              other -> assertFailure ("unexpected frame result " <> show other)
      assertEqual "legacy payment" True =<< run False sender
      assertEqual "later payment" False =<< run True sender
      assertEqual "VERIFY approval" True =<< run True (sender { frameFlags = 0 })
      assertEqual "unfinished batch" False =<< run True (sender { frameFlags = 4 })
      assertEqual "late proof" False =<< run True (sender { frameFlags = 0, frameInput = ProofInput 130 })
  , testCase "frame data and receipts" $ do
      let proof = FrameInfo 0 0 0 0 0 (ProofInput 130) (Just (FrameReceipt 1 42 0))
          current = FrameInfo 0 0 0 0 0 (VerifyInput (hex "010203")) Nothing
          context = TransactionFrameContext (FixedClaims mempty) mempty (V.fromList [proof, current]) 1 False 0 PendingApproval
          run = runFrameCode (Just context) mempty . hex
          expectOutput expected vm = case vm.result of
            Just (VMSuccess (ConcreteBuf actual)) -> assertEqual "frame data or parameter" (word256Bytes expected) actual
            other -> assertFailure ("expected success, got " <> show other)
          expectHalt vm = case vm.result of
            Just (VMFailure InvalidFrameParameter{}) -> pure ()
            other -> assertFailure ("expected frame parameter error, got " <> show other)
      expectOutput 130 =<< run "60045fb35f5260205ff3"
      expectOutput 42 =<< run "600a5fb35f5260205ff3"
      expectHalt =<< run "600a6001b3"
      expectOutput (word (hex "0203" <> BS.replicate 30 0)) =<< run "60016001b15f5260205ff3"
      expectOutput (word (hex "0203" <> BS.replicate 30 0)) =<< run "6001602060015fb260205ff3"
      expectHalt =<< run "5f5fb1"
      expectHalt =<< run "5f5f5f5fb2"
  , testGroup "SWAP"
      [ testCase ("SWAP" <> show depth) $ do
          vm :: VM Concrete <- stToIO $ vmForEthrunCreation (BS.singleton (0x8f + depth))
          let step gas operands = stToIO $ execStateT (EVM.exec1 Effects.defaultConfig)
                vm { state = vm.state { gas = gas, stack = operands } }
              stack = [0..16]
              target = into depth
              expected = [target] <> [1..target - 1] <> [0] <> [target + 1..16]
          swapped <- step vm.state.gas stack
          assertEqual "complete stack after swap" expected swapped.state.stack
          short <- step 0 (take (into depth) stack)
          case short.result of
            Just (VMFailure StackUnderrun) -> pure ()
            other -> assertFailure ("expected StackUnderrun with zero gas, got " <> show other)
      | depth <- [1..16]
      ]
  , testCase "cheat-assume-satisfied" $ expectValue (AbiUInt 8 42) =<< executeSingleCall assumeCheatCodeExample "C" "a" [AbiUInt 8 42]
  , testCase "cheat-assume-failing" $ expectError AssumeCheatFailed =<< executeSingleCall assumeCheatCodeExample "C" "a" [AbiUInt 8 5]
  , testCase "console-log-does-not-revert" $ do
      res <- executeSingleCall consoleLogExample "C" "a" [AbiUInt 256 42]
      _ <- expectSuccess res
      pure ()
  , testCase "console-log-produces-trace" $ do
      vm <- executeSingleCallVM consoleLogExample "C" "a" [AbiUInt 256 42]
      let traces = concatMap flatten (traceForest vm)
          hasConsoleLog = any (\t -> case t.tracedata of ConsoleLog _ -> True; _ -> False) traces
      assertBool "Expected a ConsoleLog trace" hasConsoleLog
  , testCase "console-log-extcodesize-nonzero" $ do
      res <- executeSingleCall consoleLogExtcodesizeExample "C" "a" []
      val <- expectSuccess res
      let obtained = decodeAbiValue (AbiUIntType 256) (BS.fromStrict val)
      assertEqual "extcodesize of console addr should be nonzero" (AbiUInt 256 1) obtained
  , testCase "console-log-returns-correct-value" $ do
      res <- executeSingleCall consoleLogExample "C" "a" [AbiUInt 256 99]
      val <- expectSuccess res
      let obtained = decodeAbiValue (AbiUIntType 256) (BS.fromStrict val)
      assertEqual "return value should be x+1" (AbiUInt 256 100) obtained
  , testCase "console-log-multiple-calls" $ do
      vm <- executeSingleCallVM consoleLogMultipleExample "C" "a" [AbiUInt 256 5]
      let traces = concatMap flatten (traceForest vm)
          consoleLogs = filter (\t -> case t.tracedata of ConsoleLog _ -> True; _ -> False) traces
      assertEqual "Should have 2 console.log traces" 2 (length consoleLogs)
  , testGroup "Console log formatting"
    [ testCase "format-string" $ do
        let encoded = ConcreteBuf $ abiMethod "log(string)" (AbiTuple $ V.fromList [AbiString "hello world"])
        assertEqual "console.log(string) format" "console::log(\"hello world\")" (formatConsoleLog encoded)
    , testCase "format-uint" $ do
        let encoded = ConcreteBuf $ abiMethod "log(uint256)" (AbiTuple $ V.fromList [AbiUInt 256 42])
        assertEqual "console.log(uint256) format" "console::log(42)" (formatConsoleLog encoded)
    , testCase "format-string-uint" $ do
        let encoded = ConcreteBuf $ abiMethod "log(string,uint256)" (AbiTuple $ V.fromList [AbiString "count", AbiUInt 256 7])
        assertEqual "console.log(string,uint256) format" "console::log(\"count\", 7)" (formatConsoleLog encoded)
    , testCase "format-bool" $ do
        let encoded = ConcreteBuf $ abiMethod "log(bool)" (AbiTuple $ V.fromList [AbiBool True])
        assertEqual "console.log(bool) format" "console::log(true)" (formatConsoleLog encoded)
    , testCase "format-address" $ do
        let encoded = ConcreteBuf $ abiMethod "log(address)" (AbiTuple $ V.fromList [AbiAddress 0xdeadbeef])
        assertEqual "console.log(address) format" "console::log(0x00000000000000000000000000000000DeaDBeef)" (formatConsoleLog encoded)
    , testCase "format-no-args" $ do
        let encoded = ConcreteBuf $ abiMethod "log()" (AbiTuple $ V.fromList [])
        assertEqual "console.log() format" "console::log()" (formatConsoleLog encoded)
    , testCase "format-unknown-selector" $ do
        let encoded = ConcreteBuf $ BS.pack [0xde, 0xad, 0xbe, 0xef, 0x01, 0x02]
        let result = formatConsoleLog encoded
        assertBool "unknown selector should produce hex fallback" (T.isPrefixOf "console::log(0x" result)
    , testCase "format-short-input" $ do
        let encoded = ConcreteBuf $ BS.pack [0x01, 0x02]
        assertEqual "short input format" "console::log()" (formatConsoleLog encoded)
    ]
  , testGroup "Storage fetch cache"
    [ test "accessStorage-uses-fetched-storage" $ do
        let dummyContract =
              (initialContract (RuntimeCode (ConcreteRuntimeCode mempty)))
                { external = True }
        vm :: VM Concrete <- liftIO $ stToIO $ vmForEthrunCreation ""
        -- perform the initial access
        let ?conf = testEnv.config
        vm1 <- liftIO $ stToIO $ execStateT (EVM.accessStorage (LitAddr 0) (Lit 0) (pure . pure ())) vm
        -- it should fetch the contract first
        vm2 <- case vm1.result of
                Just (HandleEffect (Query (PleaseFetchContract _addr _ continue))) ->
                  liftIO $ stToIO $ execStateT (continue dummyContract) vm1
                _ -> internalError "unexpected result"
        -- then it should fetch the slot
        vm3 <- case vm2.result of
                Just (HandleEffect (Query (PleaseFetchSlot _addr _slot continue))) ->
                  liftIO $ stToIO $ execStateT (continue 1337) vm2
                _ -> internalError "unexpected result"
        -- perform the same access as for vm1
        vm4 <- liftIO $ stToIO $ execStateT (EVM.accessStorage (LitAddr 0) (Lit 0) (pure . pure ())) vm3

        -- there won't be query now as accessStorage uses fetch cache
        assertBoolM (show vm4.result) (isNothing vm4.result)
    ]
  , testGroup "Precompiled contracts"
      [ testGroup "Example (reverse)"
          [ test "reverses-input" $
              assertEqualM "example contract reverses"
                (execute 0xdeadbeef "foobar" 6) (Just "raboof")
          , test "rejects-length-mismatch" $
              assertEqualM "example contract fails on length mismatch"
                (execute 0xdeadbeef "foobar" 5) Nothing
          ]

      , testGroup "ECRECOVER"
          [ test "recovers-signer" $ do
              let
                r = hex "c84e55cee2032ea541a32bf6749e10c8b9344c92061724c4e751600f886f4732"
                s = hex "1542b6457e91098682138856165381453b3d0acae2470286fd8c8a09914b1b5d"
                v = hex "000000000000000000000000000000000000000000000000000000000000001c"
                h = hex "513954cf30af6638cb8f626bd3f8c39183c26784ce826084d9d267868a18fb31"
                a = hex "0000000000000000000000002d5e56d45c63150d937f2182538a0f18510cb11f"
              assertEqualM "successful recovery"
                (Just a)
                (execute 1 (h <> v <> r <> s) 32)
          , test "rejects-v-other-than-27-or-28" $ forM_ [0x1d, 0x1e] $ \v -> do
              let
                h = BS.replicate 31 0 <> BS.singleton 1
                vw = BS.replicate 31 0 <> BS.singleton v
                r = BS.replicate 31 0 <> BS.singleton 2
                s = BS.replicate 31 0 <> BS.singleton 1
              assertEqualM "v must be rejected" Nothing (execute 1 (h <> vw <> r <> s) 32)
          , test "rejects-made-up-values" $ do
              let
                r = hex "c84e55cee2032ea541a32bf6749e10c8b9344c92061724c4e751600f886f4731"
                s = hex "1542b6457e91098682138856165381453b3d0acae2470286fd8c8a09914b1b5d"
                v = hex "000000000000000000000000000000000000000000000000000000000000001c"
                h = hex "513954cf30af6638cb8f626bd3f8c39183c26784ce826084d9d267868a18fb31"
              assertEqualM "fail because bit flip"
                Nothing
                (execute 1 (h <> v <> r <> s) 32)
          ]
      , testGroup "Unimplemented"
          [ test "concrete-call-gives-nonexistent-precompile" $ forM_ [0x0a, 0x10, 0x11, 0x100 :: Addr] $ \a -> do
              let code = BS.pack . mapMaybe maybeLitByteSimp $ V.toList $ assemble
                    [ OpPush (Lit 0)
                    , OpPush (Lit 0)
                    , OpPush (Lit 0)
                    , OpPush (Lit 0)
                    , OpPush (Lit (into a))
                    , OpGas
                    , OpStaticcall
                    , OpStop
                    ]
              vm <- liftIO $ stToIO $ vmForEthrunCreation code
              vm' <- EVM.Stepper.interpret Fetch.noRpcConcreteFetcher vm EVM.Stepper.runFully
              case vm'.result of
                Just (VMFailure (NonexistentPrecompile a')) -> assertEqualM "wrong address" a a'
                r -> liftIO $ assertFailure $ "unexpected result for " <> show a <> ": " <> show r
          , test "symbolic-call-gives-partial" $ do
              Just c <- solcRuntime "C" [i|
                  contract C {
                    function fun() public {
                      (bool success, ) = address(0x10).staticcall("");
                      assert(success);
                    }
                  } |]
              (e, _) <- withDefaultSolver $ \s -> checkAssert s defaultPanicCodes c (Just $ Sig "fun()" []) [] defaultVeriOpts
              assertBoolM "expected a PrecompileMissing partial" $ any isPartial e
          ]
      ]
  ]

expectValue :: AbiValue -> ExecResult -> IO ()
expectValue expectedVal res = do
  let abiType = abiValueType expectedVal
  bs <- expectSuccess res
  let obtainedVal = decodeAbiValue abiType (BS.fromStrict bs)
  assertEqual "Incorrect result of concrete execution" expectedVal obtainedVal

expectSuccess :: ExecResult -> IO ByteString
expectSuccess res = do
  buf <- assertRight res
  case buf of
    ConcreteBuf bs -> pure bs
    _ -> assertFailure $ "Unexpected symbolic buffer: " <> show buf

expectRevert :: ExecResult -> IO ()
expectRevert res = do
  err <- assertLeft res
  case err of
    Revert _ -> pure ()
    _ -> assertFailure "Revert was expected, but got a different EVM error"

expectError :: EvmError -> ExecResult -> IO ()
expectError expectedErr res = do
  err <- assertLeft res
  assertEqual "Incorrect error obtained from concrete execution" expectedErr err

assertLeft :: Either e a -> IO e
assertLeft = \case
  Left e -> pure e
  Right _ -> assertFailure "Left we expected, but got Right"

assertRight :: Show e => Either e a -> IO a
assertRight = \case
  Left e -> assertFailure $ "Unexpected error: " <> show e
  Right x -> pure x

simpleUncheckedArithmeticExample :: Text
simpleUncheckedArithmeticExample = [here|
  contract C {
    function a(uint8 x) public returns (uint8 b) {
      unchecked { b = x*2+1; }
    }
  }
|]

simpleCheckedArithmeticExample :: Text
simpleCheckedArithmeticExample = [here|
  contract C {
    function a(uint8 x) public returns (uint8 b) {
      b = x*2+1;
    }
  }
|]

unalignedMemoryExample :: Text
unalignedMemoryExample = [here|
  contract C {
    function overwrite(bytes32 original, bytes32 replacement) public pure returns (bytes32, bytes32) {
      assembly {
        mstore(1, original)
        let saved := mload(1)
        mstore(1, replacement)
        mstore(33, saved)
        return(1, 64)
      }
    }
  }
|]

assumeCheatCodeExample :: Text
assumeCheatCodeExample = [here|
  interface Hevm {function assume(bool) external;}
  contract C {
    function a(uint8 x) public returns (uint8 b) {
      Hevm hevm = Hevm(0x7109709ECfa91a80626fF3989D68f67F5b1DD12D);
      hevm.assume(x > 10);
      b = x;
    }
  }
|]

consoleLogExtcodesizeExample :: Text
consoleLogExtcodesizeExample = [here|
  contract C {
    function a() public view returns (uint256) {
      address console = 0x000000000000000000636F6e736F6c652e6c6f67;
      uint256 sz;
      assembly { sz := extcodesize(console) }
      return sz;
    }
  }
|]

consoleLogMultipleExample :: Text
consoleLogMultipleExample = [here|
  contract C {
    function a(uint256 x) public view returns (uint256) {
      address console = 0x000000000000000000636F6e736F6c652e6c6f67;
      bytes memory p1 = abi.encodeWithSignature("log(string)", "before");
      (bool s1,) = console.staticcall(p1);
      require(s1);
      bytes memory p2 = abi.encodeWithSignature("log(uint256)", x);
      (bool s2,) = console.staticcall(p2);
      require(s2);
      return x;
    }
  }
|]

consoleLogExample :: Text
consoleLogExample = [here|
  contract C {
    function a(uint256 x) public view returns (uint256) {
      address console = 0x000000000000000000636F6e736F6c652e6c6f67;
      bytes memory payload = abi.encodeWithSignature("log(string,uint256)", "value is", x);
      (bool s,) = console.staticcall(payload);
      require(s);
      return x + 1;
    }
  }
|]
