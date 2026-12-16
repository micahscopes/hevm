-- | Proof resolution for the paired wide-signing drafts (EIPs #12931 and
-- #12932). The caller supplies the leanSPHINCS verifier and the decoded
-- envelope. Fee, nonce and account admission belong to the transaction host.
module EVM.FrameProofs
  ( resolveWideProofs, wideSigningHash, ClaimFormat(..)
  , FrameBudget(..), FrameSettlement(..), frameBudget, settleFrames
  , applyFrameSettlement, validateFrameTransaction
  ) where

import Control.Monad (guard)
import Data.Bits (testBit)
import Data.ByteString (ByteString)
import Data.ByteString qualified as BS
import Data.Map.Strict qualified as Map
import Data.Set qualified as Set
import EVM (emptyContract, validFrameList)
import EVM.Keccak.Digest (frameSigningHash)
import EVM.RLP (RLP(..), rlpencode, rlpWord256)
import EVM.Sign (ecrec)
import EVM.Types
  ( Addr, Block(..), TransactionFrameContext(..), Contract(..), Env(..), EType(EAddr), Expr(Lit, LitAddr)
  , FrameApproval(..), FrameInfo(..), FrameInput(..), SubState(..), TxState(..)
  , VM(..), VMType(Concrete), VerifiedClaims(..), W256, fromBE, keccakBytes, truncateToAddr, word
  )
import Witch (into)

data Proof = Proof Addr W256 ByteString ByteString ByteString

-- | Return the signing preimage, digest and claims together. No partial set
-- of claims is visible if any proof fails.
resolveWideProofs :: Monad m
  => (ByteString -> ByteString -> ByteString -> m Bool)
  -> RLP -> m (Maybe (ByteString, ByteString, VerifiedClaims))
resolveWideProofs verify envelope = case prepare False envelope of
  Nothing -> pure Nothing
  Just (preimage, digest, proofs) -> go digest proofs Set.empty
    where
      go wide [] claims = pure (Just (preimage, wide, WideClaims claims (fromBE (BS.drop 32 wide))))
      go wide (Proof address gas key msg sig : rest) claims = do
        let message = if BS.all (== 0) msg then BS.take (BS.length msg) wide else msg
            claim = BS.pack [fromIntegral (BS.length key), fromIntegral (BS.length msg)] <> key <> message
        ok <- case address of
          0x81a1 | gas >= 3100 && BS.length key == 32 && BS.length msg == 32 ->
            pure (validSecp key message sig)
          0x81a3 | gas >= 23600 && BS.length key == 40 && BS.length msg == 40 && BS.length sig == 6772 ->
            verify key message sig
          _ -> pure False
        if ok then go wide rest (Set.insert (address, claim) claims) else pure Nothing

validSecp :: ByteString -> ByteString -> ByteString -> Bool
validSecp key message sig =
  BS.length sig == 65 && v <= 1 && r > 0 && r < n && s > 0 && s <= n `div` 2
  && (into <$> ecrec (27 + v) r s (word message)) == Just (word key)
  where
    v = word (BS.take 1 sig)
    r = word (BS.take 32 (BS.drop 1 sig))
    s = word (BS.drop 33 sig)
    n = 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141

-- | Commit to the nonce keys when present. This computes a digest only.
-- Proof resolution remains restricted to the unkeyed transaction format.
wideSigningHash :: RLP -> Maybe ByteString
wideSigningHash envelope = do
  (_, digest, _) <- prepare True envelope
  pure digest

prepare :: Bool -> RLP -> Maybe (ByteString, ByteString, [Proof])
prepare allowKeys (List [chain, List keys, nonce, sender, List frames, fees, blobs]) = do
  guard (allowKeys || null keys)
  let (prefix, body) = span isProof frames
  guard (length frames <= 64 && not (null body) && not (any isProof body))
  (elided, proofs) <- unzip <$> mapM elide prefix
  let preimage = BS.cons 6 (rlpencode (List [chain, List keys, nonce, sender, List (elided <> body), fees, blobs]))
  digest <- frameSigningHash preimage
  pure (preimage, digest, proofs)
  where
    isProof (List (BS "\x03" : _)) = True
    isProof _ = False
prepare _ _ = Nothing

elide :: RLP -> Maybe (RLP, Proof)
elide (List [mode, BS "", BS target, List [BS gas, BS ""], BS "", BS payload]) = do
  guard (BS.length target == 20 && BS.length gas <= 8 && BS.length payload >= 2)
  let k = fromIntegral (BS.index payload 0)
      m = fromIntegral (BS.index payload 1)
      (claim, proof) = BS.splitAt (2 + k + m) payload
      (key, message) = BS.splitAt k (BS.drop 2 claim)
  guard (k >= 32 && k <= 64 && m >= 32 && m <= 64 && BS.length message == m && BS.any (/= 0) key)
  let commitment = List [BS claim, rlpWord256 (fromIntegral (BS.length proof))]
      fields = [mode, BS "", BS target, List [BS gas, BS ""], BS "", commitment]
  pure (List fields, Proof (truncateToAddr (word target)) (word gas) key message proof)
elide _ = Nothing

data ClaimFormat = FixedClaim | VariableClaim

data FrameBudget = FrameBudget
  { metadata :: [FrameInfo]
  , escrow :: W256
  , gasPrice :: W256
  , intrinsic :: Integer
  , calldataFloor :: Integer
  , basePrice :: Integer
  , blobCost :: Integer
  , maxPriority :: Integer
  }

data FrameSettlement = FrameSettlement
  { payerGas :: Integer
  , blockExecutionGas :: Integer
  , blockStateGas :: Integer
  , burned :: W256
  , reward :: W256
  , payerRefund :: W256
  }

-- | Use final frame receipt charges, after state refills and rollback.
-- Storage refunds reduce payer gas but do not reduce block execution gas.
settleFrames :: FrameBudget -> [(Integer, Integer)] -> Integer -> Maybe FrameSettlement
settleFrames budget usage refund = do
  guard (refund >= 0 && length usage == length budget.metadata)
  let valid (e, s) (FrameInfo _ el sl _ _ _ _) =
        e >= 0 && s >= 0 && e <= toInteger el && s <= toInteger sl
  guard (and (zipWith valid usage budget.metadata))
  let execution = budget.intrinsic + sum (map fst usage)
      stateGas = sum (map snd usage)
      applied = min refund ((execution + stateGas) `div` 5)
      paid = max budget.calldataFloor (execution - applied) + stateGas
      burn = paid * budget.basePrice + budget.blobCost
      remaining = toInteger budget.escrow - burn
      priority = min remaining (paid * budget.maxPriority)
  guard (remaining >= 0)
  pure (FrameSettlement paid (max budget.calldataFloor execution) stateGas
    (fromInteger burn) (fromInteger priority) (fromInteger (remaining - priority)))

-- | Decode the unkeyed frame metadata and compute payment escrow. The
-- transaction host supplies the block base fee and optional blob base fee.
-- This is separate from proof verification and account admission.
frameBudget :: ClaimFormat -> W256 -> Maybe W256 -> RLP -> Maybe FrameBudget
frameBudget format baseFee blobFee (List [_, List [], _, BS sender, List frames, List [BS cap, BS tip], List blobs]) = do
  guard (BS.length sender == 20 && not (null frames) && length frames <= 64)
  guard (canonical 32 cap && canonical 32 tip)
  blobPrice <- if null blobs then pure 0 else toInteger <$> blobFee
  (metadata, fixed, byteFloor, gas) <- measureFrames format (truncateToAddr (word sender)) frames
  let blobCharge = 131072 * toInteger (length blobs) * blobPrice
      required = gas * toInteger baseFee + blobCharge
      limit = fromBE cap :: Integer
  guard (required <= limit)
  -- The product can exceed 256 bits before applying the fee cap.
  let priority = min (limit - required) (gas * fromBE tip)
  pure (FrameBudget metadata (fromInteger (required + priority)) (baseFee + fromInteger (priority `div` gas))
    fixed byteFloor (toInteger baseFee) blobCharge (fromBE tip))
frameBudget _ _ _ _ = Nothing

-- | The standard gas limit and the calldata floor are independent.
-- Only execution is subject to the transaction cap.
measureFrames :: ClaimFormat -> Addr -> [RLP] -> Maybe ([FrameInfo], Integer, Integer, Integer)
measureFrames format sender frames = do
  guard (not (null frames) && length frames <= 64)
  (metadata, charges) <- unzip <$> mapM (decodeBudgetFrame format sender) frames
  let execution = 12000 + sum charges
      byteFloor = 12000 + 64 * sum (map (toInteger . BS.length . rlpencode) frames)
      grant = sum (map (\f -> toInteger f.frameExecutionGasLimit) metadata)
      reservation = sum (map (\f -> toInteger f.frameStateGasLimit) metadata)
      capped = max execution byteFloor
  guard (grant + reservation < 2 ^ (64 :: Int) && capped <= 16777216)
  pure (metadata, execution - grant, byteFloor, capped + reservation)

-- | Check an unkeyed envelope before proof execution or block admission.
-- Return the sender, intrinsic execution gas and proof-bound identifier.
validateFrameTransaction :: ClaimFormat -> Bool -> RLP -> Maybe (Addr, Integer, ByteString)
validateFrameTransaction format verifyOnly
    (List [chain@(BS cid), List [], nonce@(BS n), BS sender, List frames,
           fees@(List [BS cap, BS tip]), List blobs]) = do
  guard (canonical 8 cid && canonical 8 n && (fromBE n :: Integer) < 0xffffffffffffffff)
  guard (BS.length sender == 20 && canonical 32 cap && canonical 32 tip)
  let validBlob (BS bytes) = BS.length bytes == 32 && BS.head bytes == 1
      validBlob _ = False
      addr = truncateToAddr (word sender)
      expiry (List [BS "\x01", _, BS target, _, _, _]) =
        BS.length target == 20 && word target == 0x81413f0cf12e9b6a49b1d0439e081c577d57ffff
      expiry _ = False
  guard (length blobs <= 6 && all validBlob blobs)
  (metadata, fixed, _, _) <- measureFrames format addr frames
  guard (validFrameList verifyOnly metadata)
  guard (all (\f -> not (testBit f.frameFlags 1) || f.resolvedTarget == addr) metadata)
  case filter expiry frames of
    [] -> pure ()
    [List [_, BS "", _, List [_, BS ""], _, BS payload]] -> guard (BS.length payload == 8)
    _ -> Nothing
  let commit (List [mode@(BS "\x03"), flags, target, limits, value, BS payload]) = do
        (key, size) <- claimPrefix format payload
        guard (BS.any (/= 0) key)
        let (claim, proof) = BS.splitAt size payload
            elided = List [BS claim, rlpWord256 (fromIntegral (BS.length proof))]
        pure (List [mode, flags, target, limits, value, elided], keccakBytes proof)
      commit other = Just (other, mempty)
  (committed, hashes) <- unzip <$> mapM commit frames
  let signed = List [chain, List [], nonce, BS sender, List committed, fees, List blobs]
      digest = keccakBytes (BS.cons 6 (rlpencode signed))
      witness = keccakBytes (mconcat hashes)
  pure (addr, fixed, keccakBytes (BS.cons 6 (rlpencode (List [BS digest, BS witness]))))
validateFrameTransaction _ _ _ = Nothing

claimPrefix :: ClaimFormat -> ByteString -> Maybe (ByteString, Int)
claimPrefix FixedClaim payload = do
  guard (BS.length payload >= 64)
  pure (BS.take 32 payload, 64)
claimPrefix VariableClaim payload = do
  let lengths = BS.take 2 payload
  guard (BS.length lengths == 2 && BS.all (\x -> x >= 32 && x <= 64) lengths)
  let size = 2 + sum (map fromIntegral (BS.unpack lengths))
  guard (BS.length payload >= size)
  pure (BS.take (fromIntegral (BS.head lengths)) (BS.drop 2 payload), size)

canonical :: Int -> ByteString -> Bool
canonical width b = BS.length b <= width && (BS.null b || BS.head b /= 0)

decodeBudgetFrame :: ClaimFormat -> Addr -> RLP -> Maybe (FrameInfo, Integer)
decodeBudgetFrame format sender (List [BS mode, BS flags, BS target, List [BS exec, BS state], BS value, BS payload]) = do
  guard (canonical 8 exec && canonical 8 state && canonical 32 value)
  guard (canonical 1 flags && fromBE flags <= (7 :: Integer))
  guard (BS.null target || BS.length target == 20)
  let addr = if BS.null target then sender else truncateToAddr (word target)
      size = BS.length payload
  (input, ordinary) <- case mode of
    "" -> pure (DefaultInput payload, size)
    "\x01" -> pure (VerifyInput payload, size)
    "\x02" -> pure (SenderInput payload, size)
    "\x03" -> do
      (_, n) <- claimPrefix format payload
      pure (ProofInput (fromIntegral size), n)
    _ -> Nothing
  let metadata = FrameInfo addr (fromBE exec) (fromBE state) (fromBE flags) (word value) input Nothing
      transfer = if addr /= sender && not (BS.null value) then 6000 else 0
      -- Zero bytes in witness data still cost four tokens.
      dataCost = 16 * toInteger size - 12 * toInteger (BS.count 0 (BS.take ordinary payload))
  pure (metadata, 475 + transfer + dataCost + fromBE exec)
decodeBudgetFrame _ _ _ = Nothing

-- | Finish a concrete frame transaction once. Use the same context that
-- debited the payer. A failed credit leaves the original VM unchanged.
applyFrameSettlement :: FrameSettlement -> VM Concrete -> Maybe (VM Concrete)
applyFrameSettlement split vm = do
  let tx = vm.tx
      sub = tx.subState
      env = vm.env
  context <- tx.frameContext
  PaymentApproved payer _ <- pure sub.frameApproval
  LitAddr beneficiary <- pure vm.block.coinbase
  guard (sum (map toInteger [split.burned, split.reward, split.payerRefund]) ==
         toInteger context.frameMaxCost)
  let credit :: Addr -> W256 -> Map.Map (Expr EAddr) Contract -> Maybe (Map.Map (Expr EAddr) Contract)
      credit _ 0 accounts = Just accounts
      credit recipient value accounts = do
        let key = LitAddr recipient
            account = Map.findWithDefault emptyContract key accounts
        Lit old <- pure account.balance
        guard (value <= maxBound - old)
        pure (Map.insert key (account { balance = Lit (old + value) }) accounts)
  refunded <- credit payer split.payerRefund env.contracts
  paid <- credit beneficiary split.reward refunded
  pure vm { env = env { contracts = paid }
          , tx = tx { frameContext = Nothing, subState = sub { frameApproval = PendingApproval } } }
