-- | Proof resolution for the paired wide-signing drafts (EIPs #12931 and
-- #12932). The caller supplies the leanSPHINCS verifier and the decoded
-- envelope. Fee, nonce and account admission belong to the transaction host.
module EVM.FrameProofs (resolveWideProofs, wideSigningHash) where

import Control.Monad (guard)
import Data.ByteString (ByteString)
import Data.ByteString qualified as BS
import Data.Set qualified as Set
import EVM.Keccak.Digest (frameSigningHash)
import EVM.RLP (RLP(..), rlpencode, rlpWord256)
import EVM.Sign (ecrec)
import EVM.Types (Addr, VerifiedClaims(..), W256, fromBE, truncateToAddr, word)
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
