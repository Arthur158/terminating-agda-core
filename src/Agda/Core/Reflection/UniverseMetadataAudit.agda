{-# OPTIONS --erasure #-}

-- Exercise the R06 and R07 hypotheses on one discovered environment with
-- nested Option and Pair applications.
import Agda.Builtin.Reflection as R
open import Agda.Core.Prelude
open import Agda.Core.Raw
open import Agda.Core.Reflection
open import Agda.Core.Reflection.Discover
open import Agda.Core.Reflection.MetadataConsistency
open import Agda.Core.Reflection.Visibility
open import Agda.Core.Reflection.UniverseFidelity
open import Agda.Core.Reflection.UniverseIntegrationAudit using (p-wrapPairOpt)

module Agda.Core.Reflection.UniverseMetadataAudit where

private
  p = p-wrapPairOpt
  pc = programParamCount p

metadata-ok : checkProgramMetadata p ≡ True
metadata-ok = refl

primitives-ok : PrimsUnshadowed (forward p)
primitives-ok = primsUnshadowed
  (refl , refl , refl , refl)
  (refl , refl , refl , refl)
  (refl , refl , refl , refl)
  (refl , refl , refl , refl)

open-level-roundtrip :
  let t = RLam (RSort (RSTyp (RLMax (RLSuc (RVar 0)) (RVar 1))))
  in Σ[ r ∈ R.Term ]
       (Rebuild.unquoteWithVis pc (backward p) (visibilities p)
          (vAtom ∷ []) (vPi hid vAtom vAtom) t ≡ Right r
        × Quotation.reflectTerm pc (forward p) r ≡ Right t)
open-level-roundtrip =
  unquoteWithVis-universe-roundtrip pc (λ d → splitData d (pc d))
    (forward p) (backward p) (visibilities p)
    {ctx = vAtom ∷ []} {vt = vPi hid vAtom vAtom}
    primitives-ok (utLam (utTyp (utMax (utSuc (utVar refl)) (utVar refl))))
