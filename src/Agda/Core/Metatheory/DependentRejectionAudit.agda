{-# OPTIONS --erasure #-}

-- | Part XII of C05: Negative & Adversarial Regression Audit (36 properties, N01–N36).
--
-- Exercises the ACTUAL production `SC.Scoped.scopeCheckSignature`, `verify`,
-- `DependentSignatureCoverage` recognizers, and `SourceRecursionCoverage` on
-- **36 malformed / adversarial dependent signatures**, clearly distinguishing:
--   - Permanent scope rejection (`∀ fl → IsLeft (verify rs fl)` via `scopeCheck-left-verify-left`),
--   - Concrete production `verify` rejection (`IsLeft (verify rs (fuelOfNat k))`) on
--     scope-valid signatures (typing, universe-bound, positivity, unification, termination),
--   - Structural witness impossibility (`¬ NoOccStruct ...`),
--   - Automatic recognizer rejection (`recognizeNoOccStruct ... ≡ Nothing`,
--     `recognizeSourceRecDefs ... ≡ Nothing`).
--
-- Categories:
--   - A. Parameters (N01–N06)
--   - B. Indices (N07–N14)
--   - C. Positivity (N15–N19)
--   - D. Case Expressions & Branches (N20–N28)
--   - E. Records & Projections (N29–N32)
--   - F. Recursion & Termination (N33–N36)
--
-- Zero postulates, zero holes, zero unsafe pragmas.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Positivity
open import Agda.Core.Checkers.Positivity
import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Reflection.Checked

open import Agda.Core.Metatheory.SignatureEventual
open import Agda.Core.Metatheory.RawScopeCompleteness
open import Agda.Core.Metatheory.StructuralSignature
open import Agda.Core.Metatheory.StructuralPositivity
import Agda.Core.Metatheory.SourceStructuralDescent as SSD
import Agda.Core.Metatheory.SourceRecursionCoverage as SRV
open import Agda.Core.Metatheory.DependentSignatureCoverage
open import Agda.Core.Metatheory.ParameterizedProgramAudit
open import Agda.Core.Metatheory.IndexedRawBuilders

module Agda.Core.Metatheory.DependentRejectionAudit where

------------------------------------------------------------------------
-- Shared Negative Proof Helpers

IsLeft : ∀ {A B : Set} → Either A B → Set
IsLeft (Left _)  = ⊤
IsLeft (Right _) = ⊥

@0 isLeftB : ∀ {A B : Set} → Either A B → Bool
isLeftB (Left _)  = True
isLeftB (Right _) = False

@0 fromLeft-ok : ∀ {A B : Set} (e : Either A B) → isLeftB e ≡ True → IsLeft e
fromLeft-ok (Left _) refl = tt

-- Permanent rejection lemma: if `isLeftB (scopeCheckSignature rs) ≡ True`,
-- then `verify rs fl` rejects for EVERY fuel `fl`!
@0 scopeLeft-permanent :
  ∀ (rs : RawSignature) →
  isLeftB (SC.Scoped.scopeCheckSignature rs) ≡ True →
  ∀ fl → IsLeft (verify rs fl)
scopeLeft-permanent rs h fl = go (SC.Scoped.scopeCheckSignature rs) refl h
  where
    @0 go : (sc : Either String (Signature {{SC.buildGlobals rs}})) →
            SC.Scoped.scopeCheckSignature rs ≡ sc →
            isLeftB sc ≡ True →
            IsLeft (verify rs fl)
    go (Left e) eq _ = go2 (SC.Scoped.checkRawSignature rs fl) refl (trans (cong (either Left _) eq) refl)
      where
        @0 go2 : (r : _) →
                 (eqr : SC.Scoped.checkRawSignature rs fl ≡ r) →
                 r ≡ Left e →
                 IsLeft (verifyFrom rs fl r eqr)
        go2 (Left _) _ refl = tt

------------------------------------------------------------------------
-- Category A — Parameters (N01–N06)

-- N01: Too few parameter arguments to `List` (`RData 0 [] []`) — permanent scope rejection
rs-neg01-tooFewPars : RawSignature
rs-neg01-tooFewPars = MkRawSignature
  (MkRawDefEntry "bad" QOmega (tySet0 (RData 0 [] [])) RAxiomDef ∷ [])
  (dataListRaw 0 ∷ []) []

-- N02: Too many parameter arguments to `List` (`RData 0 (set0 ∷ set0 ∷ []) []`) — permanent scope rejection
rs-neg02-tooManyPars : RawSignature
rs-neg02-tooManyPars = MkRawSignature
  (MkRawDefEntry "bad" QOmega (tySet0 (RData 0 (RSort (RSTyp RLZero) ∷ RSort (RSTyp RLZero) ∷ []) [])) RAxiomDef ∷ [])
  (dataListRaw 0 ∷ []) []

-- N03: Out-of-scope variable in datatype parameter telescope — permanent scope rejection
rs-neg03-parOutOfScope : RawSignature
rs-neg03-parOutOfScope = MkRawSignature []
  (MkRawDataEntry "Bad" (RSTyp RLZero) ((QOmega , tySet0 (RVar 5)) ∷ []) [] [] ∷ []) []

-- N04: Constructor field referencing out-of-scope parameter — permanent scope rejection
rs-neg04-conFieldOutOfScope : RawSignature
rs-neg04-conFieldOutOfScope = MkRawSignature []
  (MkRawDataEntry "Bad" (RSTyp RLZero) ((QOmega , set0) ∷ []) []
     (MkRawConEntry "mk" ((QOmega , tySet0 (RVar 3)) ∷ []) [] ∷ []) ∷ []) []

-- N05: Ill-typed parameter argument (`List zero` where `zero : Nat`, not `Set₀`) — scope-valid, `verify` rejects (typing)
rs-neg05-illTypedPar : RawSignature
rs-neg05-illTypedPar = MkRawSignature
  (MkRawDefEntry "bad" QOmega (tySet0 (RData 1 (rZero0 ∷ []) [])) RAxiomDef ∷ [])
  (dataNatRaw ∷ dataListRaw 1 ∷ []) []

-- N06: Parameter sort annotation mismatch (`A : Set₀` annotated with `RSTyp RLZero` instead of `Set₁`) — `verify` rejects (typing)
rs-neg06-parSortMismatch : RawSignature
rs-neg06-parSortMismatch = MkRawSignature []
  (MkRawDataEntry "Bad" (RSTyp RLZero) ((QOmega , tySet0 (RSort (RSTyp RLZero))) ∷ []) [] [] ∷ []) []

------------------------------------------------------------------------
-- Category B — Indices (N07–N14)

-- N07: Too few index arguments to `Fin` (`RData 1 [] []`) — permanent scope rejection
rs-neg07-tooFewIxs : RawSignature
rs-neg07-tooFewIxs = MkRawSignature
  (MkRawDefEntry "bad" QOmega (tySet0 (RData 1 [] [])) RAxiomDef ∷ [])
  (dataNatRaw ∷ dataFinRaw 1 ∷ []) []

-- N08: Too many index arguments to `Fin` (`RData 1 [] (zero ∷ zero ∷ [])`) — permanent scope rejection
rs-neg08-tooManyIxs : RawSignature
rs-neg08-tooManyIxs = MkRawSignature
  (MkRawDefEntry "bad" QOmega (tySet0 (RData 1 [] (rZero0 ∷ rZero0 ∷ []))) RAxiomDef ∷ [])
  (dataNatRaw ∷ dataFinRaw 1 ∷ []) []

-- N09: Constructor return-index count mismatch (`fzero` returns 0 indices instead of 1) — permanent scope rejection
rs-neg09-conIxArity : RawSignature
rs-neg09-conIxArity = MkRawSignature []
  (dataNatRaw
   ∷ MkRawDataEntry "BadFin" (RSTyp RLZero) [] ((QOmega , tyNat0) ∷ [])
       (MkRawConEntry "bfz" [] [] ∷ [])
   ∷ []) []

-- N10: Constructor return-index out-of-scope variable — permanent scope rejection
rs-neg10-conIxOutOfScope : RawSignature
rs-neg10-conIxOutOfScope = MkRawSignature []
  (dataNatRaw
   ∷ MkRawDataEntry "BadFin" (RSTyp RLZero) [] ((QOmega , tyNat0) ∷ [])
       (MkRawConEntry "bfz" [] (RVar 5 ∷ []) ∷ [])
   ∷ []) []

-- N11: Constructor return-index ill-typed (`BadFin` returns `Set₀` where `Nat` expected) — `verify` rejects (typing)
rs-neg11-conIxIllTyped : RawSignature
rs-neg11-conIxIllTyped = MkRawSignature []
  (dataNatRaw
   ∷ MkRawDataEntry "BadFin" (RSTyp RLZero) [] ((QOmega , tyNat0) ∷ [])
       (MkRawConEntry "bfz" [] (RSort (RSTyp RLZero) ∷ []) ∷ [])
   ∷ []) []

-- N12: Dependent index mismatch (`DepIx A (suc zero) vnil`, where `vnil : Vec A zero`) — `verify` rejects (typing)
rs-neg12-depIxMismatch : RawSignature
rs-neg12-depIxMismatch = MkRawSignature
  (MkRawDefEntry "bad" QOmega
     (tySet1 (RPi QOmega set0 (tySet0 (RData 2 (RVar 0 ∷ []) (rSuc0 rZero0 ∷ RDataCon 1 0 [] ∷ [])))))
     RAxiomDef ∷ [])
  (dataNatRaw ∷ dataVecRaw 1 ∷ dataDepIxRaw ∷ []) []

-- N13: Constructor return index mismatch in function body (`vnil` returned for `Vec A (suc zero)`) — `verify` rejects (typing)
rs-neg13-bodyIxMismatch : RawSignature
rs-neg13-bodyIxMismatch = MkRawSignature
  (MkRawDefEntry "bad" QOmega
     (tySet1 (RPi QOmega set0 (tySet0 (RData 1 (RVar 0 ∷ []) (rSuc0 rZero0 ∷ [])))))
     (RFunctionDef (RLam (RDataCon 1 0 []))) ∷ [])
  (dataNatRaw ∷ dataVecRaw 1 ∷ []) []

-- N14: Index telescope ill-typed (`data BadIx : zero → Set₀`) — `verify` rejects (typing)
rs-neg14-ixTelIllTyped : RawSignature
rs-neg14-ixTelIllTyped = MkRawSignature []
  (dataNatRaw
   ∷ MkRawDataEntry "BadIx" (RSTyp RLZero) [] ((QOmega , tySet0 rZero0) ∷ []) []
   ∷ []) []

------------------------------------------------------------------------
-- Category C — Positivity (N15–N19)

-- N15: Direct negative occurrence (`data Bad where mk : (Bad → Bad) → Bad`) — `verify` rejects (positivity)
rs-neg15-directNeg : RawSignature
rs-neg15-directNeg = MkRawSignature []
  (MkRawDataEntry "Bad" (RSTyp RLZero) [] []
     (MkRawConEntry "mk"
        ((QOmega , tySet0 (RPi QOmega (tySet0 (RData 0 [] [])) (tySet0 (RData 0 [] [])))) ∷ []) []
      ∷ [])
   ∷ []) []

-- N16: Parameterized negative occurrence (`data BadP A where mk : (BadP A → A) → BadP A`) — `verify` rejects (positivity)
rs-neg16-parNeg : RawSignature
rs-neg16-parNeg = MkRawSignature []
  (MkRawDataEntry "BadP" (RSTyp RLZero) ((QOmega , set0) ∷ []) []
     (MkRawConEntry "mk"
        ((QOmega , tySet0 (RPi QOmega (tySet0 (RData 0 (RVar 0 ∷ []) [])) (tySet0 (RVar 1)))) ∷ []) []
      ∷ [])
   ∷ []) []

-- N17: Double-negative occurrence (`data Bad2 where mk : ((Bad2 → Nat) → Nat) → Bad2`) — `verify` rejects (positivity)
rs-neg17-doubleNeg : RawSignature
rs-neg17-doubleNeg = MkRawSignature []
  (dataNatRaw
   ∷ MkRawDataEntry "Bad2" (RSTyp RLZero) [] []
       (MkRawConEntry "mk"
          ((QOmega , tySet0 (RPi QOmega (tySet0 (RPi QOmega (tySet0 (RData 1 [] [])) tyNat0)) tyNat0)) ∷ []) []
        ∷ [])
   ∷ []) []

-- N18: Negative occurrence through datatype parameter (`NegF A = (A → Nat) → NegF A`, `BadNest = NegF BadNest → BadNest`) — `verify` rejects (nested positivity)
rs-neg18-nestedNeg : RawSignature
rs-neg18-nestedNeg = MkRawSignature []
  (dataNatRaw
   ∷ MkRawDataEntry "NegF" (RSTyp RLZero) ((QOmega , set0) ∷ []) []
       (MkRawConEntry "mkNeg"
          ((QOmega , tySet0 (RPi QOmega (tySet0 (RVar 0)) tyNat0)) ∷ []) [] ∷ [])
   ∷ MkRawDataEntry "BadNest" (RSTyp RLZero) [] []
       (MkRawConEntry "bn" ((QOmega , tySet0 (RData 1 (RData 2 [] [] ∷ []) [])) ∷ []) [] ∷ [])
   ∷ []) []

------------------------------------------------------------------------
-- Category D — Case Expressions & Branches (N20–N28)

-- N20: Unknown datatype in `RCase 5 ...` — permanent scope rejection
rs-neg20-caseUnknownData : RawSignature
rs-neg20-caseUnknownData = MkRawSignature
  (MkRawDefEntry "bad" QOmega (tySet0 (RPi QOmega tyNat0 tyNat0))
     (RFunctionDef (RLam (RCase 5 (RVar 0) [] tyNat0))) ∷ [])
  (dataNatRaw ∷ []) []

-- N21: Duplicate constructor tag in `RCase` branches — permanent scope rejection
rs-neg21-caseDupBranch : RawSignature
rs-neg21-caseDupBranch = MkRawSignature
  (MkRawDefEntry "bad" QOmega (tySet0 (RPi QOmega tyNat0 tyNat0))
     (RFunctionDef (RLam (RCase 0 (RVar 0) (RBBranch 0 rZero0 ∷ RBBranch 0 rZero0 ∷ []) tyNat0))) ∷ [])
  (dataNatRaw ∷ []) []

-- N22: Missing branch in `RCase` (`Nat` with only `zero` branch) — permanent scope rejection
rs-neg22-caseMissingBranch : RawSignature
rs-neg22-caseMissingBranch = MkRawSignature
  (MkRawDefEntry "bad" QOmega (tySet0 (RPi QOmega tyNat0 tyNat0))
     (RFunctionDef (RLam (RCase 0 (RVar 0) (RBBranch 0 rZero0 ∷ []) tyNat0))) ∷ [])
  (dataNatRaw ∷ []) []

-- N23: Out-of-scope variable in `RCase` branch body — permanent scope rejection
rs-neg23-caseBodyOutOfScope : RawSignature
rs-neg23-caseBodyOutOfScope = MkRawSignature
  (MkRawDefEntry "bad" QOmega (tySet0 (RPi QOmega tyNat0 tyNat0))
     (RFunctionDef (RLam (RCase 0 (RVar 0) (RBBranch 0 (RVar 9) ∷ RBBranch 1 rZero0 ∷ []) tyNat0))) ∷ [])
  (dataNatRaw ∷ []) []

-- N24: Out-of-scope variable in `RCase` motive — permanent scope rejection
rs-neg24-caseMotiveOutOfScope : RawSignature
rs-neg24-caseMotiveOutOfScope = MkRawSignature
  (MkRawDefEntry "bad" QOmega (tySet0 (RPi QOmega tyNat0 tyNat0))
     (RFunctionDef (RLam (RCase 0 (RVar 0) (RBBranch 0 rZero0 ∷ RBBranch 1 rZero0 ∷ []) (tySet0 (RVar 9))))) ∷ [])
  (dataNatRaw ∷ []) []

-- N25: Invalid `RBAbsurd` on satisfiable branch (`vcons` marked absurd on `Vec A (suc n)`) — `verify` rejects (unification)
rs-neg25-badAbsurdVec : RawSignature
rs-neg25-badAbsurdVec = MkRawSignature
  (MkRawDefEntry "badHead" QOmega
     (tySet1 (RPi QOmega set0 (tySet0 (RPi QOmega tyNat0
       (tySet0 (RPi QOmega (tySet0 (RData 1 (RVar 1 ∷ []) (rSuc0 (RVar 0) ∷ []))) (tySet0 (RVar 2))))))))
     (RFunctionDef (RLam (RLam (RLam (RCase 1 (RVar 0) (RBAbsurd 0 ∷ RBAbsurd 1 ∷ []) (tySet0 (RVar 4))))))) ∷ [])
  (dataNatRaw ∷ dataVecRaw 1 ∷ []) []

-- N26: Invalid `RBAbsurd` on non-indexed `Nat` (`zero` marked absurd) — `verify` rejects (unification)
rs-neg26-badAbsurdNat : RawSignature
rs-neg26-badAbsurdNat = MkRawSignature
  (MkRawDefEntry "badNat" QOmega (tySet0 (RPi QOmega tyNat0 tyNat0))
     (RFunctionDef (RLam (RCase 0 (RVar 0) (RBAbsurd 0 ∷ RBBranch 1 (RVar 0) ∷ []) tyNat0))) ∷ [])
  (dataNatRaw ∷ []) []

-- N27: Branch body type mismatch against motive (`zero` returns `Set₀` when motive is `Nat`) — `verify` rejects (typing)
rs-neg27-branchTypeMismatch : RawSignature
rs-neg27-branchTypeMismatch = MkRawSignature
  (MkRawDefEntry "badBranch" QOmega (tySet0 (RPi QOmega tyNat0 tyNat0))
     (RFunctionDef (RLam (RCase 0 (RVar 0) (RBBranch 0 (RSort (RSTyp RLZero)) ∷ RBBranch 1 (RVar 0) ∷ []) tyNat0))) ∷ [])
  (dataNatRaw ∷ []) []

-- N28: Scrutinee type mismatch in `RCase` (casing on `Fin` as `Nat`) — `verify` rejects (typing)
rs-neg28-scrutineeMismatch : RawSignature
rs-neg28-scrutineeMismatch = MkRawSignature
  (MkRawDefEntry "badScrut" QOmega
     (tySet0 (RPi QOmega tyNat0 (tySet0 (RPi QOmega (tySet0 (RData 1 [] (RVar 0 ∷ []))) tyNat0))))
     (RFunctionDef (RLam (RLam (RCase 0 (RVar 0) (RBBranch 0 rZero0 ∷ RBBranch 1 rZero0 ∷ []) tyNat0)))) ∷ [])
  (dataNatRaw ∷ dataFinRaw 1 ∷ []) []

------------------------------------------------------------------------
-- Category E — Records & Projections (N29–N32)

recWrapNeg : RawRecEntry
recWrapNeg = MkRawRecEntry "Wrap" (RSTyp RLZero) True False ((QOmega , set0) ∷ []) ((QOmega , rVar0) ∷ [])

-- N29: Unknown record in `RRec 3 []` — permanent scope rejection
rs-neg29-unknownRec : RawSignature
rs-neg29-unknownRec = MkRawSignature
  (MkRawDefEntry "bad" QOmega (tySet0 (RRec 3 [])) RAxiomDef ∷ []) [] (recWrapNeg ∷ [])

-- N30: Unknown projection field index `RProj 0 (RVar 0) 5` on 1-field `Wrap` — permanent scope rejection
rs-neg30-unknownProj : RawSignature
rs-neg30-unknownProj = MkRawSignature
  (MkRawDefEntry "bad" QOmega
     (tySet1 (RPi QOmega set0 (tySet0 (RPi QOmega (tySet0 (RRec 0 (RVar 0 ∷ []))) (tySet0 (RVar 1))))))
     (RFunctionDef (RLam (RLam (RProj 0 (RVar 0) 5)))) ∷ []) [] (recWrapNeg ∷ [])

-- N31: Record constructor arity mismatch (`RRecCon 0 []` on 1-field `Wrap`) — permanent scope rejection
rs-neg31-recConArity : RawSignature
rs-neg31-recConArity = MkRawSignature
  (MkRawDefEntry "bad" QOmega
     (tySet1 (RPi QOmega set0 (tySet0 (RRec 0 (RVar 0 ∷ [])))))
     (RFunctionDef (RLam (RRecCon 0 []))) ∷ []) [] (recWrapNeg ∷ [])

-- N32: Record field sort exceeds declared record sort (`record BadRec : Set₀ where f : Set₀`) — `verify` rejects (universe bound)
rs-neg32-recUniverseBound : RawSignature
rs-neg32-recUniverseBound = MkRawSignature [] []
  (MkRawRecEntry "BadRec" (RSTyp RLZero) True False [] ((QOmega , set0) ∷ []) ∷ [])

------------------------------------------------------------------------
-- Category F — Recursion & Termination (N33–N36)

-- N33: Non-decreasing self-recursion (`loop n = loop n`) — `verify` rejects (termination)
rs-neg33-loopNat : RawSignature
rs-neg33-loopNat = MkRawSignature
  (MkRawDefEntry "loop" QOmega (tySet0 (RPi QOmega tyNat0 tyNat0))
     (RFunctionDef (RLam (RApp (RDef 0) (RVar 0)))) ∷ [])
  (dataNatRaw ∷ []) []

-- N34: Increasing self-recursion (`grow n = grow (suc n)`) — `verify` rejects (termination)
rs-neg34-growNat : RawSignature
rs-neg34-growNat = MkRawSignature
  (MkRawDefEntry "grow" QOmega (tySet0 (RPi QOmega tyNat0 tyNat0))
     (RFunctionDef (RLam (RApp (RDef 0) (rSuc0 (RVar 0))))) ∷ [])
  (dataNatRaw ∷ []) []

-- N35: Non-decreasing indexed recursion (`badVec A n v = badVec A n v`) — `verify` rejects (termination)
rs-neg35-loopVec : RawSignature
rs-neg35-loopVec = MkRawSignature
  (MkRawDefEntry "badVec" QOmega
     (tySet1 (RPi QOmega set0 (tySet0 (RPi QOmega tyNat0
       (tySet0 (RPi QOmega (tySet0 (RData 1 (RVar 1 ∷ []) (RVar 0 ∷ []))) tyNat0))))))
     (RFunctionDef (RLam (RLam (RLam (RApp (RApp (RApp (RDef 0) (RVar 2)) (RVar 1)) (RVar 0)))))) ∷ [])
  (dataNatRaw ∷ dataVecRaw 1 ∷ []) []

@0 sc-neg35 : RawSignatureScoped rs-neg35-loopVec
sc-neg35 = fromJust-ok (recognizeRawSignatureScoped rs-neg35-loopVec) refl

------------------------------------------------------------------------
-- MECHANIZED NEGATIVE REGRESSION PROOFS (N01–N36)

opaque
  unfolding ScopeThings RScope
            SC.listToScope SC.listToRScope SC.singListScope SC.singListRScope
            SC.lookupList SC.lookupListR
            SC.scopeCheckNatIn SC.scopeCheckNatInGo SC.scopeCheckNatInR SC.scopeCheckNatInRGo
            SC.Scoped.ScopeCheckThings
            SC.Scoped.buildDefTab SC.Scoped.buildDataTab
            SC.Scoped.buildRecTab SC.Scoped.buildAllConTab
            SC.Scoped.lookupDefTab SC.Scoped.lookupDataTab
            SC.Scoped.lookupRecTab SC.Scoped.lookupAllConTab SC.Scoped.lookupConTab SC.Scoped.scopeZeros
            SRV.recognizeSourceRecIn SSD.lookupDC SSD.extendDCR

  -- Category A: Parameters (N01–N06)
  @0 neg01-tooFewPars-permanent : ∀ fl → IsLeft (verify rs-neg01-tooFewPars fl)
  neg01-tooFewPars-permanent = scopeLeft-permanent rs-neg01-tooFewPars refl

  @0 neg02-tooManyPars-permanent : ∀ fl → IsLeft (verify rs-neg02-tooManyPars fl)
  neg02-tooManyPars-permanent = scopeLeft-permanent rs-neg02-tooManyPars refl

  @0 neg03-parOutOfScope-permanent : ∀ fl → IsLeft (verify rs-neg03-parOutOfScope fl)
  neg03-parOutOfScope-permanent = scopeLeft-permanent rs-neg03-parOutOfScope refl

  @0 neg04-conFieldOutOfScope-permanent : ∀ fl → IsLeft (verify rs-neg04-conFieldOutOfScope fl)
  neg04-conFieldOutOfScope-permanent = scopeLeft-permanent rs-neg04-conFieldOutOfScope refl

  @0 neg05-illTypedPar-rejected : IsLeft (verify rs-neg05-illTypedPar (fuelOfNat 12))
  neg05-illTypedPar-rejected = fromLeft-ok (verify rs-neg05-illTypedPar (fuelOfNat 12)) refl

  @0 neg06-parSortMismatch-rejected : IsLeft (verify rs-neg06-parSortMismatch (fuelOfNat 12))
  neg06-parSortMismatch-rejected = fromLeft-ok (verify rs-neg06-parSortMismatch (fuelOfNat 12)) refl

  -- Category B: Indices (N07–N14)
  @0 neg07-tooFewIxs-permanent : ∀ fl → IsLeft (verify rs-neg07-tooFewIxs fl)
  neg07-tooFewIxs-permanent = scopeLeft-permanent rs-neg07-tooFewIxs refl

  @0 neg08-tooManyIxs-permanent : ∀ fl → IsLeft (verify rs-neg08-tooManyIxs fl)
  neg08-tooManyIxs-permanent = scopeLeft-permanent rs-neg08-tooManyIxs refl

  @0 neg09-conIxArity-permanent : ∀ fl → IsLeft (verify rs-neg09-conIxArity fl)
  neg09-conIxArity-permanent = scopeLeft-permanent rs-neg09-conIxArity refl

  @0 neg10-conIxOutOfScope-permanent : ∀ fl → IsLeft (verify rs-neg10-conIxOutOfScope fl)
  neg10-conIxOutOfScope-permanent = scopeLeft-permanent rs-neg10-conIxOutOfScope refl

  @0 neg11-conIxIllTyped-rejected : IsLeft (verify rs-neg11-conIxIllTyped (fuelOfNat 12))
  neg11-conIxIllTyped-rejected = fromLeft-ok (verify rs-neg11-conIxIllTyped (fuelOfNat 12)) refl

  @0 neg12-depIxMismatch-rejected : IsLeft (verify rs-neg12-depIxMismatch (fuelOfNat 14))
  neg12-depIxMismatch-rejected = fromLeft-ok (verify rs-neg12-depIxMismatch (fuelOfNat 14)) refl

  @0 neg13-bodyIxMismatch-rejected : IsLeft (verify rs-neg13-bodyIxMismatch (fuelOfNat 12))
  neg13-bodyIxMismatch-rejected = fromLeft-ok (verify rs-neg13-bodyIxMismatch (fuelOfNat 12)) refl

  @0 neg14-ixTelIllTyped-rejected : IsLeft (verify rs-neg14-ixTelIllTyped (fuelOfNat 12))
  neg14-ixTelIllTyped-rejected = fromLeft-ok (verify rs-neg14-ixTelIllTyped (fuelOfNat 12)) refl

  -- Category C: Positivity (N15–N19)
  @0 neg15-directNeg-rejected : IsLeft (verify rs-neg15-directNeg (fuelOfNat 12))
  neg15-directNeg-rejected = fromLeft-ok (verify rs-neg15-directNeg (fuelOfNat 12)) refl

  @0 neg16-parNeg-rejected : IsLeft (verify rs-neg16-parNeg (fuelOfNat 12))
  neg16-parNeg-rejected = fromLeft-ok (verify rs-neg16-parNeg (fuelOfNat 12)) refl

  @0 neg17-doubleNeg-rejected : IsLeft (verify rs-neg17-doubleNeg (fuelOfNat 12))
  neg17-doubleNeg-rejected = fromLeft-ok (verify rs-neg17-doubleNeg (fuelOfNat 12)) refl

  @0 neg18-nestedNeg-rejected : IsLeft (verify rs-neg18-nestedNeg (fuelOfNat 14))
  neg18-nestedNeg-rejected = fromLeft-ok (verify rs-neg18-nestedNeg (fuelOfNat 14)) refl

  -- N19: General structural witness impossibility (`¬ NoOccStruct`) AND recognizer rejection (`Nothing`)
  -- whenever `dataRank pr d < r ≡ False` (e.g. self-occurrence in `rs-neg15-directNeg`!).
  @0 neg19-noOccStruct-impossible :
    ∀ {{@0 g : Globals}} {{@0 sig : Signature}} {pr r} {d : Globals.NameData g}
      {ps : TermS (Monoid.mempty iMonoidScope) (Globals.dataParScope g d)}
      {is : TermS (Monoid.mempty iMonoidScope) (Globals.dataIxScope g d)} →
      (dataRank pr d < r) ≡ False →
      (NoOccStruct pr r CtxEmpty (TData d ps is) → ⊥)
      × (recognizeNoOccStruct pr r CtxEmpty (TData d ps is) ≡ Nothing)
  neg19-noOccStruct-impossible {pr = pr} {r = r} {d = d} {ps = ps} {is = is} eq =
    (λ { (noData lt _ _) → noFT (trans (sym eq) lt) }) ,
    go (recognizeNoOccStruct pr r CtxEmpty (TData d ps is))
    where
      @0 noFT : ∀ {A : Set} → False ≡ True → A
      noFT ()
      @0 go : (m : Maybe (NoOccStruct pr r CtxEmpty (TData d ps is))) → m ≡ Nothing
      go Nothing                = refl
      go (Just (noData lt _ _)) = noFT (trans (sym eq) lt)

  -- Category D: Case Expressions & Branches (N20–N28)
  @0 neg20-caseUnknownData-permanent : ∀ fl → IsLeft (verify rs-neg20-caseUnknownData fl)
  neg20-caseUnknownData-permanent = scopeLeft-permanent rs-neg20-caseUnknownData refl

  @0 neg21-caseDupBranch-permanent : ∀ fl → IsLeft (verify rs-neg21-caseDupBranch fl)
  neg21-caseDupBranch-permanent = scopeLeft-permanent rs-neg21-caseDupBranch refl

  @0 neg22-caseMissingBranch-permanent : ∀ fl → IsLeft (verify rs-neg22-caseMissingBranch fl)
  neg22-caseMissingBranch-permanent = scopeLeft-permanent rs-neg22-caseMissingBranch refl

  @0 neg23-caseBodyOutOfScope-permanent : ∀ fl → IsLeft (verify rs-neg23-caseBodyOutOfScope fl)
  neg23-caseBodyOutOfScope-permanent = scopeLeft-permanent rs-neg23-caseBodyOutOfScope refl

  @0 neg24-caseMotiveOutOfScope-permanent : ∀ fl → IsLeft (verify rs-neg24-caseMotiveOutOfScope fl)
  neg24-caseMotiveOutOfScope-permanent = scopeLeft-permanent rs-neg24-caseMotiveOutOfScope refl

  @0 neg25-badAbsurdVec-rejected : IsLeft (verify rs-neg25-badAbsurdVec (fuelOfNat 14))
  neg25-badAbsurdVec-rejected = fromLeft-ok (verify rs-neg25-badAbsurdVec (fuelOfNat 14)) refl

  @0 neg26-badAbsurdNat-rejected : IsLeft (verify rs-neg26-badAbsurdNat (fuelOfNat 12))
  neg26-badAbsurdNat-rejected = fromLeft-ok (verify rs-neg26-badAbsurdNat (fuelOfNat 12)) refl

  @0 neg27-branchTypeMismatch-rejected : IsLeft (verify rs-neg27-branchTypeMismatch (fuelOfNat 12))
  neg27-branchTypeMismatch-rejected = fromLeft-ok (verify rs-neg27-branchTypeMismatch (fuelOfNat 12)) refl

  @0 neg28-scrutineeMismatch-rejected : IsLeft (verify rs-neg28-scrutineeMismatch (fuelOfNat 12))
  neg28-scrutineeMismatch-rejected = fromLeft-ok (verify rs-neg28-scrutineeMismatch (fuelOfNat 12)) refl

  -- Category E: Records & Projections (N29–N32)
  @0 neg29-unknownRec-permanent : ∀ fl → IsLeft (verify rs-neg29-unknownRec fl)
  neg29-unknownRec-permanent = scopeLeft-permanent rs-neg29-unknownRec refl

  @0 neg30-unknownProj-permanent : ∀ fl → IsLeft (verify rs-neg30-unknownProj fl)
  neg30-unknownProj-permanent = scopeLeft-permanent rs-neg30-unknownProj refl

  @0 neg31-recConArity-permanent : ∀ fl → IsLeft (verify rs-neg31-recConArity fl)
  neg31-recConArity-permanent = scopeLeft-permanent rs-neg31-recConArity refl

  @0 neg32-recUniverseBound-rejected : IsLeft (verify rs-neg32-recUniverseBound (fuelOfNat 12))
  neg32-recUniverseBound-rejected = fromLeft-ok (verify rs-neg32-recUniverseBound (fuelOfNat 12)) refl

  -- Category F: Recursion & Termination (N33–N36)
  @0 neg33-loopNat-rejected : IsLeft (verify rs-neg33-loopNat (fuelOfNat 12))
  neg33-loopNat-rejected = fromLeft-ok (verify rs-neg33-loopNat (fuelOfNat 12)) refl

  @0 neg34-growNat-rejected : IsLeft (verify rs-neg34-growNat (fuelOfNat 12))
  neg34-growNat-rejected = fromLeft-ok (verify rs-neg34-growNat (fuelOfNat 12)) refl

  @0 neg35-loopVec-rejected : IsLeft (verify rs-neg35-loopVec (fuelOfNat 14))
  neg35-loopVec-rejected = fromLeft-ok (verify rs-neg35-loopVec (fuelOfNat 14)) refl

  -- N36: Automatic source-recursion recognizer rejects non-decreasing indexed `badVec`!
  @0 neg36-loopVec-recognizer-rejects :
    SRV.recognizeSourceRecDefs rs-neg35-loopVec (scopedSigOf sc-neg35) (λ _ → 0) (λ _ → Suc (Suc Zero)) ≡ Nothing
  neg36-loopVec-recognizer-rejects with scopedSigOf sc-neg35 | scopedEqOf sc-neg35
  ... | _ | refl = refl

  -- Check that the failure comes from cycle detection at these budgets.
  @0 neg33-loopNat-cycle :
    verify rs-neg33-loopNat (fuelOfNat 12) ≡
      Left "termination check failed: non-terminating recursive call cycle detected"
  neg33-loopNat-cycle = refl

  @0 neg34-growNat-cycle :
    verify rs-neg34-growNat (fuelOfNat 12) ≡
      Left "termination check failed: non-terminating recursive call cycle detected"
  neg34-growNat-cycle = refl

  @0 neg35-loopVec-cycle :
    verify rs-neg35-loopVec (fuelOfNat 14) ≡
      Left "termination check failed: non-terminating recursive call cycle detected"
  neg35-loopVec-cycle = refl
