{-# OPTIONS --erasure #-}

-- | Shared raw datatype builders for C05's indexed, recursive, and negative audits.
--
-- Keeps raw AST builders in a lightweight proof-free module so audit suites
-- remain decoupled and fast to check under the 8 GiB memory limit.
--
-- Zero postulates, zero holes, zero unsafe pragmas.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
import Agda.Core.Checkers.ScopeCheck as SC

open import Agda.Core.Metatheory.RawScopeCompleteness
open import Agda.Core.Metatheory.ContextCompleteness
open import Agda.Core.Metatheory.DeclarationCompleteness
open import Agda.Core.Metatheory.SignatureCompleteness
open import Agda.Core.Metatheory.DefinitionRankCompleteness
import Agda.Core.Metatheory.DefinitionDependencies as DD
import Agda.Core.Metatheory.SourceStructuralRecursion as SSR
open import Agda.Core.Metatheory.StructuralSignature
open import Agda.Core.Metatheory.IndexedDatatypeCompleteness
open import Agda.Core.Metatheory.DependentRecordCompleteness
open import Agda.Core.Metatheory.DependentSignatureCompleteness
open import Agda.Core.Metatheory.ParameterizedProgramAudit

module Agda.Core.Metatheory.IndexedRawBuilders where

-- Transport `DependentRecursiveSignature` along `scopedSigOf sc ≡ sig`.
@0 drs-transport : ∀ {rs} (sc : RawSignatureScoped rs)
  (sig : Signature {{SC.buildGlobals rs}}) →
  scopedSigOf sc ≡ sig →
  (pe : PosRankEvidence rs sig) →
  (∀ d → StructuralIndexedDatatype {{SC.buildGlobals rs}} {{sig}} (sing sig) d) →
  (let pr = posRankOf pe
   in ∀ f → StructurallyBoundedDef {{SC.buildGlobals rs}} {{sig}} pr f) →
  (let pr = posRankOf pe
   in ∀ d c → StructuralIndexedCon {{SC.buildGlobals rs}} {{sig}} pr d c) →
  (let pr = posRankOf pe
   in ∀ rn → StructuralRecord {{SC.buildGlobals rs}} {{sig}} pr rn) →
  (∀ f → CoveredDef {{SC.buildGlobals rs}} {{sig}} (sing sig) f) →
  (ord : DD.DefOrder rs sig) →
  (decArg : Nat → Index) →
  SSR.SourceRecDefs rs sig ord decArg →
  DependentRecursiveSignature rs
drs-transport sc .(scopedSigOf sc) refl pe dt dr cs rc df ord decArg hRec =
  dependentRecursiveSignature sc pe dt dr cs rc df ord decArg hRec

rNat0 : RawTerm
rNat0 = RData 0 [] []

tyNat0 : RawType
tyNat0 = tySet0 rNat0

rZero0 : RawTerm
rZero0 = RDataCon 0 0 []

rSuc0 : RawTerm → RawTerm
rSuc0 t = RDataCon 0 1 (t ∷ [])

-- `data Fin : Nat → Set₀` (assumes `Nat` = data 0, `Fin` = data `dFin`)
dataFinRaw : Nat → RawDataEntry
dataFinRaw dFin = MkRawDataEntry "Fin" (RSTyp RLZero) [] ((QOmega , tyNat0) ∷ [])
  (MkRawConEntry "fzero" ((QOmega , tyNat0) ∷ []) (rSuc0 (RVar 0) ∷ [])
   ∷ MkRawConEntry "fsuc" ((QOmega , tyNat0) ∷ (QOmega , tySet0 (RData dFin [] (RVar 0 ∷ []))) ∷ []) (rSuc0 (RVar 1) ∷ [])
   ∷ [])

-- `data Vec (A : Set₀) : Nat → Set₀` (assumes `Nat` = data 0, `Vec` = data `dVec`)
dataVecRaw : Nat → RawDataEntry
dataVecRaw dVec = MkRawDataEntry "Vec" (RSTyp RLZero) ((QOmega , set0) ∷ []) ((QOmega , tyNat0) ∷ [])
  (MkRawConEntry "vnil" [] (rZero0 ∷ [])
   ∷ MkRawConEntry "vcons"
       ((QOmega , tyNat0)
        ∷ (QOmega , tySet0 (RVar 1))
        ∷ (QOmega , tySet0 (RData dVec (RVar 2 ∷ []) (RVar 1 ∷ [])))
        ∷ [])
       (rSuc0 (RVar 2) ∷ [])
   ∷ [])

-- `data Eq (A : Set₀) (x : A) : A → Set₀ where refl : Eq A x x`
dataEqRaw : RawDataEntry
dataEqRaw = MkRawDataEntry "Eq" (RSTyp RLZero)
  ((QOmega , set0) ∷ (QOmega , tySet0 (RVar 0)) ∷ [])
  ((QOmega , tySet0 (RVar 1)) ∷ [])
  (MkRawConEntry "refl" [] (RVar 0 ∷ []) ∷ [])

-- `data Le : Nat → Nat → Set₀` (data 0 = Nat, data 1 = Le)
dataLeRaw : RawDataEntry
dataLeRaw = MkRawDataEntry "Le" (RSTyp RLZero) [] ((QOmega , tyNat0) ∷ (QOmega , tyNat0) ∷ [])
  (MkRawConEntry "leZero" ((QOmega , tyNat0) ∷ []) (rZero0 ∷ RVar 0 ∷ [])
   ∷ MkRawConEntry "leSuc"
       ((QOmega , tyNat0) ∷ (QOmega , tyNat0) ∷ (QOmega , tySet0 (RData 1 [] (RVar 1 ∷ RVar 0 ∷ []))) ∷ [])
       (rSuc0 (RVar 2) ∷ rSuc0 (RVar 1) ∷ [])
   ∷ [])

-- `data DepIx (A : Set₀) : (n : Nat) → Vec A n → Set₀ where depNil : DepIx A zero vnil`
-- (data 0 = Nat, data 1 = Vec, data 2 = DepIx)
dataDepIxRaw : RawDataEntry
dataDepIxRaw = MkRawDataEntry "DepIx" (RSTyp RLZero)
  ((QOmega , set0) ∷ [])
  ((QOmega , tyNat0) ∷ (QOmega , tySet0 (RData 1 (RVar 1 ∷ []) (RVar 0 ∷ []))) ∷ [])
  (MkRawConEntry "depNil" [] (rZero0 ∷ RDataCon 1 0 [] ∷ []) ∷ [])
