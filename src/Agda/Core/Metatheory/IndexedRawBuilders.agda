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

open import Agda.Core.Metatheory.ErasedCorrectness using (coerce-subBindKeep-id; coerce-subRefl)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (substTerm-id; substType-subToSubst-gen; lift-wk-agree; lookup-subToSubst; weakenType-id-gen)
open import Agda.Core.Metatheory.RawScopeCompleteness
open import Agda.Core.Metatheory.ContextCompleteness
open import Agda.Core.Metatheory.DeclarationCompleteness
open import Agda.Core.Metatheory.SignatureCompleteness
open import Agda.Core.Metatheory.DefinitionRankCompleteness
import Agda.Core.Metatheory.DefinitionDependencies as DD
import Agda.Core.Metatheory.SourceStructuralRecursion as SSR
import Agda.Core.Metatheory.DependentCompleteness as DC
import Agda.Core.Metatheory.LevelComparison as LC
open import Agda.Core.Metatheory.StructuralSignature
open import Agda.Core.Metatheory.IndexedDatatypeCompleteness
open import Agda.Core.Metatheory.DependentRecordCompleteness
open import Agda.Core.Metatheory.DependentSignatureCompleteness
open import Agda.Core.Metatheory.ParameterizedProgramAudit

module Agda.Core.Metatheory.IndexedRawBuilders where

------------------------------------------------------------------------
-- O(1) Lambda-Peeling Combinators (`DC.abstraction` + `LC.SortPath`)

private
  @0 b00 : ∀ {{@0 g : Globals}} {{@0 sig : Signature}} {@0 α} {Γ : Context α} →
           LC.Below Γ TLZero Zero TLZero
  b00 {{sig = sig}} =
    LC.bottom (⟨ sing sig ⟩ (More {{None}} ⟨ refl ⟩)) (LC.at-zero (⟨ sing sig ⟩ (More {{None}} ⟨ refl ⟩)))

  @0 b01 : ∀ {{@0 g : Globals}} {{@0 sig : Signature}} {@0 α} {Γ : Context α} →
           LC.Below Γ TLZero Zero (TLSuc TLZero)
  b01 {{sig = sig}} =
    LC.bottom (⟨ sing sig ⟩ (More {{None}} ⟨ refl ⟩)) (LC.at-suc (⟨ sing sig ⟩ (More {{None}} ⟨ refl ⟩)))

  @0 b11 : ∀ {{@0 g : Globals}} {{@0 sig : Signature}} {@0 α} {Γ : Context α} →
           LC.Below Γ (TLSuc TLZero) Zero (TLSuc TLZero)
  b11 {{sig = sig}} =
    LC.successor (⟨ sing sig ⟩ (More {{None}} ⟨ refl ⟩))
      (LC.bottom (⟨ sing sig ⟩ (More {{None}} ⟨ refl ⟩))
        (LC.consume (⟨ sing sig ⟩ (More {{None}} ⟨ refl ⟩))
          (LC.at-zero (⟨ sing sig ⟩ (More {{None}} ⟨ refl ⟩)))))

  @0 sp00 : ∀ {{@0 g : Globals}} {{@0 sig : Signature}} {@0 α} {Γ : Context α} →
            LC.SortPath Γ (STyp (TLMax TLZero TLZero)) (STyp TLZero)
  sp00 {{sig = sig}} =
    LC.types
      (LC.maximum-of (⟨ sing sig ⟩ (More {{None}} ⟨ refl ⟩)) b00 b00)
      (LC.bottom (⟨ sing sig ⟩ (More {{None}} ⟨ refl ⟩))
        (LC.left-max (⟨ sing sig ⟩ (More {{None}} ⟨ refl ⟩)) (LC.at-zero (⟨ sing sig ⟩ (More {{None}} ⟨ refl ⟩)))))

  @0 sp10 : ∀ {{@0 g : Globals}} {{@0 sig : Signature}} {@0 α} {Γ : Context α} →
            LC.SortPath Γ (STyp (TLMax (TLSuc TLZero) TLZero)) (STyp (TLSuc TLZero))
  sp10 {{sig = sig}} =
    LC.types
      (LC.maximum-of (⟨ sing sig ⟩ (More {{None}} ⟨ refl ⟩)) b11 b01)
      (LC.successor (⟨ sing sig ⟩ (More {{None}} ⟨ refl ⟩))
        (LC.bottom (⟨ sing sig ⟩ (More {{None}} ⟨ refl ⟩))
          (LC.left-max (⟨ sing sig ⟩ (More {{None}} ⟨ refl ⟩))
            (LC.consume (⟨ sing sig ⟩ (More {{None}} ⟨ refl ⟩))
              (LC.at-zero (⟨ sing sig ⟩ (More {{None}} ⟨ refl ⟩)))))))

  @0 sp11 : ∀ {{@0 g : Globals}} {{@0 sig : Signature}} {@0 α} {Γ : Context α} →
            LC.SortPath Γ (STyp (TLMax (TLSuc TLZero) (TLSuc TLZero))) (STyp (TLSuc TLZero))
  sp11 {{sig = sig}} =
    LC.types
      (LC.maximum-of (⟨ sing sig ⟩ (More {{None}} ⟨ refl ⟩)) b11 b11)
      (LC.successor (⟨ sing sig ⟩ (More {{None}} ⟨ refl ⟩))
        (LC.bottom (⟨ sing sig ⟩ (More {{None}} ⟨ refl ⟩))
          (LC.left-max (⟨ sing sig ⟩ (More {{None}} ⟨ refl ⟩))
            (LC.consume (⟨ sing sig ⟩ (More {{None}} ⟨ refl ⟩))
              (LC.at-zero (⟨ sing sig ⟩ (More {{None}} ⟨ refl ⟩)))))))

@0 renameTopType-id : ∀ {{@0 g : Globals}} {@0 α} {@0 x : Name} (r : Singleton α) (b : Type (α ▸ x)) →
  renameTopType {x = x} {y = x} r b ≡ b
renameTopType-id r b =
  trans (substType-subToSubst-gen (lift-wk-agree {σ = idSubst r} (lookup-subToSubst r subRefl)) b)
        (weakenType-id-gen (coerce-subBindKeep-id coerce-subRefl) b)

@0 chkLam00 : ∀ {{@0 g : Globals}} {{@0 sig : Signature}} {@0 α} {Γ : Context α}
  {x : Name} {q} {a : Term α} {b : Term (α ▸ x)} {u : Term (α ▸ x)} →
  DC.Forms (sing sig) Γ (El (STyp TLZero) a) →
  DC.Forms (sing sig) (Γ , x ∶ El (STyp TLZero) a) (El (STyp TLZero) b) →
  DC.Checks (sing sig) (Γ , x ∶ El (STyp TLZero) a) u (El (STyp TLZero) b) →
  DC.Checks (sing sig) Γ (TLam x u) (El (STyp TLZero) (TPi q x (El (STyp TLZero) a) (El (STyp TLZero) b)))
chkLam00 {{sig = sig}} {Γ = Γ} {x = x} {q = q} {a = a} {b = b} {u = u} hDom hCod hBody =
  let eq = renameTopType-id (singScope Γ) (El (STyp TLZero) b)
  in DC.abstraction (⟨ sing sig ⟩ (More {{None}} ⟨ cong Just (substTerm-id (singScope Γ) (TPi q x (El (STyp TLZero) a) (El (STyp TLZero) b))) ⟩))
       hDom
       (transport (λ t → DC.Forms (sing sig) (Γ , x ∶ El (STyp TLZero) a) t) (sym eq) hCod)
       (transport (λ t → DC.Checks (sing sig) (Γ , x ∶ El (STyp TLZero) a) u t) (sym eq) hBody)
       sp00

@0 chkLam10 : ∀ {{@0 g : Globals}} {{@0 sig : Signature}} {@0 α} {Γ : Context α}
  {x : Name} {q} {a : Term α} {b : Term (α ▸ x)} {u : Term (α ▸ x)} →
  DC.Forms (sing sig) Γ (El (STyp (TLSuc TLZero)) a) →
  DC.Forms (sing sig) (Γ , x ∶ El (STyp (TLSuc TLZero)) a) (El (STyp TLZero) b) →
  DC.Checks (sing sig) (Γ , x ∶ El (STyp (TLSuc TLZero)) a) u (El (STyp TLZero) b) →
  DC.Checks (sing sig) Γ (TLam x u) (El (STyp (TLSuc TLZero)) (TPi q x (El (STyp (TLSuc TLZero)) a) (El (STyp TLZero) b)))
chkLam10 {{sig = sig}} {Γ = Γ} {x = x} {q = q} {a = a} {b = b} {u = u} hDom hCod hBody =
  let eq = renameTopType-id (singScope Γ) (El (STyp TLZero) b)
  in DC.abstraction (⟨ sing sig ⟩ (More {{None}} ⟨ cong Just (substTerm-id (singScope Γ) (TPi q x (El (STyp (TLSuc TLZero)) a) (El (STyp TLZero) b))) ⟩))
       hDom
       (transport (λ t → DC.Forms (sing sig) (Γ , x ∶ El (STyp (TLSuc TLZero)) a) t) (sym eq) hCod)
       (transport (λ t → DC.Checks (sing sig) (Γ , x ∶ El (STyp (TLSuc TLZero)) a) u t) (sym eq) hBody)
       sp10

@0 chkLam11 : ∀ {{@0 g : Globals}} {{@0 sig : Signature}} {@0 α} {Γ : Context α}
  {x : Name} {q} {a : Term α} {b : Term (α ▸ x)} {u : Term (α ▸ x)} →
  DC.Forms (sing sig) Γ (El (STyp (TLSuc TLZero)) a) →
  DC.Forms (sing sig) (Γ , x ∶ El (STyp (TLSuc TLZero)) a) (El (STyp (TLSuc TLZero)) b) →
  DC.Checks (sing sig) (Γ , x ∶ El (STyp (TLSuc TLZero)) a) u (El (STyp (TLSuc TLZero)) b) →
  DC.Checks (sing sig) Γ (TLam x u) (El (STyp (TLSuc TLZero)) (TPi q x (El (STyp (TLSuc TLZero)) a) (El (STyp (TLSuc TLZero)) b)))
chkLam11 {{sig = sig}} {Γ = Γ} {x = x} {q = q} {a = a} {b = b} {u = u} hDom hCod hBody =
  let eq = renameTopType-id (singScope Γ) (El (STyp (TLSuc TLZero)) b)
  in DC.abstraction (⟨ sing sig ⟩ (More {{None}} ⟨ cong Just (substTerm-id (singScope Γ) (TPi q x (El (STyp (TLSuc TLZero)) a) (El (STyp (TLSuc TLZero)) b))) ⟩))
       hDom
       (transport (λ t → DC.Forms (sing sig) (Γ , x ∶ El (STyp (TLSuc TLZero)) a) t) (sym eq) hCod)
       (transport (λ t → DC.Checks (sing sig) (Γ , x ∶ El (STyp (TLSuc TLZero)) a) u t) (sym eq) hBody)
       sp11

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
