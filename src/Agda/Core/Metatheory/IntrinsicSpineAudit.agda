{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion using (CType; CTypeRefl)
open import Agda.Core.Metatheory.CoreSubjectReduction using (HKLevel; HKSort; ReducesToHead; ReducesToHead-unique; ReducesTo-refl-Level; ReducesTo-refl-Sort)
import Agda.Core.Metatheory.EquationConversion as C
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Checkers.TypeCheck using (checkType)
open import Agda.Core.TCM.TCM using (runTCM; MkTCEnv)
open import Agda.Core.Metatheory.IntrinsicInversion using (Spine; cons)
open import Agda.Core.Metatheory.CheckerCoverage using (attach)
open import Agda.Core.Metatheory.AuditSupport
open import Agda.Core.Metatheory.IntrinsicLets using (Stable; Env; empty; extend)
open import Agda.Core.Metatheory.IntrinsicUniverses using (level-kind; sort-formed)
open import Agda.Core.Metatheory.IntrinsicSpines
import Agda.Core.Metatheory.StructuralSubstitution as S
open import Agda.Core.Metatheory.IntrinsicConstructors
import Agda.Core.Metatheory.IntrinsicSubstitution as I

module Agda.Core.Metatheory.IntrinsicSpineAudit where

-- D (A : Set) : A → Set with k (x y : A) : D A x, and a record
-- with the same parameter and fields. Field order matters to the index.
private
  s0 = RSTyp RLZero
  par first : Qty × RawType
  par = QOmega , REl (RSTyp (RLSuc RLZero)) (RSort s0)
  first = QOmega , REl s0 (RVar 0)
  args : List (Qty × RawType)
  args = first ∷ (QOmega , REl s0 (RVar 1)) ∷ []
  rs = MkRawSignature []
    (MkRawDataEntry "D" s0 (par ∷ []) (first ∷ [])
      (MkRawConEntry "k" args (RVar 1 ∷ []) ∷ []) ∷ [])
    (MkRawRecEntry "Pair" s0 False False (par ∷ []) args ∷
     MkRawRecEntry "Phantom" s0 False False (par ∷ []) [] ∷ [])
  open SC.Scoped rs
  instance
    @0 ig : Globals
    ig = buildGlobals rs
  open module @0 G = Globals ig

opaque
  unfolding ScopeThings RScope ScopeCheckThings
  checked : ok (checkRawSignature (fuel 24))
  checked = tt

  instance
    @0 sig : Signature
    sig = extract scopeCheckSignature tt

opaque
  unfolding ScopeThings RScope ScopeCheckThings SC.listToRScope sig extScope subExtScope
  @0 D : NameData
  D = ⟨ "D" ⟩ (Zero ⟨ IsZero refl ⟩)
  @0 k : NameDataCon D
  k = ⟨ "k" ⟩ (Zero ⟨ IsZeroR refl ⟩)
  @0 R : NameRec
  R = ⟨ "Pair" ⟩ (Zero ⟨ IsZero refl ⟩)

opaque
  unfolding ScopeThings RScope ScopeCheckThings SC.listToRScope sig extScope subExtScope D k R
  @0 ix : Indices k
  ix = S.prepare 1 (TyCons TyTVar TyNil) (tt , tt)

  @0 ctx : Context (((mempty ▸ "A") ▸ "x") ▸ "y")
  ctx = CtxExtend (CtxExtend (CtxExtend CtxEmpty "A" (sortType levelSort))
    "x" (El levelSort (TVar (⟨ "A" ⟩ inHere))))
    "y" (El levelSort (TVar (⟨ "A" ⟩ (inThere inHere))))

  @0 ps : TermS (((mempty ▸ "A") ▸ "x") ▸ "y") (dataParScope D)
  ps = TSCons {x = "p"} (TVar (⟨ "A" ⟩ (inThere (inThere inHere)))) TSNil

  @0 us : TermS (((mempty ▸ "A") ▸ "x") ▸ "y") (dataFieldScope k)
  us = TSCons {x = "f"} (TVar (⟨ "x" ⟩ (inThere inHere)))
    (TSCons {x = "f"} (TVar (⟨ "y" ⟩ inHere)) TSNil)

  @0 raw : ctx ⊢ TDataCon k us ∶ dataConstructorType (sigData sig D) (sigCons sig D k) ps us
  raw = TyDataCon {d = D} {c = k} {pars = ps} (TyCons TyTVar (TyCons TyTVar TyNil))

  @0 support : S.Supports 2 raw
  support = (λ _ → level-kind) , ix , (TyCons TyTVar TyNil , tt , tt) , tt , tt , tt

  @0 family : Stable ctx (TDataCon k us) (dataConstructorType (sigData sig D) (sigCons sig D k) ps us)
  family = S.derive 2 raw support

  @0 too-shallow : S.Supports 1 raw → ⊥
  too-shallow (_ , _ , _ , () , _)

  @0 rps : TermS (((mempty ▸ "A") ▸ "x") ▸ "y") (recParScope R)
  rps = ps
  @0 rus : TermS (((mempty ▸ "A") ▸ "x") ▸ "y") (recFieldScope R)
  rus = us

  @0 pair : Stable ctx (TRecCon R rus) (recordConstructorType (sigRecs sig R) rps)
  pair = S.derive {Γ = ctx} {u = TRecCon R rus} {a = recordConstructorType (sigRecs sig R) rps}
    2 (TyRecCon {rn = R} {pars = rps} (TyCons TyTVar (TyCons TyTVar TyNil)))
    ((λ _ → level-kind) , (TyCons TyTVar TyNil , tt , tt) , tt , tt , tt)

  @0 tel : Telescope mempty ("A" ◂ "x" ◂ "y" ◂ mempty)
  tel = ExtendTel QOmega "A" (sortType levelSort)
    (ExtendTel QOmega "x" (El levelSort (TVar (⟨ "A" ⟩ inHere)))
      (ExtendTel QOmega "y" (El levelSort (TVar (⟨ "A" ⟩ (inThere inHere)))) EmptyTel))

  @0 actual : ∀ {@0 α} → Term α → Term α → TermS α ("A" ◂ "x" ◂ "y" ◂ mempty)
  actual x y = TSCons TLevel (TSCons x (TSCons y TSNil))

  @0 inputs : ∀ {@0 α} {Δ : Context α} {x y} → Δ ⊢ⁱ x ∶ levelType → Δ ⊢ⁱ y ∶ levelType →
    Spine Δ (actual x y) (substTelescope SNil tel)
  inputs {Δ = Δ} {x} {y} a b = cons {x = "A"} {Γ = Δ} {QOmega} {TLevel} {sortType levelSort}
    (TyLevel , attach TyLevel (sort-formed {s = levelSort} level-kind) 0 tt)
    (cons {x = "x"} {Γ = Δ} {QOmega} {x} {levelType} a
      (cons {x = "y"} {Γ = Δ} {QOmega} {y} {levelType} b (TyNil , 0 , tt)))

  @0 target : ∀ {@0 α} → Term α → Type α
  target i = El levelSort (TData D (TSCons TLevel TSNil) (TSCons i TSNil))

  @0 make : ∀ {@0 α} → Term α → Term α → Term α
  make x y = TDataCon {d = D} k (TSCons {x = "f"} x (TSCons {x = "f"} y TSNil))

  @0 specialize : ∀ {@0 α} {Δ : Context α} {x y} → Δ ⊢ⁱ x ∶ levelType → Δ ⊢ⁱ y ∶ levelType →
    Δ ⊢ⁱ make x y ∶ target x
  specialize {Δ = Δ} {x} {y} a b =
    specialize-body {Γ = CtxEmpty} {Δ} {SNil} {actual x y} {tel} {TDataCon k us}
      {dataConstructorType (sigData sig D) (sigCons sig D k) ps us} empty (inputs a b) family

  @0 concrete : CtxEmpty ⊢ⁱ make TLZero (TLSuc TLZero) ∶ target TLZero
  concrete = specialize I.zero-level (I.successor I.zero-level)

  @0 checks : (x y i : Term mempty) → Set
  checks x y i = ok (runTCM (checkType CtxEmpty (make x y) (target i)) (MkTCEnv (sing sig) (fuel 24)))

  @0 right-index : checks TLZero (TLSuc TLZero) TLZero
  right-index = tt

  @0 wrong-index : checks TLZero (TLSuc TLZero) (TLSuc TLZero) → ⊥
  wrong-index ()

  @0 swapped : checks (TLSuc TLZero) TLZero (TLSuc TLZero)
  swapped = tt

  -- The raw record rule sees no fields. An ill-typed parameter cannot
  -- be hidden from the structural rule, even at unbounded proof depth.
  @0 phantom : NameRec
  phantom = ⟨ "Phantom" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)
  @0 bad-param : TermS mempty (recParScope phantom)
  bad-param = TSCons {x = "p"} TLZero TSNil
  @0 no-fields : TermS mempty (recFieldScope phantom)
  no-fields = TSNil

  @0 unchecked : CtxEmpty ⊢ TRecCon phantom no-fields ∶ recordConstructorType (sigRecs sig phantom) bad-param
  unchecked = TyRecCon {rn = phantom} {pars = bad-param} TyNil

  @0 zero-head : ∀ {a} n (d : CtxEmpty ⊢ TLZero ∶ a) → S.Supports n d →
    ReducesToHead CtxEmpty (unType a) HKLevel
  zero-head zero _ ()
  zero-head (suc n) TyLZero _ = ReducesTo-refl-Level
  zero-head (suc n) (TyConv d CTypeRefl) h = zero-head n d h
  zero-head (suc n) (TyConv d (CType _ ct)) (h , (_ , k) , _) =
    C.head-safe ct k HKLevel (zero-head n d h)

  @0 no-sort : ∀ n (d : CtxEmpty ⊢ TLZero ∶ sortType levelSort) → S.Supports n d → ⊥
  no-sort n d h with ReducesToHead-unique {H₁ = HKLevel} {H₂ = HKSort}
    (zero-head n d h) (levelSort , ReducesTo-refl-Sort)
  ... | ()

  @0 hidden-rejected : ∀ n → S.Supports n unchecked → ⊥
  hidden-rejected zero ()
  hidden-rejected (suc n) (_ , (TyCons d TyNil , p , _) , _) = no-sort n d p
