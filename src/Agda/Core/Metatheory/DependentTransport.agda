{-# OPTIONS --erasure #-}

-- Local evidence for changing the type of a branch body or record field.
-- Each argument comparison has typed endpoints, including proof arguments.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Checkers.Converter using (synEqType; synEqSort; reduceTo)
open import Agda.Core.Reduce using (ReducesTo)
open import Agda.Core.Metatheory.ReductionSubst using (IsStableWHNF; ReducesTo-subst-whnf)
open import Agda.Core.Checkers.TypeCheck using (checkType)
open import Agda.Core.TCM.Instances
open import Agda.Core.Metatheory.CoreSubjectReduction
open import Agda.Core.Metatheory.ConversionConfluence using (renameTopType-refl)
open import Agda.Core.Metatheory.StableConversion
import Agda.Core.Metatheory.PersistentTyping as P

module Agda.Core.Metatheory.DependentTransport
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 α β : Scope Name
  @0 r : RScope Name
  @0 Γ : Context α
  @0 a b : Type α
  @0 u v : Term α
  @0 s : Sort α

-- As in CSCons, later argument types are instantiated with the left
-- prefix. Both complete applications must also pass formation checking.
data Spine (Γ : Context α) : ∀ {@0 r} → TermS α r → TermS α r → Telescope α r → Set where
  end : Spine Γ TSNil TSNil EmptyTel
  next : ∀ {@0 x q} {us vs : TermS α r} {tel : Telescope (α ▸ x) r}
    → TermEq Γ a u v
    → Spine Γ us vs (substTelescope (idSubst (singScope Γ) ▹ x ↦ u) tel)
    → Spine Γ (TSCons u us) (TSCons v vs) (ExtendTel q x a tel)

@0 forget : ∀ {us vs : TermS α r} {tel} {Γ : Context α}
  → Spine Γ us vs tel → Γ ⊢ˢ us ⇔ vs ∶ tel
forget end = CSNil
forget (next p ps) = CSCons (as-term p) (forget ps)

@0 push : ∀ {σ : α ⇒ β} {Γ : Context α} {Δ : Context β} {us vs : TermS α r} {tel}
  → CtxSubst σ Γ Δ → Spine Γ us vs tel
  → Δ ⊢ˢ substTermS σ us ⇔ substTermS σ vs ∶ substTelescope σ tel
push cs end = CSNil
push {σ = σ} {Γ} {Δ} {us = TSCons u _} {tel = ExtendTel _ x _ tel} cs (next p ps) =
  CSCons (stable-term cs p)
    (transport (λ t → Δ ⊢ˢ _ ⇔ _ ∶ t)
      (substTel-substTop {x = x} σ (singScope Γ) (singScope Δ) u tel) (push cs ps))

opaque
  unfolding RScope
  @0 compare-spine : (ctx : Context α) (us vs : TermS α r) (tel : Telescope α r)
    → TCM (Spine ctx us vs tel)
  compare-spine ctx TSNil TSNil EmptyTel = return end
  compare-spine ctx (TSCons u us) (TSCons v vs) (ExtendTel _ x a tel) = do
    p ← compare-terms ctx a u v
    ps ← compare-spine ctx us vs (substTelescope (idSubst (singScope ctx) ▹ x ↦ u) tel)
    return (next p ps)

data Bridge (Γ : Context α) : Type α → Type α → Set where
  identical : Bridge Γ a a
  joined : TypeEq Γ a b → Bridge Γ a b
  function : ∀ {@0 x q} {c d : Type (_ ▸ x)}
    → Γ ⊢ TPi q x a c ∶ sortType s → Γ ⊢ TPi q x b d ∶ sortType s
    → Bridge Γ a b → Bridge (Γ , x ∶ a) c d
    → Bridge Γ (El s (TPi q x a c)) (El s (TPi q x b d))
  datatype : ∀ {d : NameData} {ps qs is ks}
    → Γ ⊢ TData d ps is ∶ sortType s → Γ ⊢ TData d qs ks ∶ sortType s
    → Spine Γ ps qs (instDataParTel (sigData sig d))
    → Spine Γ is ks (instDataIxTel (sigData sig d) ps)
    → Bridge Γ (El s (TData d ps is)) (El s (TData d qs ks))
  record-ty : ∀ {rn : NameRec} {ps qs}
    → Γ ⊢ TRec rn ps ∶ sortType s → Γ ⊢ TRec rn qs ∶ sortType s
    → Spine Γ ps qs (instRecParTel (sigRecs sig rn))
    → Bridge Γ (El s (TRec rn ps)) (El s (TRec rn qs))

  -- Preserve the two reductions separately. The resulting heads may
  -- have different syntax, including different dependent arguments.
  computed : ∀ {l r}
    → Γ ⊢ u ∶ sortType s → Γ ⊢ v ∶ sortType s
    → ReducesTo Γ u l → IsStableWHNF l
    → ReducesTo Γ v r → IsStableWHNF r
    → Bridge Γ (El s l) (El s r)
    → Bridge Γ (El s u) (El s v)

@0 expand : ∀ {l r} → ReducesTo Γ u l → ReducesTo Γ v r
  → Γ ⊢ El s l ≅ᵀ El s r → Γ ⊢ El s u ≅ᵀ El s v
expand p q CTypeRefl = CType CSortRefl (CTRedL p (CTRedR q CTRefl))
expand p q (CType k cv) = CType k (CTRedL p (CTRedR q cv))

-- CTPi compares codomains in the left extension and explicitly renames
-- the right binder. Matching names make that renaming the identity.
@0 pi-conversion : ∀ {@0 x q} {c d : Type (_ ▸ x)}
  → Γ ⊢ a ≅ᵀ b → Γ , x ∶ a ⊢ c ≅ᵀ d
  → Γ ⊢ El s (TPi q x a c) ≅ᵀ El s (TPi q x b d)
pi-conversion {Γ = Γ} {d = d} p h = CType CSortRefl
  (CTPi p (transport (λ ty → _ ⊢ _ ≅ᵀ ty) (sym (renameTopType-refl (singScope Γ) d)) h))

@0 conversion : Bridge Γ a b → Γ ⊢ a ≅ᵀ b
conversion (function _ _ p h) = pi-conversion (conversion p) (conversion h)
conversion (computed _ _ p _ q _ h) = expand p q (conversion h)
conversion identical = CTypeRefl
conversion (joined p) = cast p
conversion (datatype {d = d} _ _ p i) = CType CSortRefl (CTData d (forget p) (forget i))
conversion (record-ty {rn = rn} _ _ p) = CType CSortRefl (CTRec rn (forget p))

@0 after : Bridge Γ a b → CastStable Γ a b
after (function {x = x} _ _ p h) cs =
  pi-conversion (after p cs) (after h (ctxSubst-keep-extend {x = x} cs _))
after (computed _ _ p hp q hq h) cs =
  expand (ReducesTo-subst-whnf cs p hp) (ReducesTo-subst-whnf cs q hq) (after h cs)
after identical cs = CTypeRefl
after (joined p) cs = stable p cs
after (datatype {d = d} {ps = ps} _ _ p i) {σ = σ} {Δ} cs =
  CType CSortRefl (CTData d
    (transport (λ t → Δ ⊢ˢ _ ⇔ _ ∶ t) (subst-instDataParTel σ (sigData sig d)) (push cs p))
    (transport (λ t → Δ ⊢ˢ _ ⇔ _ ∶ t) (subst-instDataIxTel σ (sigData sig d) ps) (push cs i)))
after (record-ty {rn = rn} _ _ p) {σ = σ} {Δ} cs =
  CType CSortRefl (CTRec rn
    (transport (λ t → Δ ⊢ˢ _ ⇔ _ ∶ t) (subst-instRecParTel σ (sigRecs sig rn)) (push cs p)))

@0 retype : Bridge Γ a b → Γ ⊢ u ∶ a → Γ ⊢ u ∶ b
retype identical t = t
retype p t = TyConv t (conversion p)

@0 reusable : Bridge Γ a b → P.Valid Γ (P.has u a) → P.Valid Γ (P.has u b)
reusable p t = P.valid (retype p (P.now t)) (λ cs → TyConv (P.later t cs) (after p cs))

private
  @0 compare-args : (ctx : Context α) (s : Sort α) (u v : Term α)
    → TCM (Bridge ctx (El s u) (El s v))
  compare-args ctx s (TData d ps is) (TData e qs ks) with decNamesIn d e
  ... | False ⟨ _ ⟩ = tcError "Different datatypes"
  ... | True ⟨ refl ⟩ = do
    l ← checkType ctx (TData d ps is) (sortType s)
    r ← checkType ctx (TData d qs ks) (sortType s)
    p ← compare-spine ctx ps qs (instDataParTel (sigData sig d))
    i ← compare-spine ctx is ks (instDataIxTel (sigData sig d) ps)
    return (datatype l r p i)
  compare-args ctx s (TRec rn ps) (TRec rm qs) with decNamesIn rn rm
  ... | False ⟨ _ ⟩ = tcError "Different records"
  ... | True ⟨ refl ⟩ = do
    l ← checkType ctx (TRec rn ps) (sortType s)
    r ← checkType ctx (TRec rn qs) (sortType s)
    p ← compare-spine ctx ps qs (instRecParTel (sigRecs sig rn))
    return (record-ty l r p)
  compare-args _ _ _ _ = tcError "Expected datatype or record applications"

-- Run the production machine once per side. Compare the resulting
-- spines only after establishing formation of both original types.
@0 compute : (ctx : Context α) (s : Sort α) (u v : Term α)
  → TCM (Bridge ctx (El s u) (El s v))
compute ctx s u v = do
  tu ← checkType ctx u (sortType s)
  tv ← checkType ctx v (sortType s)
  case same-head u v of λ where
    (Just (Erased refl)) → return identical
    Nothing → do
      l ⟨ p ⟩ ← reduceTo ctx u
      r ⟨ q ⟩ ← reduceTo ctx v
      case canonical l of λ where
        Nothing → tcError "Unstable left result"
        (Just hp) → case same-head l r of λ where
          (Just (Erased refl)) → return (joined (typed tu tv (common p q hp)))
          Nothing → case canonical r of λ where
            Nothing → tcError "Unstable right result"
            (Just hq) → do
              h ← compare-args ctx s l r
              return (computed tu tv p hp q hq h)

-- synEqType skips Pi syntax. For replay, recognize identical function
-- types, including the binder name, quantity, sort and both components.
@0 same-type : (a b : Type α) → Maybe (Erase (a ≡ b))
same-type (El s (TPi q x a b)) (El t (TPi r y c d)) with decQty q r
... | False ⟨ _ ⟩ = Nothing
... | True ⟨ refl ⟩ =
  ifDec ((x == y) ⟨ isEquality x y ⟩)
    (λ where {{refl}} → do
      Erased refl ← synEqSort s t
      Erased refl ← same-type a c
      Erased refl ← same-type b d
      Just (Erased refl))
    Nothing
same-type a b = synEqType a b

@0 bridge : (ctx : Context α) (a b : Type α) → TCM (Bridge ctx a b)
@0 different : (ctx : Context α) (a b : Type α) → TCM (Bridge ctx a b)
bridge ctx a b with same-type a b
... | Just (Erased refl) = return identical
... | Nothing = different ctx a b

different ctx (El s (TPi q x a c)) (El t (TPi r y b d)) with synEqSort s t | decQty q r
... | Just (Erased refl) | True ⟨ refl ⟩ =
  ifDec ((x == y) ⟨ isEquality x y ⟩)
    (λ where {{refl}} → do
      l ← checkType ctx (TPi q x a c) (sortType s)
      h ← checkType ctx (TPi q x b d) (sortType s)
      dom ← bridge ctx a b
      cod ← bridge (ctx , x ∶ a) c d
      return (function l h dom cod))
    (tcError "Different function binders")
... | _ | _ = tcError "Different function sorts or quantities"
different ctx (El s u) (El t v) with synEqSort s t
... | Nothing = tcError "Transport requires matching sorts"
... | Just (Erased refl) = compute ctx s u v

-- Recover the field at the constructor's actual parameters, even under
-- casts. Compare the instantiated field type with the requested type
-- independently, without assuming record injectivity through raw casts.
@0 project : ∀ {rn : NameRec} {args : TermS α (recFieldScope rn)}
  {Γ : Context α} {a} (f : NameProj rn) (target : Type α)
  → Γ ⊢ TRecCon rn args ∶ a → TCM (Γ ⊢ lookupNameRinTermS args f ∶ target)
project f target (TyConv t _) = project f target t
project {Γ = Γ} f target (TyRecCon ts) = do
  p ← bridge Γ _ target
  return (retype p (TyTermS-lookup ts f))

-- Transport the typed endpoints together. For proof equality we also
-- need that the new type is still in a proposition sort.
@0 preserves-sort : Bridge Γ a b → typeSort a ≡ typeSort b
preserves-sort identical = refl
preserves-sort (joined (typed _ _ _)) = refl
preserves-sort (function _ _ _ _) = refl
preserves-sort (datatype _ _ _ _) = refl
preserves-sort (record-ty _ _ _) = refl
preserves-sort (computed _ _ _ _ _ _ _) = refl

@0 carry : Bridge Γ a b → Γ ⊢ unType b ∶ sortType (typeSort b)
  → TermEq Γ a u v → TermEq Γ b u v
carry cv tb (terms _ l r j) = terms tb (retype cv l) (retype cv r) j
carry cv tb (proofs _ l r h) = proofs tb (retype cv l) (retype cv r)
  (trans (cong isPropSort (sym (preserves-sort cv))) h)
