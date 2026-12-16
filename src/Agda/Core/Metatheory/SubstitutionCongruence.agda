{-# OPTIONS --erasure #-}

-- Congruence of type instantiation for computationally equal arguments.
-- A comparison by proof irrelevance alone does not give a common reduct.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce hiding (step)
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Typing
open import Agda.Core.TCM.Instances
open import Agda.Core.Metatheory.Assumptions using (ConvTelEq; CTENil; CTECons; castTyTermS)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra
open import Agda.Core.Metatheory.CoreSubjectReduction
open import Agda.Core.Metatheory.StableConversion
open import Agda.Core.Metatheory.ErasureCorrectness using (EvalC; EvCProjRec; EvCAppBeta; EvCCaseBranch)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (ReducesTo-det; ctxWk-extend; ReducesTo-wk; lookupNameRinTermS-there; lookupNameRinTel-there)
open import Agda.Core.Metatheory.ReductionSubst using (ReducesTo-subst-whnf; isStableWHNF-stuck; IsStableWHNF; isStableWHNF-subst)
open import Agda.Core.Metatheory.ConversionConfluence using (renameTopType-refl)
open import Agda.Core.Metatheory.ConversionSubst using (evalC-reduces)
import Agda.Core.Metatheory.DependentTransport as DT

module Agda.Core.Metatheory.SubstitutionCongruence
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 α β γ : Scope Name
  @0 r : RScope Name
  @0 Γ : Context β
  @0 Δ : Context γ
  @0 u : Term α
  @0 a : Type α

record Related (Γ : Context β) (σ τ : α ⇒ β) : Set where
  constructor related
  field
    @0 at : ∀ (@0 w : Name) (k : w ∈ _) → Join Γ (lookupSubst σ w k) (lookupSubst τ w k)
open Related public

opaque
  unfolding ScopeThings
  @0 empty : Related Γ SNil SNil
  at empty _ (_ ⟨ () ⟩)

  @0 extend : ∀ {@0 x} {u v : Term β} {Γ : Context β} {σ τ : α ⇒ β}
    → Related Γ σ τ → Join Γ u v → Related Γ (σ ▹ x ↦ u) (τ ▹ x ↦ v)
  at (extend h j) _ (Zero ⟨ IsZero refl ⟩) = j
  at (extend {x = x} {u} {v} {Γ} {σ} {τ} h j) w (Suc n ⟨ IsSuc k ⟩) =
    transport (λ l → Join Γ l (lookupSubst (τ ▹ x ↦ v) w (Suc n ⟨ IsSuc k ⟩)))
      (sym (lookupSubst-cons-there-c {y = x} σ u w (n ⟨ k ⟩)))
      (transport (Join Γ (lookupSubst σ w (n ⟨ k ⟩)))
        (sym (lookupSubst-cons-there-c {y = x} τ v w (n ⟨ k ⟩))) (at h w (n ⟨ k ⟩)))

@0 post : ∀ {σ τ : α ⇒ β} {ρ : β ⇒ γ} {Γ : Context β} {Δ : Context γ}
  → Related Γ σ τ → CtxSubst ρ Γ Δ → Related Δ (composeSubst σ ρ) (composeSubst τ ρ)
at (post {σ = σ} {τ} {ρ} h cs) w k rewrite lookup-composeSubst σ ρ w k | lookup-composeSubst τ ρ w k =
  substitute cs (at h w k)

data Joins (Γ : Context β) : ∀ {@0 r} → TermS β r → TermS β r → Set where
  done : Joins Γ TSNil TSNil
  more : ∀ {@0 x} {u v} {us vs : TermS β r} → Join Γ u v → Joins Γ us vs
    → Joins Γ (TSCons {x = x} u us) (TSCons v vs)

@0 computational : ∀ {Γ : Context β} {us vs : TermS β r} {tel}
  → DT.Spine Γ us vs tel → Maybe (Joins Γ us vs)
computational DT.end = Just done
computational (DT.next (terms _ _ _ j) p) = more j <$> computational p
computational (DT.next (proofs _ _ _ _) _) = Nothing

opaque
  unfolding ScopeThings RScope
  @0 append : ∀ {Γ : Context β} {σ τ : α ⇒ β} {us vs : TermS β r}
    → Related Γ σ τ → Joins Γ us vs → Related Γ (extSubst σ us) (extSubst τ vs)
  append h done = h
  append h (more j js) = append (extend h j) js

  -- Reduction and reflexivity suffice here. No sort test or neutral
  -- comparison is used to establish argument equality.
  @0 arguments : ∀ {Γ : Context β} {us vs : TermS β r} {tel : Telescope β r}
    → Joins Γ us vs → Γ ⊢ˢ us ⇔ vs ∶ tel
  arguments {tel = EmptyTel} done = CSNil
  arguments {tel = ExtendTel _ _ _ _} (more same js) = CSCons CRefl (arguments js)
  arguments {tel = ExtendTel _ _ _ _} (more (common p q _) js) =
    CSCons (CRedL p (CRedR q CRefl)) (arguments js)

-- A property of the type expression alone, independent of any use site.
@0 Respects : Type α → Set
Respects {α = α} a = ∀ {@0 β} {Γ : Context β} {σ τ : α ⇒ β}
  → Related Γ σ τ → Γ ⊢ substType σ a ≅ᵀ substType τ a

@0 preserves : ∀ {σ τ : α ⇒ β} {Γ : Context β} {a : Type α}
  → Respects a → Related Γ σ τ → CastStable Γ (substType σ a) (substType τ a)
preserves {σ = σ} {τ} {a = a} f h {σ = ρ} cs
  rewrite substType-comp σ ρ a | substType-comp τ ρ a = f (post h cs)

-- Synthesize proofs by inspecting the declaration once. None of these
-- procedures takes actual parameters or compares instantiated field types.
record Atom (u : Term α) : Set where
  constructor atom
  field
    @0 image : ∀ {@0 β} {Γ : Context β} {σ τ : _ ⇒ β}
      → Related Γ σ τ → Join Γ (substTerm σ u) (substTerm τ u)
open Atom public

private
  @0 constant : (us : TermS α r) → Maybe (∀ {@0 β} (σ τ : _ ⇒ β) → substTermS σ us ≡ substTermS τ us)
  constant TSNil = Just (λ _ _ → refl)
  constant (TSCons _ _) = Nothing

  @0 equal-join : ∀ {Γ : Context β} {u v} → u ≡ v → Join Γ u v
  equal-join refl = same

@0 inspect-atom : (u : Term α) → Maybe (Atom u)
inspect-atom (TVar (⟨ x ⟩ k)) = Just (atom (λ h → at h x k))
inspect-atom (TDef _) = Just (atom (λ _ → same))
inspect-atom TLevel = Just (atom (λ _ → same))
inspect-atom TLZero = Just (atom (λ _ → same))
inspect-atom (TPrimTy _) = Just (atom (λ _ → same))
inspect-atom (TLit _) = Just (atom (λ _ → same))
inspect-atom (TDataCon {d = d} c us) = do
  eq ← constant us
  Just (atom (λ { {σ = σ} {τ} _ → equal-join (cong (TDataCon {d = d} c) (eq σ τ)) }))
inspect-atom (TRecCon rn us) = do
  eq ← constant us
  Just (atom (λ { {σ = σ} {τ} _ → equal-join (cong (TRecCon rn) (eq σ τ)) }))
inspect-atom _ = Nothing

record Args (us : TermS α r) : Set where
  constructor args
  field
    @0 images : ∀ {@0 β} {Γ : Context β} {σ τ : _ ⇒ β}
      → Related Γ σ τ → Joins Γ (substTermS σ us) (substTermS τ us)
open Args public

@0 inspect-args : (us : TermS α r) → Maybe (Args us)
inspect-args TSNil = Just (args (λ _ → done))
inspect-args (TSCons u us) = do
  p ← inspect-atom u
  ps ← inspect-args us
  Just (args (λ h → more (image p h) (images ps h)))

record Head (u : Term α) : Set where
  constructor head-proof
  field
    @0 congruent : ∀ {@0 β} {Γ : Context β} {σ τ : _ ⇒ β}
      → Related Γ σ τ → Γ ⊢ substTerm σ u ≅ᵀᵐ substTerm τ u
open Head public

private
  @0 from-join : ∀ {Γ : Context β} {u v} → Join Γ u v → Γ ⊢ u ≅ᵀᵐ v
  from-join same = CTRefl
  from-join (common p q _) = CTRedL p (CTRedR q CTRefl)

-- An opaque definition needs no extra premise. A variable may be
-- replayed only if its images are neutral at the substituted head type.
data Root (α : Scope Name) : Set where
  global : Root α
  local : NameIn α → Type α → Root α

@0 Rigid : Root α → Context β → α ⇒ β → α ⇒ β → Set
Rigid global Γ σ τ = ⊤
Rigid (local x a) Γ σ τ = Γ ⊢ substTerm σ (TVar x) ~ substTerm τ (TVar x) ∶ substType σ a

record Spine (root : Root α) (u : Term α) (a : Type α) : Set where
  constructor spine
  field
    @0 follow : ∀ {@0 β} {Γ : Context β} {σ τ : _ ⇒ β}
      → Related Γ σ τ → Rigid root Γ σ τ
      → Γ ⊢ substTerm σ u ~ substTerm τ u ∶ substType σ a
open Spine public

private
  @0 as-argument : ∀ {Γ : Context β} {u v a} → Join Γ u v → Γ ⊢ u ≅ v ∶ a
  as-argument same = CRefl
  as-argument (common p q _) = CRedL p (CRedR q CRefl)

  @0 stuck : ∀ {root : Root α} (f : NameIn defScope) → getBody sig f ≡ Nothing
    → Spine root (TDef f) (getType sig f)
  stuck f eq = spine (λ {Γ = Γ} {σ} h _ →
    transport (λ t → Γ ⊢ TDef f ~ TDef f ∶ t) (sym (subst-getType σ f)) (CNDef eq))

  @0 apply-neutral : ∀ {@0 x} {q s a} {b : Type (α ▸ x)} {u v : Term α} {root}
    → Spine root u (El s (TPi q x a b)) → Atom v
    → Spine root (TApp u v) (substTop (sing α) v b)
  apply-neutral {α = α} {b = b} {u} {v} p arg = spine (λ {Γ = Γ} {σ} {τ} h rigid →
    transport (λ t → Γ ⊢ substTerm σ (TApp u v) ~ substTerm τ (TApp u v) ∶ t)
      (sym (substType-substTop σ (sing α) (singScope Γ) v b))
      (CNApp (follow p h rigid) ReducesTo-refl-Pi (as-argument (image arg h))))

@0 infer-spine : (root : Root α) (u : Term α) → Maybe (Σ[ a ∈ Type α ] Spine root u a)
infer-spine (local x a) (TVar y) with decNamesIn x y
... | True ⟨ refl ⟩ = Just (a , spine (λ _ n → n))
... | False ⟨ _ ⟩ = Nothing
infer-spine root (TDef f) with getBody sig f in eq
... | Nothing = Just (getType sig f , stuck f eq)
... | Just _ = Nothing
infer-spine root (TApp u v) with infer-spine root u
... | Just (El _ (TPi _ _ _ b) , p) = do
  arg ← inspect-atom v
  Just (_ , apply-neutral p arg)
... | _ = Nothing
infer-spine _ _ = Nothing

@0 inspect-head : (u : Term α) → Maybe (Head u)
inspect-head (TData d ps is) = do
  p ← inspect-args ps
  i ← inspect-args is
  Just (head-proof (λ h → CTData d (arguments (images p h)) (arguments (images i h))))
inspect-head (TRec rn ps) = do
  p ← inspect-args ps
  Just (head-proof (λ h → CTRec rn (arguments (images p h))))
inspect-head (TApp u v) = do
  _ , p ← infer-spine global (TApp u v)
  Just (head-proof (λ h → CTNeu (follow p h tt)))
inspect-head u = do
  p ← inspect-atom u
  Just (head-proof (λ h → from-join (image p h)))

record FixedSort (s : Sort α) : Set where
  constructor fixed
  field
    @0 unchanged : ∀ {@0 β} (σ τ : _ ⇒ β) → substSort σ s ≡ substSort τ s
open FixedSort public

-- Function formation introduces maxima even when both levels are zero.
record FixedLevel (l : Term α) : Set where
  constructor level
  field
    @0 invariant : ∀ {@0 β} (σ τ : _ ⇒ β) → substTerm σ l ≡ substTerm τ l
open FixedLevel public

@0 inspect-level : (l : Term α) → Maybe (FixedLevel l)
inspect-level TLZero = Just (level (λ _ _ → refl))
inspect-level (TLSuc l) = do
  p ← inspect-level l
  Just (level (λ σ τ → cong TLSuc (invariant p σ τ)))
inspect-level (TLMax l k) = do
  p ← inspect-level l
  r ← inspect-level k
  Just (level (λ σ τ → cong₂ TLMax (invariant p σ τ) (invariant r σ τ)))
inspect-level _ = Nothing

@0 inspect-sort : (s : Sort α) → Maybe (FixedSort s)
inspect-sort (STyp l) = do
  p ← inspect-level l
  Just (fixed (λ σ τ → cong STyp (invariant p σ τ)))
inspect-sort (SProp l) = do
  p ← inspect-level l
  Just (fixed (λ σ τ → cong SProp (invariant p σ τ)))
inspect-sort (SSSet l) = do
  p ← inspect-level l
  Just (fixed (λ σ τ → cong SSSet (invariant p σ τ)))
inspect-sort (SInf _) = Just (fixed (λ _ _ → refl))
inspect-sort (SPropInf _) = Just (fixed (λ _ _ → refl))
inspect-sort (SSSetInf _) = Just (fixed (λ _ _ → refl))

record Family (a : Type α) : Set where
  constructor family
  field
    @0 change : Respects a
open Family public

-- Enter both codomains with the same fresh variable. Older images
-- weaken into the context extended by the left domain.
private
  @0 under-binder : ∀ {@0 x} {Γ : Context β} {u v} (a : Type β)
    → Join Γ u v → Join (Γ , x ∶ a) (weakenTerm (subBindDrop subRefl) u)
                                     (weakenTerm (subBindDrop subRefl) v)
  under-binder a same = same
  under-binder {x = x} {Γ} a (common {w = w} p q h) =
    let cw = ctxWk-extend {x = x} Γ a
        wk = subBindDrop {y = x} subRefl
    in common (ReducesTo-wk cw p) (ReducesTo-wk cw q)
      (transport IsStableWHNF (substTerm-subToSubst (singScope Γ) wk w)
        (isStableWHNF-subst (subToSubst (singScope Γ) wk) w h))

opaque
  unfolding ScopeThings
  @0 lift-related : ∀ {@0 x} {Γ : Context β} {σ τ : α ⇒ β} (a : Type β)
    → Related Γ σ τ → Related (Γ , x ∶ a)
      (liftBindSubst {x = x} σ) (liftBindSubst τ)
  lift-related {x = x} {σ = σ} {τ} a h =
    extend (related (λ w k →
      transport (λ t → Join _ t _) (sym (lookupSubst-weaken-c (subBindDrop subRefl) σ w k))
        (transport (Join _ _) (sym (lookupSubst-weaken-c (subBindDrop subRefl) τ w k))
          (under-binder a (at h w k))))) same

-- The newest variable is rigid only while it stays bound. In
-- particular this property does not imply Family b for the open body.
record Bound {@0 x : Name} (a : Type α) (b : Type (α ▸ x)) : Set where
  constructor bound
  field
    @0 under : ∀ {@0 β} {Γ : Context β} {σ τ : _ ⇒ β}
      → Related Γ σ τ → Γ , x ∶ substType σ a ⊢
        substType (liftBindSubst σ) b ≅ᵀ substType (liftBindSubst τ) b
open Bound public

opaque
  unfolding ScopeThings
  @0 fresh-spine : ∀ {@0 x} {a : Type α} {t b} {u : Term (α ▸ x)}
    → FixedSort t
    → Spine (local (⟨ x ⟩ inHere) (weakenType (subBindDrop subRefl) a)) u b
    → Bound a (El t u)
  fresh-spine {x = x} {a} {t} {u = u} k p = bound (λ {Γ = Γ} {σ} {τ} h →
    let dom = substType σ a
        l = liftBindSubst {x = x} {y = x} σ
        r = liftBindSubst {x = x} {y = x} τ
        v = TVar (⟨ x ⟩ inHere)
        fresh = transport (λ z → Γ , x ∶ dom ⊢ v ~ v ∶ z)
          (sym (substType-weaken-lift {x = x} σ a)) (CNVar refl)
    in transport (λ z → Γ , x ∶ dom ⊢ El (substSort l t) (substTerm l u) ≅ᵀ El z (substTerm r u))
      (unchanged k l r) (CType CSortRefl (CTNeu (follow p (lift-related dom h) fresh))))

  @0 derive-bound : ∀ {@0 x} (a : Type α) (b : Type (α ▸ x))
    → Maybe (Family b) → Maybe (Bound a b)
  derive-bound a b (Just p) = Just (bound (λ {σ = σ} h → change p (lift-related (substType σ a) h)))
  derive-bound {x = x} a (El t u) Nothing = do
    k ← inspect-sort t
    _ , p ← infer-spine (local (⟨ x ⟩ inHere) (weakenType (subBindDrop subRefl) a)) u
    Just (fresh-spine k p)

@0 pi-head : ∀ {@0 x} {q} {a : Type α} {b : Type (α ▸ x)}
  → Family a → Bound a b → Head (TPi q x a b)
pi-head {x = x} {a = a} {b} p r = head-proof (λ {Γ = Γ} {σ} {τ} h →
  CTPi (change p h)
    (transport (λ t → Γ , x ∶ substType σ a ⊢ substType (liftBindSubst σ) b ≅ᵀ t)
      (sym (renameTopType-refl (singScope Γ) (substType (liftBindSubst τ) b)))
      (under r h)))

@0 assemble : ∀ {s} {u : Term α} → FixedSort s → Head u → Family (El s u)
assemble {s = s} {u} k p = family (λ {Γ = Γ} {σ} {τ} h →
  transport (λ t → Γ ⊢ El (substSort σ s) (substTerm σ u) ≅ᵀ El t (substTerm τ u))
    (unchanged k σ τ) (CType CSortRefl (Head.congruent p h)))

opaque
  unfolding ScopeThings RScope subToSubst _≈S_
  @0 consume-agree : ∀ {@0 z} (σ : α ⇒ β) (Δ : Context β) (arg : Term β)
    → composeSubst (liftBindSubst {x = z} {y = z} σ) (idSubst (singScope Δ) ▹ z ↦ arg)
      ≈S (σ ▹ z ↦ arg)
  consume-agree {z = z} σ Δ arg _ (Zero ⟨ IsZero refl ⟩) = refl
  consume-agree {z = z} σ Δ arg w (Suc n ⟨ IsSuc k ⟩) =
    trans (composeSubst-liftBind-cons {y = z} σ (idSubst (singScope Δ)) arg w (inThere (n ⟨ k ⟩)))
          (trans (lookupSubst-cons-there-c {y = z} (composeSubst σ (idSubst (singScope Δ))) arg w (n ⟨ k ⟩))
                 (trans (lookup-composeSubst σ (idSubst (singScope Δ)) w (n ⟨ k ⟩))
                        (trans (substTerm-id (singScope Δ) (lookupSubst σ w (n ⟨ k ⟩)))
                               (sym (lookupSubst-cons-there-c {y = z} σ arg w (n ⟨ k ⟩))))))

-- A lambda with a stable body takes exactly two machine transitions.
-- Its argument stays suspended in the environment.
@0 beta-reduce : ∀ {@0 x} {Γ : Context β} {b : Term (β ▸ x)}
  → IsStableWHNF b → (v : Term β)
  → ReducesTo Γ (TApp (TLam x b) v) (substTerm (idSubst (singScope Γ) ▹ x ↦ v) b)
beta-reduce {x = x} {Γ} {b} ready v =
  ⟨ sing sig ⟩ (More {{More {{More {{None}}}}}} ⟨ go ⟩)
  where
    st = MkState (EnvNil , x ↦ v) b []
    @0 go : reduceState Γ (sing sig) st {{More {{None}}}} ≡ Just (substTerm (idSubst (singScope Γ) ▹ x ↦ v) b)
    go rewrite isStableWHNF-stuck Γ (sing sig) {e = EnvNil , x ↦ v} {v = b} ready =
      cong (λ t → Just (substTerm (idSubst (singScope Γ) ▹ x ↦ t) b)) (substTerm-id (singScope Γ) v)

@0 beta-image : ∀ {@0 x} {Γ : Context β} (σ : α ⇒ β) {b : Term (α ▸ x)}
  → IsStableWHNF b → (v : Term β)
  → ReducesTo Γ (TApp (substTerm σ (TLam x b)) v) (substTerm (σ ▹ x ↦ v) b)
beta-image {x = x} {Γ} σ {b} ready v =
  transport (ReducesTo Γ (TApp (substTerm σ (TLam x b)) v))
    (trans (substTerm-comp (liftBindSubst σ) (idSubst (singScope Γ) ▹ x ↦ v) b)
           (substTerm-ext (consume-agree σ Γ v) b))
    (beta-reduce (isStableWHNF-subst (liftBindSubst σ) b ready) v)

-- This also covers a free function variable instantiated by a lambda:
-- the two closures may capture different, related substitutions.
@0 beta-congruent : ∀ {@0 x} {Γ : Context β} {σ τ : α ⇒ β} {b : Term (α ▸ x)} {u v}
  → IsStableWHNF b → Head b → Related Γ σ τ → Join Γ u v
  → Γ ⊢ TApp (substTerm σ (TLam x b)) u ≅ᵀᵐ TApp (substTerm τ (TLam x b)) v
beta-congruent {σ = σ} {τ} {b} {u} {v} ready p h j =
  CTRedL (beta-image σ {b} ready u)
    (CTRedR (beta-image τ {b} ready v) (congruent p (extend h j)))

@0 beta-head : ∀ {@0 x} {b : Term (α ▸ x)} {u : Term α}
  → IsStableWHNF b → Head b → Atom u → Head (TApp (TLam x b) u)
beta-head ready p arg = head-proof (λ h → beta-congruent ready p h (image arg h))

mutual
  @0 derive : (a : Type α) → Maybe (Family a)
  derive (El s u) = assemble <$> inspect-sort s <*> derive-head u

  @0 derive-head : (u : Term α) → Maybe (Head u)
  derive-head (TPi q x a b) = do
    p ← derive a
    r ← derive-bound a b (derive b)
    Just (pi-head p r)
  derive-head (TSort t) = do
    p ← inspect-sort t
    Just (head-proof (λ {σ = σ} {τ} _ →
      from-join (equal-join (cong TSort (unchanged p σ τ)))))
  derive-head (TApp (TLam x b) u) = do
    ready ← canonical b
    p ← derive-head b
    arg ← inspect-atom u
    Just (beta-head ready p arg)
  derive-head u = inspect-head u

-- The case scrutinee is joined to its constructor by evaluation.
-- Indices may differ, provided the two lists have common stable reducts.
@0 reflexive : ∀ {σ : α ⇒ β} {Γ : Context β} → Related Γ σ σ
at reflexive _ _ = same

-- The identity body is a variable, so the machine must also evaluate
-- its argument. Both functions may themselves need evaluation.
opaque
  unfolding ScopeThings
  @0 identity-join : ∀ {@0 x y} {f g u v w : Term mempty}
    → EvalC f (TLam x (TVar (⟨ x ⟩ inHere)))
    → EvalC g (TLam y (TVar (⟨ y ⟩ inHere)))
    → EvalC u w → EvalC v w → IsStableWHNF w
    → Join CtxEmpty (TApp f u) (TApp g v)
  identity-join ef eg eu ev hw =
    common (evalC-reduces (EvCAppBeta ef eu)) (evalC-reduces (EvCAppBeta eg ev)) hw

-- A variable-headed application has no uniform Family certificate.
-- Once the images are known, the same lambda on both sides suffices.
private
  @0 lambda-eq : ∀ {@0 x y} {Γ : Context β} {b : Term (β ▸ x)} {c : Term (β ▸ y)}
    → Join Γ (TLam x b) (TLam y c) → TLam x b ≡ TLam y c
  lambda-eq same = refl
  lambda-eq (common p q _) =
    trans (ReducesTo-det ReducesTo-refl-Lam p) (ReducesTo-det q ReducesTo-refl-Lam)

@0 apply-same : ∀ {Γ : Context β} {f g u v : Term β}
  → Join Γ f g → Join Γ u v → Maybe (Γ ⊢ TApp f u ≅ᵀᵐ TApp g v)
apply-same {Γ = Γ} {TLam x b} {TLam y c} {u} {v} heads j = do
  ready ← canonical b
  p ← derive-head b
  Just (transport (λ g → Γ ⊢ TApp (TLam x b) u ≅ᵀᵐ TApp g v) (lambda-eq heads)
    (CTRedL (beta-reduce ready u)
      (CTRedR (beta-reduce ready v) (congruent p (extend reflexive j)))))
apply-same _ _ = Nothing

@0 at-images : ∀ {Γ : Context β} {σ τ : α ⇒ β} (a : Type α)
  → Related Γ σ τ → Maybe (Γ ⊢ substType σ a ≅ᵀ substType τ a)
at-images a h with derive a
... | Just p = Just (change p h)
at-images {Γ = Γ} {σ} {τ} (El s (TApp f u)) h | Nothing = do
  k ← inspect-sort s
  p ← inspect-atom u
  fn ← inspect-atom f
  cv ← apply-same (image fn h) (image p h)
  Just (transport (λ t → Γ ⊢ substType σ (El s (TApp f u)) ≅ᵀ El t (substTerm τ (TApp f u)))
    (unchanged k σ τ) (CType CSortRefl cv))
at-images _ _ | Nothing = Nothing

@0 motive-inputs : ∀ {@0 x} {d : NameData} {c : NameDataCon d}
  {us : TermS mempty (dataFieldScope c)} {u : Term mempty}
  {is ks : TermS mempty (dataIxScope d)}
  → Joins CtxEmpty is ks → EvalC u (TDataCon {d = d} c us)
  → Related CtxEmpty
      (extSubst (idSubst (singScope CtxEmpty)) is ▹ x ↦ TDataCon {d = d} c us)
      (extSubst (idSubst (singScope CtxEmpty)) ks ▹ x ↦ u)
motive-inputs js ev = extend (append reflexive js)
  (common ReducesTo-refl-DataCon (evalC-reduces ev) tt)

@0 motive : ∀ {@0 x} {d : NameData} {c : NameDataCon d}
  {us : TermS mempty (dataFieldScope c)} {u : Term mempty}
  {is ks : TermS mempty (dataIxScope d)}
  {ret : Type (mempty ◂▸ dataIxScope d ▸ x)}
  → Family ret → Joins CtxEmpty is ks → EvalC u (TDataCon {d = d} c us)
  → CtxEmpty ⊢ caseReturnType {d = d} CtxEmpty (TDataCon {d = d} c us) is ret
    ≅ᵀ caseReturnType {d = d} CtxEmpty u ks ret
motive p js ev = change p (motive-inputs js ev)

@0 motive-at : ∀ {@0 x} {d : NameData} {c : NameDataCon d}
  {us : TermS mempty (dataFieldScope c)} {u : Term mempty}
  {is ks : TermS mempty (dataIxScope d)}
  {ret : Type (mempty ◂▸ dataIxScope d ▸ x)}
  → Joins CtxEmpty is ks → EvalC u (TDataCon {d = d} c us)
  → Maybe (CtxEmpty ⊢ caseReturnType {d = d} CtxEmpty (TDataCon {d = d} c us) is ret
    ≅ᵀ caseReturnType {d = d} CtxEmpty u ks ret)
motive-at {ret = ret} js ev = at-images ret (motive-inputs js ev)

data Families : ∀ {@0 α r} → Telescope α r → Set where
  nil : Families {α = α} EmptyTel
  cons : ∀ {@0 x q} {a : Type α} {tel : Telescope (α ▸ x) r}
    → Family a → Families tel → Families (ExtendTel q x a tel)

@0 derive-fields : (tel : Telescope α r) → Maybe (Families tel)
derive-fields EmptyTel = Just nil
derive-fields (ExtendTel _ _ a tel) = do
  p ← derive a
  ps ← derive-fields tel
  Just (cons p ps)

-- Instantiating a field and then the rest agrees with extending
-- the original substitution by that field in one step.
opaque
  unfolding ScopeThings RScope subToSubst _≈S_
  @0 consume : ∀ {@0 z} (σ : α ⇒ β) (Δ : Context β) (arg : Term β)
    (tel : Telescope (α ▸ z) r)
    → substTelescope (idSubst (singScope Δ) ▹ z ↦ arg)
        (substTelescope (liftBindSubst {x = z} {y = z} σ) tel)
      ≡ substTelescope (σ ▹ z ↦ arg) tel
  consume {z = z} σ Δ arg tel =
    trans (substTelescope-comp (liftBindSubst {x = z} {y = z} σ) (idSubst (singScope Δ) ▹ z ↦ arg) tel)
          (substTelescope-ext (consume-agree σ Δ arg) tel)

data FieldCasts (Γ : Context β) : ∀ {@0 r} → TermS β r → Telescope β r → Telescope β r → Set where
  stop : FieldCasts Γ TSNil EmptyTel EmptyTel
  step : ∀ {@0 x} {q : Qty} {v : Term β} {vs : TermS β r}
    {a b : Type β} {l k : Telescope (β ▸ x) r}
    → Γ ⊢ a ≅ᵀ b → CastStable Γ a b
    → FieldCasts Γ vs (substTelescope (idSubst (singScope Γ) ▹ x ↦ v) l)
                      (substTelescope (idSubst (singScope Γ) ▹ x ↦ v) k)
    → FieldCasts Γ (TSCons v vs) (ExtendTel q x a l) (ExtendTel q x b k)

@0 forget : ∀ {Γ : Context β} {vs : TermS β r} {l k}
  → FieldCasts Γ vs l k → ConvTelEq Γ vs l k
forget stop = CTENil
forget (step cv _ rest) = CTECons cv (forget rest)

@0 retain : ∀ {Γ : Context β} {vs : TermS β r} {l k}
  (p : FieldCasts Γ vs l k) (t : Γ ⊢ˢ vs ∶ l) → SubstDirectTyS t
  → SubstDirectTyS (castTyTermS (forget p) t)
retain stop TyNil _ = tt
retain (step _ h rest) (TyCons t ts) (d , ds) = (d , h) , retain rest ts ds

opaque
  unfolding RScope
  @0 telescope : ∀ {Γ : Context β} {σ τ : α ⇒ β} {tel : Telescope α r}
    → Families tel → Related Γ σ τ → (vs : TermS β r)
    → FieldCasts Γ vs (substTelescope σ tel) (substTelescope τ tel)
  telescope nil h TSNil = stop
  telescope {Γ = Γ} {σ} {τ} {tel = ExtendTel _ x _ tel} (cons p ps) h (TSCons v vs) =
    step (change p h) (preserves (change p) h)
      (transport (λ l → FieldCasts Γ vs l _) (sym (consume σ Γ v tel))
        (transport (FieldCasts Γ vs (substTelescope (σ ▹ x ↦ v) tel)) (sym (consume τ Γ v tel))
          (telescope ps (extend h same) vs)))

@0 constructor-fields : ∀ {d : NameData} (c : NameDataCon d)
  {Γ : Context β} {ps qs : TermS β (dataParScope d)}
  (let con = sigCons sig d c)
  → Families (conIndTel con) → Joins Γ ps qs → (vs : TermS β (dataFieldScope c))
  → FieldCasts Γ vs (instConIndTel con ps) (instConIndTel con qs)
constructor-fields c shape js vs = telescope shape (append empty js) vs

@0 position : NameInR r → Index
position (⟨ _ ⟩ k) = value k

@0 Before : Index → Index → Set
Before _ Zero = ⊥
Before Zero (Suc _) = ⊤
Before (Suc i) (Suc j) = Before i j

-- Projections compare different values in the two prefixes. The
-- induction extends Related with each pair until the requested field.
private
  @0 move-both : ∀ {Γ : Context β} {a b c d : Type β}
    → a ≡ c → b ≡ d → Γ ⊢ c ≅ᵀ d → Γ ⊢ a ≅ᵀ b
  move-both refl refl p = p

opaque
  unfolding ScopeThings RScope lookupNameRinTel etaProjTermS
  private
    @0 skip : ∀ {@0 x} {σ : α ⇒ β} {Γ : Context β} (u : Term β) (us : TermS β r)
      (q : Qty) (a : Type α) (tel : Telescope (α ▸ x) r) (@0 w : Name) (k : r ∋ w)
      → lookupNameRinTel (singScope Γ) (TSCons {x = x} u us)
          (substTelescope σ (ExtendTel q x a tel)) (⟨ w ⟩ (Suc (value k) ⟨ IsSucR (proof k) ⟩))
        ≡ lookupNameRinTel (singScope Γ) us (substTelescope (σ ▹ x ↦ u) tel) (⟨ w ⟩ k)
    skip {σ = σ} {Γ} u us q a tel w k =
      trans (lookupNameRinTel-there (singScope Γ) u us q (substType σ a)
               (substTelescope (liftBindSubst σ) tel) w k)
        (trans (lookupNameRinTel-cons-step (singScope Γ) u us
                 (substTelescope (liftBindSubst σ) tel) (⟨ w ⟩ k))
          (cong (λ t → lookupNameRinTel (singScope Γ) us t (⟨ w ⟩ k)) (consume σ Γ u tel)))

  @0 field-type : ∀ {Γ : Context β} {σ τ : α ⇒ β} {tel : Telescope α r}
    {us : TermS β r} → Families tel → Related Γ σ τ
    → (rr : Singleton r) (proj : NameInR r → Term β) (f : NameInR r)
    → (∀ g → Before (position g) (position f) → Join Γ (lookupNameRinTermS us g) (proj g))
    → Γ ⊢ lookupNameRinTel (singScope Γ) us (substTelescope σ tel) f
      ≅ᵀ lookupNameRinTel (singScope Γ) (etaProjTermS rr proj) (substTelescope τ tel) f
  field-type nil _ _ _ (⟨ _ ⟩ (_ ⟨ () ⟩)) _
  field-type {Γ = Γ} {σ} {τ} {tel = ExtendTel q x a tel} {TSCons u us}
    (cons p ps) h ((Erased _ ∷ xs) ⟨ refl ⟩) proj (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) _ =
    let v = proj (⟨ x ⟩ inRHere)
    in move-both (trans (substType-weaken-drop {x = x} (idSubst (singScope Γ)) u (substType σ a))
                        (substType-id (singScope Γ) (substType σ a)))
                 (trans (substType-weaken-drop {x = x} (idSubst (singScope Γ)) v (substType τ a))
                        (substType-id (singScope Γ) (substType τ a))) (change p h)
  field-type {Γ = Γ} {σ} {τ} {tel = ExtendTel q x a tel} {TSCons u us}
    (cons p ps) h ((Erased _ ∷ xs) ⟨ refl ⟩) proj (⟨ w ⟩ (Suc n ⟨ IsSucR k ⟩)) joins =
    let v = proj (⟨ x ⟩ inRHere)
        vs = etaProjTermS (xs ⟨ refl ⟩) (λ where (⟨ y ⟩ i) → proj (⟨ y ⟩ inRThere i))
    in move-both (skip {σ = σ} {Γ} u us q a tel w (n ⟨ k ⟩))
                 (skip {σ = τ} {Γ} v vs q a tel w (n ⟨ k ⟩))
                 (field-type {us = us} ps (extend h (joins (⟨ x ⟩ inRHere) tt)) (xs ⟨ refl ⟩)
                   (λ where (⟨ y ⟩ i) → proj (⟨ y ⟩ inRThere i)) (⟨ w ⟩ (n ⟨ k ⟩))
                   (λ { (⟨ y ⟩ i) lt → transport (λ t → Join Γ t (proj (⟨ y ⟩ inRThere i)))
                      (lookupNameRinTermS-there {y = x} u us y i) (joins (⟨ y ⟩ inRThere i) lt) }))

@0 projection : ∀ {rn : NameRec} {ps qs : TermS mempty (recParScope rn)}
  {u : Term mempty} {us : TermS mempty (recFieldScope rn)}
  (let rt = sigRecs sig rn)
  → Families (recConArgTel rt) → Joins CtxEmpty ps qs
  → EvalC u (TRecCon rn us)
  → (rr : Singleton (recFieldScope rn)) (f : NameProj rn)
  → (∀ g → Before (position g) (position f) → Σ[ v ∈ Term mempty ] (EvalC (lookupNameRinTermS us g) v × IsStableWHNF v))
  → CtxEmpty ⊢ lookupNameRinTel (singScope CtxEmpty) us (instRecConArgTel rt ps) f
    ≅ᵀ projectionType CtxEmpty (etaProjTermS rr (TProj {rn = rn} u)) rt qs f
projection {rn = rn} {u = u} {us} p js ev rr f values =
  field-type {us = us} p (append empty js) rr (TProj {rn = rn} u) f each
  where
    @0 each : ∀ g → Before (position g) (position f) → Join CtxEmpty (lookupNameRinTermS us g) (TProj {rn = rn} u g)
    each g lt with values g lt
    ... | v , e , h = common (evalC-reduces e) (evalC-reduces (EvCProjRec ev e)) h

-- Non-propositional telescopes rule out the proof-only comparison
-- constructor. This condition is checked after each preceding argument.
opaque
  unfolding RScope
  @0 Ordinary : Context β → TermS β r → Telescope β r → Set
  Ordinary Γ TSNil EmptyTel = ⊤
  Ordinary Γ (TSCons v vs) (ExtendTel _ x a tel) =
    (isPropSort (typeSort a) ≡ False) × Ordinary Γ vs (substTelescope (idSubst (singScope Γ) ▹ x ↦ v) tel)

  @0 typed-joins : ∀ {Γ : Context β} {us vs : TermS β r} {tel}
    → Ordinary Γ us tel → DT.Spine Γ us vs tel → Joins Γ us vs
  typed-joins _ DT.end = done
  typed-joins (np , rest) (DT.next (terms _ _ _ j) p) = more j (typed-joins rest p)
  typed-joins (np , _) (DT.next (proofs _ _ _ is) _) with trans (sym np) is
  ... | ()

@0 from-parameters : ∀ {d : NameData} (c : NameDataCon d)
  {Γ : Context β} {ps qs : TermS β (dataParScope d)}
  (let con = sigCons sig d c; tel = instDataParTel (sigData sig d))
  → Families (conIndTel con) → Ordinary Γ ps tel → DT.Spine Γ ps qs tel
  → (vs : TermS β (dataFieldScope c))
  → ConvTelEq Γ vs (instConIndTel con ps) (instConIndTel con qs)
from-parameters c shape np p vs = forget (constructor-fields c shape (typed-joins np p) vs)

@0 compare-args : (ctx : Context β) (us vs : TermS β r) (tel : Telescope β r)
  → TCM (Joins ctx us vs)
compare-args ctx us vs tel = do
  p ← DT.compare-spine ctx us vs tel
  case computational p of λ where
    Nothing → tcError "Transport requires computational equality"
    (Just js) → return js

-- Evaluation can cross any number of applications and case selections.
-- The two values need only be related instances of the same stable head.
-- In particular their arguments need not be syntactically equal.
data Evaluated : Term mempty → Term mempty → Set where
  results : ∀ {@0 α} {t : Term α} {σ τ : α ⇒ mempty} {u v}
    → IsStableWHNF t → Head t → Related CtxEmpty σ τ
    → EvalC u (substTerm σ t) → EvalC v (substTerm τ t)
    → Evaluated u v

@0 evaluated : ∀ {s u v} → Evaluated u v → CtxEmpty ⊢ El s u ≅ᵀ El s v
evaluated (results _ p h l r) =
  CType CSortRefl (CTRedL (evalC-reduces l) (CTRedR (evalC-reduces r) (congruent p h)))

@0 evaluated-after : ∀ {s u v} → Evaluated u v → CastStable CtxEmpty (El s u) (El s v)
evaluated-after (results {t = t} {σ} {τ} ready p h l r) {σ = ρ} {Δ} cs =
  DT.expand (ReducesTo-subst-whnf cs (evalC-reduces l) (isStableWHNF-subst σ t ready))
            (ReducesTo-subst-whnf cs (evalC-reduces r) (isStableWHNF-subst τ t ready))
            (CType CSortRefl (images-after σ τ ρ t p h cs))
  where
    @0 images-after : ∀ {@0 α β} {Δ : Context β} (σ τ : α ⇒ mempty) (ρ : mempty ⇒ β) (t : Term α)
      → Head t → Related CtxEmpty σ τ → CtxSubst ρ CtxEmpty Δ
      → Δ ⊢ substTerm ρ (substTerm σ t) ≅ᵀᵐ substTerm ρ (substTerm τ t)
    images-after σ τ ρ t p h cs rewrite substTerm-comp σ ρ t | substTerm-comp τ ρ t =
      congruent p (post h cs)

-- No requirement that either function is already a lambda or that
-- either instantiated body has reached weak head normal form.
@0 beta-evaluated : ∀ {@0 x y} {f g a b u v}
  → EvalC f (TLam x a) → EvalC g (TLam y b)
  → Evaluated (substTerm (SNil ▹ x ↦ u) a) (substTerm (SNil ▹ y ↦ v) b)
  → Evaluated (TApp f u) (TApp g v)
beta-evaluated ef eg (results {t = t} ready p h l r) =
  results {t = t} ready p h (EvCAppBeta ef l) (EvCAppBeta eg r)

@0 case-evaluated : ∀ {@0 x} {d : NameData} {c : NameDataCon d} {ri u v us vs}
  {bs ds : Branches mempty d (AllNameCon d)} {m n : Type (mempty ◂▸ dataIxScope d ▸ x)}
  {rf sf : Singleton (dataFieldScope c)} {b e : Term (mempty ◂▸ dataFieldScope c)}
  → EvalC u (TDataCon {d = d} c us) → EvalC v (TDataCon {d = d} c vs)
  → lookupBranch bs c ≡ Just (rf , b) → lookupBranch ds c ≡ Just (sf , e)
  → Evaluated (substTerm (extSubst SNil us) b) (substTerm (extSubst SNil vs) e)
  → Evaluated (TCase {x = x} d ri u bs m) (TCase {x = x} d ri v ds n)
case-evaluated eu ev lb le (results {t = t} ready p h l r) =
  results {t = t} ready p h (EvCCaseBranch eu lb l) (EvCCaseBranch ev le r)
