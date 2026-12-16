{-# OPTIONS --erasure #-}

-- Computationally related substitutions whose two endpoints also
-- satisfy the kernel's variable and let obligations.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Typing
open import Agda.Core.Reduce using (lookupBranch)
open import Agda.Core.Metatheory.ParallelReduction using (composeSubst-extKeep-extSubst; extSubst-ext; lookupBranch-subst; substTerm-extSubst-comm; lookupNameRinTermS-subst)
open import Agda.Core.Metatheory.ReductionSubst using (IsStableWHNF)
open import Agda.Core.Metatheory.ErasureCorrectness using (EvalC; EvCDefSome; EvCAppBeta; EvCAnn; EvCLet; EvCProjRec; EvCCaseBranch; EvCLam; EvCData; EvCRec; EvCPi; EvCSort; EvCLevel; EvCLZero; EvCLSuc; EvCLMax; EvCPrimTy; EvCLit; EvCDataCon; EvCRecCon)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra
open import Agda.Core.Metatheory.CoreSubjectReduction
open import Agda.Core.Metatheory.CoreTypingMetatheory using (ReducesTo-det; CtxWk; DirectTy; ConvType-wk; ctxWk-extend)
open import Agda.Core.Metatheory.StableConversion using (TermEq; terms; proofs; Join; same; common)
open import Agda.Core.Metatheory.ConversionSubst using (evalC-reduces)
import Agda.Core.Metatheory.DependentTransport as DT
import Agda.Core.Metatheory.SubstitutionCongruence as C

module Agda.Core.Metatheory.TypedSubstitution
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 α β γ : Scope Name
  @0 r : RScope Name

-- Weakening a substitution also transports its let equations. Neither
-- branch of substLet can be dropped, even for an open neutral spine.
@0 weaken-substitution : ∀ {σ : α ⇒ β} {Γ : Context α} {Δ : Context β}
  {p : β ⊆ γ} {Θ : Context γ}
  → CtxSubst σ Γ Δ → CtxWk p Δ Θ → CtxSubst (weakenSubst p σ) Γ Θ
substWk (weaken-substitution {σ = σ} {Γ} {p = p} cs cw) {p = q} cw' {w} k
  rewrite lookupSubst-weaken-c p σ w k
        | sym (weakenType-subst p σ (lookupVar Γ (⟨ w ⟩ k)))
        | weakenTerm-comp p q (lookupSubst σ w k)
        | weakenType-comp p q (substType σ (lookupVar Γ (⟨ w ⟩ k))) =
  substWk cs (ctxWk-comp cw cw') k
substLet (weaken-substitution {σ = σ} {p = p} cs cw) {p = q} cw' {w} k b eq
  rewrite lookupSubst-weaken-c p σ w k
        | sym (weakenTerm-subst p σ b)
        | weakenTerm-comp p q (lookupSubst σ w k)
        | weakenTerm-comp p q (substTerm σ b) =
  substLet cs (ctxWk-comp cw cw') k b eq

record Pair (Γ : Context α) (Δ : Context β) (σ τ : α ⇒ β) : Set where
  constructor pair
  field
    @0 first : CtxSubst σ Γ Δ
    @0 second : CtxSubst τ Γ Δ
    @0 agreement : C.Related Δ σ τ
open Pair public

@0 empty : ∀ {Δ : Context β} → Pair CtxEmpty Δ SNil SNil
empty = pair ctxSubst-empty ctxSubst-empty C.empty

-- Comparisons check both arguments at the left instance. The right
-- substitution needs the right instance of the dependent domain.
@0 extend : ∀ {@0 x} {σ τ : α ⇒ β} {Γ : Context α} {Δ : Context β}
  {u v : Term β} {a : Type α}
  → Pair Γ Δ σ τ → C.Family a → Join Δ u v
  → (l : Δ ⊢ u ∶ substType σ a) → DirectTy l
  → (r : Δ ⊢ v ∶ substType σ a) → DirectTy r
  → Pair (Γ , x ∶ a) Δ (σ ▹ x ↦ u) (τ ▹ x ↦ v)
extend p shape j l dl r dr =
  pair (ctxSubst-cons-extend (first p) l dl)
       (ctxSubst-cons-extend (second p) (TyConv r (C.change shape (agreement p))) dr)
       (C.extend (agreement p) j)

-- Both substitutions enter the same target context. Its fresh
-- variable has the left domain and is cast for the right substitution.
opaque
  unfolding ScopeThings
  @0 keep : ∀ {@0 x} {σ τ : α ⇒ β} {Γ : Context α} {Δ : Context β}
    {a : Type α} → Pair Γ Δ σ τ → C.Family a
    → Pair (Γ , x ∶ a) (Δ , x ∶ substType σ a)
        (liftBindSubst σ) (liftBindSubst τ)
  keep {x = x} {σ} {τ} {Γ} {Δ} {a} p shape =
    let cw = ctxWk-extend {x = x} Δ (substType σ a)
        cv = ConvType-wk cw (C.change shape (agreement p))
    in pair (ctxSubst-keep-extend (first p) a)
         (ctxSubst-cons-extend (weaken-substitution (second p) cw)
           (TyConv TyTVar (transport (λ z → Δ , x ∶ substType σ a ⊢ _ ≅ᵀ z)
             (weakenType-subst (subBindDrop subRefl) τ a) cv)) tt)
         (C.lift-related (substType σ a) (agreement p))

-- Require weakening evidence for the actual endpoint derivations.
-- A comparison based solely on proof irrelevance supplies no Join.
@0 Supported : ∀ {Δ : Context β} {us vs : TermS β r} {tel}
  → DT.Spine Δ us vs tel → Set
Supported DT.end = ⊤
Supported (DT.next (terms _ l r _) ps) = DirectTy l × (DirectTy r × Supported ps)
Supported (DT.next (proofs _ _ _ _) _) = ⊥

private
  @0 move : ∀ {Δ : Context β} {us vs : TermS β r} {l k}
    → l ≡ k → (p : DT.Spine Δ us vs l) → Supported p
    → Σ[ q ∈ DT.Spine Δ us vs k ] Supported q
  move refl p h = p , h

opaque
  unfolding ScopeThings RScope
  @0 telescope : ∀ {σ τ : α ⇒ β} {Γ : Context α} {Δ : Context β}
    {us vs : TermS β r} {tel : Telescope α r}
    → Pair Γ Δ σ τ → C.Families tel
    → (p : DT.Spine Δ us vs (substTelescope σ tel)) → Supported p
    → Pair (addContextTel Γ tel) Δ (extSubst σ us) (extSubst τ vs)
  telescope p C.nil DT.end _ = p
  telescope {σ = σ} {Δ = Δ} {us = TSCons u us} {tel = ExtendTel q x a tel}
    p (C.cons shape rest) (DT.next (terms _ l r j) ps) (dl , dr , ds) =
    let tail = move (C.consume σ Δ u tel) ps ds
    in telescope (extend p shape j l dl r dr) rest (fst tail) (snd tail)
  telescope p (C.cons _ _) (DT.next (proofs _ _ _ _) _) ()

-- Unlike a raw conversion, these comparisons include formation of
-- both endpoints. The derivations come from the original typing.
record Formed (Δ : Context β) (a b : Type β) : Set where
  constructor formed
  field
    @0 left-type : Δ ⊢ unType a ∶ sortType (typeSort a)
    @0 right-type : Δ ⊢ unType b ∶ sortType (typeSort b)
    @0 conversion : Δ ⊢ a ≅ᵀ b
open Formed public

@0 instantiate : ∀ {σ τ : α ⇒ β} {Γ : Context α} {Δ : Context β} {a : Type α}
  → Pair Γ Δ σ τ → (t : Γ ⊢ unType a ∶ sortType (typeSort a)) → SubstDirectTy t
  → Δ ⊢ substType σ a ≅ᵀ substType τ a
  → Formed Δ (substType σ a) (substType τ a)
instantiate {σ = σ} {τ} {Δ = Δ} {a = El s u} p t d cv =
  formed (transport (λ a → Δ ⊢ substTerm σ u ∶ a) (subst-sortType σ s) (TyTerm-subst (first p) t d))
         (transport (λ a → Δ ⊢ substTerm τ u ∶ a) (subst-sortType τ s) (TyTerm-subst (second p) t d)) cv

@0 family-images : ∀ {σ τ : α ⇒ β} {Γ : Context α} {Δ : Context β} {a : Type α}
  → Pair Γ Δ σ τ → C.Family a
  → (t : Γ ⊢ unType a ∶ sortType (typeSort a)) → SubstDirectTy t
  → Formed Δ (substType σ a) (substType τ a)
family-images p shape t d = instantiate p t d (C.change shape (agreement p))

@0 open-images : ∀ {@0 x} {σ τ : α ⇒ β} {Γ : Context α} {Δ : Context β}
  {a : Type α} {b : Type (α ▸ x)}
  → Pair Γ Δ σ τ → C.Family a → C.Bound a b
  → (t : Γ , x ∶ a ⊢ unType b ∶ sortType (typeSort b)) → SubstDirectTy t
  → Formed (Δ , x ∶ substType σ a) (substType (liftBindSubst σ) b) (substType (liftBindSubst τ) b)
open-images p shape body t d =
  instantiate (keep p shape) t d (C.under body (agreement p))

-- Evaluate before choosing the closing substitutions. Each successful
-- step supplies a trace for every closing substitution, even if the
-- weak head retains open arguments. Search stops at a demanded variable.
record Uniform (u w : Term α) : Set where
  constructor uniform
  field
    @0 ready : IsStableWHNF w
    @0 close : (σ : _ ⇒ mempty) → EvalC (substTerm σ u) (substTerm σ w)
open Uniform public

opaque
  unfolding ScopeThings RScope subToSubst
  private
    @0 close-top : ∀ {@0 x} (σ : α ⇒ mempty) (u : Term α) (b : Term (α ▸ x))
      → substTerm σ (substTerm (idSubst (sing α) ▹ x ↦ u) b)
        ≡ substTerm (SNil ▹ x ↦ substTerm σ u) (substTerm (liftBindSubst σ) b)
    close-top {α = α} σ u b = substTop-comm (sing α) (singScope CtxEmpty) σ u b

    @0 contracted : ∀ {@0 x} {b : Term (α ▸ x)} {w : Term α}
      (σ : α ⇒ mempty) (u : Term α)
      → Uniform (substTerm (idSubst (sing α) ▹ x ↦ u) b) w
      → EvalC (substTerm (SNil ▹ x ↦ substTerm σ u) (substTerm (liftBindSubst σ) b)) (substTerm σ w)
    contracted {α = α} {b = b} σ u p =
      transport (λ t → EvalC t _) (close-top σ u b) (close p σ)

  @0 run : Fuel → (u : Term α) → Maybe (Σ[ w ∈ Term α ] Uniform u w)
  run None _ = Nothing
  run (More {{fl}}) u@(TLam _ _) = Just (u , uniform tt (λ _ → EvCLam))
  run (More {{fl}}) u@(TDataCon _ _) = Just (u , uniform tt (λ _ → EvCDataCon))
  run (More {{fl}}) u@(TRecCon _ _) = Just (u , uniform tt (λ _ → EvCRecCon))
  run (More {{fl}}) u@(TLit _) = Just (u , uniform tt (λ _ → EvCLit))
  run (More {{fl}}) u@(TData _ _ _) = Just (u , uniform tt (λ _ → EvCData))
  run (More {{fl}}) u@(TRec _ _) = Just (u , uniform tt (λ _ → EvCRec))
  run (More {{fl}}) u@(TPi _ _ _ _) = Just (u , uniform tt (λ _ → EvCPi))
  run (More {{fl}}) u@(TSort _) = Just (u , uniform tt (λ _ → EvCSort))
  run (More {{fl}}) u@TLevel = Just (u , uniform tt (λ _ → EvCLevel))
  run (More {{fl}}) u@TLZero = Just (u , uniform tt (λ _ → EvCLZero))
  run (More {{fl}}) u@(TLSuc _) = Just (u , uniform tt (λ _ → EvCLSuc))
  run (More {{fl}}) u@(TLMax _ _) = Just (u , uniform tt (λ _ → EvCLMax))
  run (More {{fl}}) u@(TPrimTy _) = Just (u , uniform tt (λ _ → EvCPrimTy))
  run (More {{fl}}) (TVar _) = Nothing
  run (More {{fl}}) (TDef f) with getBody sig f in eq
  ... | Nothing = Nothing
  ... | Just b = do
    w , p ← run fl (substTerm SNil b)
    Just (w , uniform (ready p) (λ σ → EvCDefSome eq
      (transport (λ t → EvalC t _) (trans (substTerm-comp SNil σ b) (substTerm-SNil-id b)) (close p σ))))
  run (More {{fl}}) (TAnn u _) = do
    w , p ← run fl u
    Just (w , uniform (ready p) (λ σ → EvCAnn (close p σ)))
  run {α = α} (More {{fl}}) (TLet x u b) = do
    w , p ← run fl (substTerm (idSubst (sing α) ▹ x ↦ u) b)
    Just (w , uniform (ready p) (λ σ → EvCLet (contracted {b = b} σ u p)))
  run {α = α} (More {{fl}}) (TApp f u) with run fl f
  ... | Just (TLam x b , pf) = do
    w , p ← run fl (substTerm (idSubst (sing α) ▹ x ↦ u) b)
    Just (w , uniform (ready p) (λ σ → EvCAppBeta (close pf σ) (contracted {b = b} σ u p)))
  ... | _ = Nothing
  run (More {{fl}}) (TProj {rn = rn} u f) with run fl u
  ... | Just (TRecCon sn us , pu) with decNamesIn rn sn
  ...   | False ⟨ _ ⟩ = Nothing
  ...   | True ⟨ refl ⟩ = do
    w , p ← run fl (lookupNameRinTermS us f)
    Just (w , uniform (ready p) (λ σ → EvCProjRec (close pu σ)
      (transport (λ t → EvalC t _) (lookupNameRinTermS-subst σ us f) (close p σ))))
  run (More {{fl}}) (TProj _ _) | _ = Nothing
  run {α = α} (More {{fl}}) (TCase d _ u bs _) with run fl u
  ... | Just (TDataCon {d = e} c us , pu) with decNamesIn d e
  ...   | False ⟨ _ ⟩ = Nothing
  ...   | True ⟨ refl ⟩ with lookupBranch bs c in eq
  ...     | Nothing = Nothing
  ...     | Just (rf , b) = do
    w , p ← run fl (substTerm (extSubst (idSubst (sing α)) us) b)
    Just (w , uniform (ready p) (λ σ → EvCCaseBranch (close pu σ) (lookupBranch-subst σ bs c eq)
      (transport (λ t → EvalC t _) (substTerm-extSubst-comm rf (sing α) (singScope CtxEmpty) σ us b) (close p σ))))
  run (More {{fl}}) (TCase _ _ _ _ _) | _ = Nothing

@0 evaluations : ∀ {σ τ : α ⇒ mempty} {Γ : Context α} {u w : Term α}
  → Pair Γ CtxEmpty σ τ → Uniform u w → C.Head w
  → C.Evaluated (substTerm σ u) (substTerm τ u)
evaluations {σ = σ} {τ} {w = w} p tr h =
  C.results {t = w} (ready tr) h (agreement p) (close tr σ) (close tr τ)

-- Both closing substitutions need to agree on the selected constructor.
-- For an atomic scrutinee this follows from determinism, including the
-- case where one image must compute before exposing its constructor.
@0 same-value : ∀ {u v l r} → Join CtxEmpty u v → EvalC u l → EvalC v r → l ≡ r
same-value same p q = ReducesTo-det (evalC-reduces p) (evalC-reduces q)
same-value (common a b _) p q =
  trans (ReducesTo-det (evalC-reduces p) a) (ReducesTo-det b (evalC-reduces q))

record Choice (d : NameData) (u v : Term mempty) : Set where
  constructor choice
  field
    @0 tag : NameDataCon d
    @0 left-fields right-fields : TermS mempty (dataFieldScope tag)
    @0 left-run : EvalC u (TDataCon {d = d} tag left-fields)
    @0 right-run : EvalC v (TDataCon {d = d} tag right-fields)
    @0 fields-agree : C.Joins CtxEmpty left-fields right-fields

private
  @0 closed : Fuel → (u : Term mempty) → Maybe (Σ[ v ∈ Term mempty ] EvalC u v)
  closed fl u = do
    w , p ← run fl u
    Just (_ , transport (λ t → EvalC t _) (substTerm-SNil-id u) (close p SNil))

  @0 identical-fields : (us : TermS mempty r) → C.Joins CtxEmpty us us
  identical-fields TSNil = C.done
  identical-fields (TSCons _ us) = C.more same (identical-fields us)

  @0 choose-atom : (fl : Fuel) (d : NameData) {u v : Term mempty}
    → Join CtxEmpty u v → Maybe (Choice d u v)
  choose-atom fl d {u} {v} j with closed fl u
  ... | Just (TDataCon {d = e} c us , p) with decNamesIn d e
  ...   | False ⟨ _ ⟩ = Nothing
  ...   | True ⟨ refl ⟩ = do
    _ , q ← closed fl v
    Just (choice c us us p (transport (EvalC v) (sym (same-value j p q)) q) (identical-fields us))
  choose-atom _ _ _ | _ = Nothing

-- When the open scrutinee computes to a constructor its fields can
-- differ after closing. Compare their images instead of equating them.
@0 choose : ∀ {σ τ : α ⇒ mempty} → Fuel → (d : NameData) (u : Term α)
  → C.Related CtxEmpty σ τ → Maybe (Choice d (substTerm σ u) (substTerm τ u))
choose {σ = σ} {τ} fl d u h with run fl u
... | Just (TDataCon {d = e} c us , p) with decNamesIn d e
...   | False ⟨ _ ⟩ = Nothing
...   | True ⟨ refl ⟩ = do
  args ← C.inspect-args us
  Just (choice c _ _ (close p σ) (close p τ) (C.images args h))
choose fl d u h | _ = do
  arg ← C.inspect-atom u
  choose-atom fl d (C.image arg h)

-- Closing the branch under its binders and then supplying the runtime
-- fields agrees with extending the closing substitution in one step.
opaque
  unfolding ScopeThings RScope _≈S_
  @0 branch-image : (rf : Singleton r) (σ : α ⇒ mempty) (us : TermS mempty r)
    (b : Term (α ◂▸ r))
    → substTerm (extSubst SNil us) (substTerm (substExtScopeKeep rf σ) b)
      ≡ substTerm (extSubst σ us) b
  branch-image rf σ us b =
    trans (substTerm-comp (substExtScopeKeep rf σ) (extSubst SNil us) b)
      (substTerm-ext (λ w k →
        trans (composeSubst-extKeep-extSubst rf σ SNil us w k)
          (extSubst-ext (composeSubst σ SNil) σ
            (λ x i → trans (lookup-composeSubst σ SNil x i)
                           (substTerm-SNil-id (lookupSubst σ x i))) us w k)) b)

private
  @0 move-results : ∀ {l r u v} → l ≡ u → r ≡ v → C.Evaluated u v → C.Evaluated l r
  move-results refl refl p = p

-- Lift a comparison of the selected open body to the two whole cases.
-- The recorded lookup rules out missing or absurd branches.
@0 selected : ∀ {@0 x} {σ τ : α ⇒ mempty} {d : NameData} {ri u}
  {bs : Branches α d (AllNameCon d)} {m : Type (α ◂▸ dataIxScope d ▸ x)}
  (sel : Choice d (substTerm σ u) (substTerm τ u))
  (let open Choice sel)
  {rf : Singleton (dataFieldScope tag)} {b : Term (α ◂▸ dataFieldScope tag)}
  → lookupBranch bs tag ≡ Just (rf , b)
  → C.Evaluated (substTerm (extSubst σ left-fields) b) (substTerm (extSubst τ right-fields) b)
  → C.Evaluated (substTerm σ (TCase {x = x} d ri u bs m)) (substTerm τ (TCase {x = x} d ri u bs m))
selected {σ = σ} {τ} {bs = bs} (choice c us vs l r _) {rf} {b} eq p =
  C.case-evaluated l r (lookupBranch-subst σ bs c eq) (lookupBranch-subst τ bs c eq)
    (move-results (branch-image rf σ us b) (branch-image rf τ vs b) p)

-- A uniform computation remains the fast path. On a demanded input
-- descend into just the selected branch, extending both environments.
mutual
  @0 paired : ∀ {σ τ : α ⇒ mempty} → Fuel → (u : Term α)
    → C.Related CtxEmpty σ τ → Maybe (C.Evaluated (substTerm σ u) (substTerm τ u))
  paired None _ _ = Nothing
  paired {σ = σ} {τ} (More {{fl}}) u h with run (More {{fl}}) u
  ... | Just (w , tr) = do
    p ← C.derive-head w
    Just (C.results {t = w} (ready tr) p h (close tr σ) (close tr τ))
  ... | Nothing = resume fl u h

  @0 resume : ∀ {σ τ : α ⇒ mempty} → Fuel → (u : Term α)
    → C.Related CtxEmpty σ τ → Maybe (C.Evaluated (substTerm σ u) (substTerm τ u))
  resume {σ = σ} {τ} fl (TCase {x = x} d ri u bs m) h with choose fl d u h
  ... | Nothing = Nothing
  ... | Just sel@(choice c us vs l r js) with lookupBranch bs c in eq
  ...   | Nothing = Nothing
  ...   | Just (rf , b) = do
    p ← paired fl b (C.append h js)
    Just (selected {x = x} {σ = σ} {τ} {d} {ri} {u} {bs} {m} sel {rf} {b} eq p)
  resume {α = α} {σ} {τ} fl (TApp f u) h with run fl f
  ... | Just (TLam x b , pf) = do
    p ← paired fl (substTerm (idSubst (sing α) ▹ x ↦ u) b) h
    Just (C.beta-evaluated (close pf σ) (close pf τ)
      (move-results (sym (close-top σ u b))
                    (sym (close-top τ u b)) p))
  ... | _ = Nothing
  resume _ _ _ = Nothing

-- The syntactic path includes preserved neutrals. When it cannot
-- certify a family, try computing its open head before closing it.
@0 compare-images : ∀ {σ τ : α ⇒ mempty} → Fuel → (a : Type α)
  → C.Related CtxEmpty σ τ → Maybe (CtxEmpty ⊢ substType σ a ≅ᵀ substType τ a)
compare-images fl a h with C.at-images a h
... | Just cv = Just cv
compare-images {σ = σ} {τ} fl (El s u) h | Nothing = do
  k ← C.inspect-sort s
  e ← paired fl u h
  Just (transport (λ z → CtxEmpty ⊢ substType σ (El s u) ≅ᵀ El z (substTerm τ u))
    (C.unchanged k σ τ) (C.evaluated e))

@0 checked-images : ∀ {σ τ : α ⇒ mempty} {Γ : Context α}
  → Fuel → Pair Γ CtxEmpty σ τ → (a : Type α)
  → (t : Γ ⊢ unType a ∶ sortType (typeSort a)) → SubstDirectTy t
  → Maybe (Formed CtxEmpty (substType σ a) (substType τ a))
checked-images fl p a t d = instantiate {a = a} p t d <$> compare-images fl a (agreement p)
