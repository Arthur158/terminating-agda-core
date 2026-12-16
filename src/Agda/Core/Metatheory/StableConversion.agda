{-# OPTIONS --erasure #-}

-- A conservative conversion relation for dependent substitution. Both
-- endpoints are typed. A comparison on neutral heads can use syntactic
-- equality but cannot guess how their spines behave after substitution.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Checkers.Converter using (reduceTo; synEqTerm)
open import Agda.Core.Checkers.TypeCheck using (checkType)
open import Agda.Core.TCM.Instances
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Typing
open import Agda.Core.Metatheory.CoreTypingMetatheory using (ReducesTo-det)
open import Agda.Core.Metatheory.CoreSubjectReduction
open import Agda.Core.Metatheory.DeclarativeConversionMetatheory using (renameTop-substitution)
open import Agda.Core.Metatheory.ReductionSubst
  using (IsStableWHNF; ReducesTo-subst-whnf; isStableWHNF-subst)

module Agda.Core.Metatheory.StableConversion
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β : Scope Name
  @0 Γ : Context α
  @0 Δ : Context β
  @0 u v w : Term α
  @0 a b e : Type α
  @0 s : Sort α

data Join (Γ : Context α) : Term α → Term α → Set where
  same : Join Γ u u
  common : ReducesTo Γ u w → ReducesTo Γ v w → IsStableWHNF w → Join Γ u v

@0 reverse-join : Join Γ u v → Join Γ v u
reverse-join same = same
reverse-join (common p q h) = common q p h

@0 chain : Join Γ u v → Join Γ v w → Join Γ u w
chain same q = q
chain p same = p
chain (common p q h) (common r t _) with ReducesTo-det q r
... | refl = common p t h

@0 substitute : ∀ {σ : α ⇒ β} {Γ : Context α} {Δ : Context β} {u v}
  → CtxSubst σ Γ Δ → Join Γ u v → Join Δ (substTerm σ u) (substTerm σ v)
substitute cs same = same
substitute {σ = σ} cs (common {w = w} p q h) =
  common (ReducesTo-subst-whnf cs p h) (ReducesTo-subst-whnf cs q h) (isStableWHNF-subst σ w h)

@0 as-type : Join Γ u v → Γ ⊢ El s u ≅ᵀ El s v
as-type same = CTypeRefl
as-type (common p q _) = CType CSortRefl (CTRedL p (CTRedR q CTRefl))

data TypeEq (Γ : Context α) : Type α → Type α → Set where
  typed : Γ ⊢ u ∶ sortType s → Γ ⊢ v ∶ sortType s → Join Γ u v → TypeEq Γ (El s u) (El s v)

@0 symmetric : TypeEq Γ a b → TypeEq Γ b a
symmetric (typed tu tv j) = typed tv tu (reverse-join j)

@0 transitive : TypeEq Γ a b → TypeEq Γ b e → TypeEq Γ a e
transitive (typed tu _ j) (typed _ tw k) = typed tu tw (chain j k)

@0 cast : TypeEq Γ a b → Γ ⊢ a ≅ᵀ b
cast (typed _ _ j) = as-type j

@0 stable : TypeEq Γ a b → CastStable Γ a b
stable (typed _ _ j) cs = as-type (substitute cs j)

data TermEq (Γ : Context α) (a : Type α) : Term α → Term α → Set where
  terms : Γ ⊢ unType a ∶ sortType (typeSort a) → Γ ⊢ u ∶ a → Γ ⊢ v ∶ a
    → Join Γ u v → TermEq Γ a u v
  proofs : Γ ⊢ unType a ∶ sortType (typeSort a) → Γ ⊢ u ∶ a → Γ ⊢ v ∶ a
    → isPropSort (typeSort a) ≡ True → TermEq Γ a u v

@0 reverse-term : TermEq Γ a u v → TermEq Γ a v u
reverse-term (terms ta tu tv h) = terms ta tv tu (reverse-join h)
reverse-term (proofs ta tu tv h) = proofs ta tv tu h

@0 chain-term : TermEq Γ a u v → TermEq Γ a v w → TermEq Γ a u w
chain-term (terms ta tu _ j) (terms _ _ tw k) = terms ta tu tw (chain j k)
chain-term (proofs ta tu _ p) (terms _ _ tw _) = proofs ta tu tw p
chain-term (proofs ta tu _ p) (proofs _ _ tw _) = proofs ta tu tw p
chain-term (terms ta tu _ _) (proofs _ _ tw p) = proofs ta tu tw p

@0 as-term : TermEq Γ a u v → Γ ⊢ u ≅ v ∶ a
as-term (terms _ _ _ same) = CRefl
as-term (terms _ _ _ (common p q _)) = CRedL p (CRedR q CRefl)
as-term {a = El _ _} (proofs _ _ _ p) = CPropIrrel p

@0 stable-term : ∀ {σ : α ⇒ β} {Γ : Context α} {Δ : Context β} {a u v}
  → CtxSubst σ Γ Δ → TermEq Γ a u v → Δ ⊢ substTerm σ u ≅ substTerm σ v ∶ substType σ a
stable-term cs (terms _ _ _ h) = as-join (substitute cs h)
  where
    @0 as-join : Join Γ u v → Γ ⊢ u ≅ v ∶ a
    as-join same = CRefl
    as-join (common p q _) = CRedL p (CRedR q CRefl)
stable-term {σ = σ} {a = El s _} cs (proofs _ _ _ p) =
  CPropIrrel (trans (substSort-preserves-prop σ s) p)

-- Proof-producing comparison. Unknown neutral spines are inconclusive.
@0 canonical : (u : Term α) → Maybe (IsStableWHNF u)
canonical (TDataCon _ _) = Just tt
canonical (TRecCon _ _)  = Just tt
canonical (TData _ _ _)  = Just tt
canonical (TRec _ _)     = Just tt
canonical (TLam _ _)     = Just tt
canonical (TPi _ _ _ _)  = Just tt
canonical (TSort _)      = Just tt
canonical TLevel         = Just tt
canonical TLZero         = Just tt
canonical (TLSuc _)      = Just tt
canonical (TLMax _ _)    = Just tt
canonical (TPrimTy _)    = Just tt
canonical (TLit _)       = Just tt
canonical _ = Nothing

-- The production syntax comparison skips lambdas. In erased proofs
-- we can compare binder names and then compare the bodies in one scope.
@0 same-head : (u v : Term α) → Maybe (Erase (u ≡ v))
same-head (TLam x b) (TLam y c) =
  ifDec ((x == y) ⟨ isEquality x y ⟩)
    (λ where {{refl}} → do
      Erased refl ← same-head b c
      Just (Erased refl))
    Nothing
same-head u v = synEqTerm u v

@0 compare-heads : (ctx : Context α) (u v : Term α) → TCM (Join ctx u v)
compare-heads ctx u v with same-head u v
... | Just (Erased refl) = return same
... | Nothing = do
  p ⟨ rp ⟩ ← reduceTo ctx u
  q ⟨ rq ⟩ ← reduceTo ctx v
  case same-head p q of λ where
    Nothing → tcError "No common reduct found"
    (Just (Erased refl)) → case canonical p of λ where
      Nothing → tcError "Unstable neutral reduct"
      (Just h) → return (common rp rq h)

@0 compare-types : (ctx : Context α) (s : Sort α) (u v : Term α)
  → TCM (TypeEq ctx (El s u) (El s v))
compare-types ctx s u v = do
  tu ← checkType ctx u (sortType s)
  tv ← checkType ctx v (sortType s)
  typed tu tv <$> compare-heads ctx u v

@0 compare-terms : (ctx : Context α) (a : Type α) (u v : Term α)
  → TCM (TermEq ctx a u v)
compare-terms ctx a u v = do
  ta ← checkType ctx (unType a) (sortType (typeSort a))
  tu ← checkType ctx u a
  tv ← checkType ctx v a
  ifDec ((isPropSort (typeSort a) == True) ⟨ isEquality (isPropSort (typeSort a)) True ⟩)
    (λ where {{p}} → return (proofs ta tu tv p))
    (terms ta tu tv <$> compare-heads ctx u v)

-- Replay the substitution-safe part of the production converter. This
-- includes binder renaming and max-plus level arithmetic. Neutral spines
-- can only enter through a successful independent comparison.
private
  @0 pureTC : ∀ {A : Set} → A → TCM A
  pureTC a = return a

  @0 level : ∀ {i} → Γ ⊢ u +[ i ]≤ˡ v → TCM (∀ {@0 β} {σ : _ ⇒ β} {Δ : Context β}
    → CtxSubst σ Γ Δ → Δ ⊢ substTerm σ u +[ i ]≤ˡ substTerm σ v)
  level LLRefl = pureTC (λ _ → LLRefl)
  level LLZero = pureTC (λ _ → LLZero)
  level (LLSucL p) = do h ← level p; pureTC (λ {@0 β} {σ} {Δ} cs → LLSucL (h cs))
  level (LLSucR p) = do h ← level p; pureTC (λ {@0 β} {σ} {Δ} cs → LLSucR (h cs))
  level (LLSucBoth p) = do h ← level p; pureTC (λ {@0 β} {σ} {Δ} cs → LLSucBoth (h cs))
  level (LLMaxL p q) = do h ← level p; k ← level q; pureTC (λ {@0 β} {σ} {Δ} cs → LLMaxL (h cs) (k cs))
  level (LLMaxR1 p) = do h ← level p; pureTC (λ {@0 β} {σ} {Δ} cs → LLMaxR1 (h cs))
  level (LLMaxR2 p) = do h ← level p; pureTC (λ {@0 β} {σ} {Δ} cs → LLMaxR2 (h cs))
  level (LLRedL {u' = w} r p) with canonical w
  ... | Nothing = tcError "Unstable level reduct"
  ... | Just t = do h ← level p; pureTC (λ {@0 β} {σ} {Δ} cs → LLRedL (ReducesTo-subst-whnf cs r t) (h cs))
  level (LLRedR {v' = w} r p) with canonical w
  ... | Nothing = tcError "Unstable level reduct"
  ... | Just t = do h ← level p; pureTC (λ {@0 β} {σ} {Δ} cs → LLRedR (ReducesTo-subst-whnf cs r t) (h cs))
  level (LLNeu _) = tcError "Neutral level comparison"

  @0 sorts : ∀ {s t} → Γ ⊢ s ≅ˢ t → TCM (∀ {@0 β} {σ : _ ⇒ β} {Δ : Context β}
    → CtxSubst σ Γ Δ → Δ ⊢ substSort σ s ≅ˢ substSort σ t)
  sorts CSortRefl = pureTC (λ _ → CSortRefl)
  sorts (CSortTyp p q) = do h ← level p; k ← level q; pureTC (λ {@0 β} {σ} {Δ} cs → CSortTyp (h cs) (k cs))
  sorts (CSortProp p q) = do h ← level p; k ← level q; pureTC (λ {@0 β} {σ} {Δ} cs → CSortProp (h cs) (k cs))
  sorts (CSortSSet p q) = do h ← level p; k ← level q; pureTC (λ {@0 β} {σ} {Δ} cs → CSortSSet (h cs) (k cs))
  sorts (CSortInf m n eq) = pureTC (λ _ → CSortInf m n eq)
  sorts (CSortPropInf m n eq) = pureTC (λ _ → CSortPropInf m n eq)
  sorts (CSortSSetInf m n eq) = pureTC (λ _ → CSortSSetInf m n eq)

@0 replay-cast : Γ ⊢ a ≅ᵀ b → TCM (CastStable Γ a b)
@0 replay-head : Γ ⊢ u ≅ᵀᵐ v → TCM (∀ {@0 β} {σ : _ ⇒ β} {Δ : Context β}
  → CtxSubst σ Γ Δ → Δ ⊢ substTerm σ u ≅ᵀᵐ substTerm σ v)
replay-cast CTypeRefl = pureTC (λ _ → CTypeRefl)
replay-cast (CType p q) = do
  h ← sorts p
  k ← replay-head q
  pureTC (λ {@0 β} {σ} {Δ} cs → CType (h cs) (k cs))

replay-head CTRefl = pureTC (λ _ → CTRefl)
replay-head (CTRedL {u' = w} r p) with canonical w
... | Nothing = tcError "Unstable left reduct"
... | Just t = do h ← replay-head p; pureTC (λ {@0 β} {σ} {Δ} cs → CTRedL (ReducesTo-subst-whnf cs r t) (h cs))
replay-head (CTRedR {v' = w} r p) with canonical w
... | Nothing = tcError "Unstable right reduct"
... | Just t = do h ← replay-head p; pureTC (λ {@0 β} {σ} {Δ} cs → CTRedR (ReducesTo-subst-whnf cs r t) (h cs))
replay-head {Γ = Γ} {u = TPi _ x a _} {v = TPi _ _ _ b'} (CTPi p q) = do
  h ← replay-cast p
  k ← replay-cast q
  pureTC λ {@0 β} {σ} {Δ} cs →
    CTPi (h cs) (transport (λ ty → _ ⊢ _ ≅ᵀ ty)
      (renameTop-substitution {x = x} σ (singScope Γ) (singScope Δ) b')
      (k (ctxSubst-keep-extend {x = x} cs a)))
replay-head (CTSort p) = do h ← sorts p; pureTC (λ {@0 β} {σ} {Δ} cs → CTSort (h cs))
replay-head {Γ = Γ} {u} {v} _ = do
  j ← compare-heads Γ u v
  pureTC (λ {@0 β} {σ} {Δ} cs → raw (substitute cs j))
  where
    @0 raw : ∀ {@0 α} {ctx : Context α} {l r} → Join ctx l r → ctx ⊢ l ≅ᵀᵐ r
    raw same = CTRefl
    raw (common p q _) = CTRedL p (CTRedR q CTRefl)

-- Staying inside the typed relation also requires substituting the
-- endpoint derivations. The direct fragment carries local cast evidence.
@0 direct-types : TypeEq Γ a b → Set
direct-types (typed tu tv _) = SubstDirectTy tu × SubstDirectTy tv

@0 direct-terms : TermEq Γ a u v → Set
direct-terms (terms ta tu tv _) = SubstDirectTy ta × (SubstDirectTy tu × SubstDirectTy tv)
direct-terms (proofs ta tu tv _) = SubstDirectTy ta × (SubstDirectTy tu × SubstDirectTy tv)

private
  @0 push-kind : ∀ {σ : α ⇒ β} {Γ : Context α} {Δ : Context β} {s u}
    → CtxSubst σ Γ Δ → (t : Γ ⊢ u ∶ sortType s) → SubstDirectTy t
    → Δ ⊢ substTerm σ u ∶ sortType (substSort σ s)
  push-kind {σ = σ} {Δ = Δ} {s} {u} cs t h =
    transport (λ a → Δ ⊢ substTerm σ u ∶ a) (subst-sortType σ s) (TyTerm-subst cs t h)

@0 substitute-types : ∀ {σ : α ⇒ β} {Γ : Context α} {Δ : Context β} {a b}
  → CtxSubst σ Γ Δ → (p : TypeEq Γ a b) → direct-types p
  → TypeEq Δ (substType σ a) (substType σ b)
substitute-types cs (typed tu tv j) (du , dv) =
  typed (push-kind cs tu du) (push-kind cs tv dv) (substitute cs j)

@0 substitute-terms : ∀ {σ : α ⇒ β} {Γ : Context α} {Δ : Context β} {a u v}
  → CtxSubst σ Γ Δ → (p : TermEq Γ a u v) → direct-terms p
  → TermEq Δ (substType σ a) (substTerm σ u) (substTerm σ v)
substitute-terms {a = El s _} cs (terms ta tu tv j) (da , du , dv) =
  terms (push-kind cs ta da) (TyTerm-subst cs tu du) (TyTerm-subst cs tv dv) (substitute cs j)
substitute-terms {σ = σ} {a = El s _} cs (proofs ta tu tv p) (da , du , dv) =
  proofs (push-kind cs ta da) (TyTerm-subst cs tu du) (TyTerm-subst cs tv dv)
    (trans (substSort-preserves-prop σ s) p)
