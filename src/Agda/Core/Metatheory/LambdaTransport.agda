{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.Metatheory.CoreSyntaxAlgebra
  using (substTerm-id; substTerm-comp; substTerm-ext)
open import Agda.Core.Metatheory.ReductionSubst
  using (Equations; equations; IsStableWHNF; isStableWHNF-stuck; isStableWHNF-subst)
open import Agda.Core.Metatheory.IntrinsicLets using (bind-law)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (ReducesTo-stuck-refl)
open import Agda.Core.Metatheory.StableConversion using (Join; canonical)
open import Agda.Core.Metatheory.ContextualConversion using (beta)
open import Agda.Core.Metatheory.ReductionReplay
  using (edge; Connected; chain; reverse-edge; eliminate; image; transfer)
import Agda.Core.Metatheory.SubstitutionCongruence as C
open import Agda.Core.Metatheory.NeutralReduction using (neutral; neutral-left)
open import Agda.Core.Metatheory.ReverseDomain using (unit-law)

module Agda.Core.Metatheory.LambdaTransport
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 α β : Scope Name
  @0 Γ : Context α
  @0 Δ : Context β
  @0 u v w : Term α
  @0 x : Name

@0 finish : Connected Γ u v → ReducesTo Γ v w → ReducesTo Γ u w
finish {Γ = Γ} {u} {v} {w} p q =
  let r = singScope Γ
  in transport (λ z → ReducesTo Γ z w) (substTerm-id r u)
    (snd (transfer p) (equations (unit-law Γ))
      (transport (λ z → ReducesTo Γ z w) (sym (substTerm-id r v)) q))

-- Compare the answers, which can retain different suspended arguments.
data Answers (Γ : Context α) (R : Term α → Term α → Set) (u v : Term α) : Set where
  pair : ∀ {l r} → ReducesTo Γ u l → ReducesTo Γ v r → R l r → Answers Γ R u v

@0 heads : Answers Γ (λ l r → Γ ⊢ l ≅ᵀᵐ r) u v → Γ ⊢ u ≅ᵀᵐ v
heads (pair l r p) = CTRedL l (CTRedR r p)

@0 terms : ∀ {a} → Answers Γ (λ l r → Γ ⊢ l ≅ r ∶ a) u v → Γ ⊢ u ≅ v ∶ a
terms (pair l r p) = CRedL l (CRedR r p)

@0 expand : ∀ {l r R} → Connected Γ u l → Connected Γ v r →
  Answers Γ R l r → Answers Γ R u v
expand p q (pair l r h) = pair (finish p l) (finish q r) h

-- The body proof is in the open context. It may stop at any intermediate
-- expression, including a variable which resumes evaluation after capture.
@0 call : ∀ {σ : α ⇒ β} {Γ Δ f} {a : Type α} {b t : Term (α ▸ x)} →
  Equations σ Γ Δ → Connected Δ f (substTerm σ (TLam x b)) →
  Connected (Γ , x ∶ a) b t → (arg : Term β) →
  Connected Δ (TApp f arg) (substTerm (σ ▹ x ↦ arg) t)
call {x = x} {σ = σ} {Γ} {Δ} {a = a} {b} (equations h) fn body arg =
  chain (eliminate (FApp arg ∷ []) fn)
    (chain contracted (image (equations (bind-law {x = x} {σ} {Γ} {Δ} a arg h)) body))
  where
  @0 contracted : Connected Δ (TApp (substTerm σ (TLam x b)) arg) (substTerm (σ ▹ x ↦ arg) b)
  contracted = transport (Connected Δ (TApp (substTerm σ (TLam x b)) arg))
    (trans (substTerm-comp (liftBindSubst σ) (idSubst (singScope Δ) ▹ x ↦ arg) b)
      (substTerm-ext (C.consume-agree σ Δ arg) b))
    (beta Δ arg (substTerm (liftBindSubst σ) b))

@0 fixed : IsStableWHNF u → ReducesTo Γ u u
fixed {u = u} p = ReducesTo-stuck-refl (λ r → isStableWHNF-stuck _ r {EnvNil} {u} p)

@0 values : ∀ {R : Term α → Term α → Set} {Γ : Context α} {u v} →
  IsStableWHNF u → IsStableWHNF v → R u v → Answers Γ R u v
values p q h = pair (fixed p) (fixed q) h

@0 inspect : ∀ {a} → Γ ⊢ u ≅ v ∶ a → Maybe (Answers Γ (λ l r → Γ ⊢ l ≅ r ∶ a) u v)
inspect (CRedL r p) = do
  pair l k h ← inspect p
  Just (pair (finish (edge r) l) k h)
inspect (CRedR r p) = do
  pair l k h ← inspect p
  Just (pair l (finish (edge r) k) h)
inspect (CNeu n) = Just (pair (neutral-left n) (neutral n) (CNeu n))
inspect (CTypeTerm (CTNeu n)) = Just (pair (neutral-left n) (neutral n) (CTypeTerm (CTNeu n)))
inspect {u = u} {v} p = do
  l ← canonical u
  r ← canonical v
  Just (values l r p)

-- Both functions may compute before exposing a lambda. The same open
-- simplification is shared even if their captured environments differ.
module Calls {@0 α β : Scope Name} {@0 x : Name} {@0 Γ : Context α} {@0 Δ : Context β}
  {@0 σ τ : α ⇒ β} {@0 f g : Term β} {@0 a : Type α} {@0 b : Term (α ▸ x)}
  (@0 left : Equations σ Γ Δ) (@0 right : Equations τ Γ Δ)
  (@0 lf : Connected Δ f (substTerm σ (TLam x b)))
  (@0 rg : Connected Δ g (substTerm τ (TLam x b))) where

  @0 lift-answers : ∀ {u v t R} → Connected (Γ , x ∶ a) b t →
    Answers Δ R (substTerm (σ ▹ x ↦ u) t) (substTerm (τ ▹ x ↦ v) t) →
    Answers Δ R (TApp f u) (TApp g v)
  lift-answers {u} {v} p = expand (call left lf p u) (call right rg p v)

  opaque
    unfolding ScopeThings
    @0 returns : ∀ {u v R} → Connected (Γ , x ∶ a) b (TVar (⟨ x ⟩ inHere)) →
      Answers Δ R u v → Answers Δ R (TApp f u) (TApp g v)
    returns p = lift-answers p

    @0 argument : ∀ {u v d} → Connected (Γ , x ∶ a) b (TVar (⟨ x ⟩ inHere)) →
      Δ ⊢ u ≅ v ∶ d → Maybe (Δ ⊢ TApp f u ≅ TApp g v ∶ d)
    argument p q = do
      h ← inspect q
      Just (terms (returns p h))

    @0 connected : ∀ {u v} → Connected (Γ , x ∶ a) b (TVar (⟨ x ⟩ inHere)) →
      Connected Δ u v → Connected Δ (TApp f u) (TApp g v)
    connected {u} {v} p h =
      chain (call left lf p u) (chain h (reverse-edge (call right rg p v)))

  @0 family : ∀ {u v t} → Connected (Γ , x ∶ a) b t →
    IsStableWHNF t → C.Head t → C.Related Δ σ τ → Join Δ u v →
    Δ ⊢ TApp f u ≅ᵀᵐ TApp g v
  family {u} {v} {t} p ready h rel j =
    heads (lift-answers p (values (isStableWHNF-subst (σ ▹ x ↦ u) t ready)
      (isStableWHNF-subst (τ ▹ x ↦ v) t ready) (C.congruent h (C.extend rel j))))

  @0 data-result : ∀ {u v k} {d : NameData} (c : NameDataCon d)
    {ps ix} {us : TermS (α ▸ x) (dataFieldScope c)} →
    Connected (Γ , x ∶ a) b (TDataCon {d = d} c us) →
    Δ ⊢ˢ substTermS (σ ▹ x ↦ u) us ⇔ substTermS (τ ▹ x ↦ v) us ∶ instConIndTel (sigCons sig d c) ps →
    Δ ⊢ TApp f u ≅ TApp g v ∶ El k (TData d ps ix)
  data-result c p h = terms (lift-answers p (values tt tt (CDataCon c h)))

  @0 record-result : ∀ {u v k} (rn : NameRec)
    {ps} {us : TermS (α ▸ x) (recFieldScope rn)} →
    Connected (Γ , x ∶ a) b (TRecCon rn us) →
    Δ ⊢ˢ substTermS (σ ▹ x ↦ u) us ⇔ substTermS (τ ▹ x ↦ v) us ∶ instRecConArgTel (sigRecs sig rn) ps →
    Δ ⊢ TApp f u ≅ TApp g v ∶ El k (TRec rn ps)
  record-result rn p h = terms (lift-answers p (values tt tt (CRecCon rn h)))
