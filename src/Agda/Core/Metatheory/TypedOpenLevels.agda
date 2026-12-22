{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Metatheory.ErasedCorrectness using (inBindCase-there)
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Metatheory.LevelTermination using
  (Kind; lvl; arrow; Local; nil; push; Lookup; here; there; LocalTerm; base; up;
   maximum; ann; ref; var; lam; app; let-in)
open import Agda.Core.Metatheory.TypedLevelEvaluation using (context; Supported; extract; no-global)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using
  (substTerm-id; substTerm-ext; substTerm-comp; lookupSubst-cons-there-c)
open import Agda.Core.Metatheory.CoreSubjectReduction using
  (ReducesTo-refl-LZero; ReducesTo-refl-LSuc; ReducesTo-refl-LMax)
open import Agda.Core.Metatheory.ReductionReplay using
  (Connected; transfer; structural; eliminate)
open import Agda.Core.Metatheory.ResumedConversion using (link; annL; same)
open import Agda.Core.Metatheory.ContextualConversion using (instantiate; beta; zeta)
open import Agda.Core.Metatheory.SubstitutionCongruence using (consume-agree)
open import Agda.Core.Metatheory.ReductionSubst using (equations)
open import Agda.Core.Metatheory.ReverseDomain using (unit-law)
open import Agda.Core.Metatheory.NeutralReduction using (neutral)
open import Agda.Core.Metatheory.CheckerCompleteness using (EventuallyOkGen)
open import Agda.Core.Checkers.Converter using (convertTermCheck)
import Agda.Core.Metatheory.LevelTree as T

module Agda.Core.Metatheory.TypedOpenLevels
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β : Scope Name
  @0 Γ : Context α
  @0 u v : Term α
  @0 A B : Kind

-- Function values are observed only through applications. Contextual
-- replay lets one proof of expansion cover every future argument.
module In {@0 δ : Scope Name} (@0 Δ : Context δ) where
  private variable
    @0 f g : Term δ
    @0 ρ : α ⇒ δ
    @0 L : Local α

  @0 Red : Kind → Term δ → Set
  Red lvl t = Σ[ n ∈ Term δ ] T.Tree Δ t n
  Red (arrow A B) t = ∀ {w} → Red A w → Red B (TApp t w)

  @0 expand : Connected Δ f g → Red A g → Red A f
  expand {f = f} {g} {lvl} p (n , a) = n , T.map-run replay a
    where
    r = singScope Δ
    @0 replay : ∀ {w} → ReducesTo Δ g w → ReducesTo Δ f w
    replay {w} h = transport (λ t → ReducesTo Δ t w) (substTerm-id r f)
      (snd (transfer p) (equations (unit-law Δ))
        (transport (λ t → ReducesTo Δ t w) (sym (substTerm-id r g)) h))
  expand {A = arrow A B} p h {w} a = expand {A = B} (eliminate (FApp w ∷ []) p) (h a)

  @0 Env : Local α → (α ⇒ δ) → Set
  Env L ρ = ∀ {i A} → Lookup L i A → Red A (lookupSubst ρ (proj₁ i) (proj₂ i))

  opaque
    unfolding ScopeThings RScope extScope subExtScope
    @0 extend : ∀ {@0 x} → Env L ρ → Red A f → Env (push {x = x} L A) (ρ ▹ x ↦ f)
    extend h a here = a
    extend {ρ = ρ} {f = f} h a {A = K} (there {i = ⟨ z ⟩ p} j) =
      transport (Red K) (sym (lookupSubst-cons-there-c ρ f z p)) (h j)

  @0 body : ∀ {@0 x} (σ : α ⇒ δ) (w : Term δ) (b : Term (α ▸ x)) →
    instantiate Δ w (substTerm (liftBindSubst {x = x} {y = x} σ) b) ≡ substTerm (σ ▹ x ↦ w) b
  body {x = x} σ w b = trans (substTerm-comp (liftBindSubst σ) (idSubst (singScope Δ) ▹ x ↦ w) b)
    (substTerm-ext (consume-agree σ Δ w) b)

  module Interpret (selected : NameIn (Globals.defScope globals) → Set)
    (@0 resolve : ∀ f → selected f → Red lvl (TDef f)) where
    @0 fundamental : LocalTerm selected L u A → Env L ρ → Red A (substTerm ρ u)
    fundamental base h = _ , T.base ReducesTo-refl-LZero
    fundamental (up a) h = _ , T.rise ReducesTo-refl-LSuc (snd (fundamental a h))
    fundamental (maximum a b) h = _ , T.join ReducesTo-refl-LMax
      (snd (fundamental a h)) (snd (fundamental b h))
    fundamental (ref i) h = resolve _ i
    fundamental (var j) h = h j
    fundamental {A = A} (ann d) h = expand {A = A} (structural (link (annL same))) (fundamental d h)
    fundamental {A = arrow A B} {ρ} (lam {x = x} {b = b} d) h {w} a =
      expand {A = B} (beta Δ w (substTerm (liftBindSubst ρ) b))
        (transport (Red B) (sym (body ρ w b)) (fundamental {ρ = ρ ▹ x ↦ w} d (extend {ρ = ρ} h a)))
    fundamental (app a b) h = fundamental a h (fundamental b h)
    fundamental {A = B} {ρ} (let-in {x = x} {a = a} {b} l r) h =
      let w = substTerm ρ a in expand {A = B} (zeta Δ w (substTerm (liftBindSubst ρ) b))
        (transport (Red B) (sym (body ρ w b))
          (fundamental {ρ = ρ ▹ x ↦ w} r (extend {ρ = ρ} h (fundamental l h))))

  open Interpret no-global (λ _ ()) public

@0 Levels : Context α → Set
Levels CtxEmpty = ⊤
Levels (CtxExtend Γ _ a) = (a ≡ levelType) × Levels Γ
Levels (CtxLet _ _ _ _) = ⊥

opaque
  unfolding ScopeThings RScope extScope subExtScope
  @0 slot : ∀ {i} → Levels Γ → Lookup (context Γ) i A →
    (A ≡ lvl) × (lookupLet Γ (proj₂ i) ≡ Nothing)
  slot {Γ = CtxEmpty} _ ()
  slot {Γ = CtxExtend Γ x _} (refl , h) here = refl , refl
  slot {Γ = CtxExtend Γ x _} (refl , h) (there {i = ⟨ w ⟩ k} j) =
    let p , e = slot {Γ = Γ} h j
        wk = weakenTerm (subBindDrop {y = x} subRefl)
    in p , trans (inBindCase-there {y = x} k (λ q → wk <$> lookupLet Γ q) (λ _ → Nothing))
      (cong (λ (m : Maybe (Term _)) → wk <$> m) e)
  slot {Γ = CtxLet _ _ _ _} ()

@0 identity-env : Levels Γ → In.Env Γ (context Γ) (idSubst (singScope Γ))
identity-env {Γ = Γ} h {i} j with slot {Γ = Γ} h j
... | refl , no = transport (In.Red Γ lvl) (sym (substTerm-id (singScope Γ) (TVar i)))
  (_ , T.atom (neutral (CNVar no)) no)

@0 evaluate : Levels Γ → (d : Γ ⊢ u ∶ levelType) → Supported d → In.Red Γ lvl u
evaluate {Γ = Γ} {u} h d a = transport (In.Red Γ lvl) (substTerm-id (singScope Γ) u)
  (In.fundamental Γ {ρ = idSubst (singScope Γ)} (extract d a) (identity-env {Γ = Γ} h))

@0 decide : (rs : Singleton sig) → Levels Γ →
  (d : Γ ⊢ u ∶ levelType) (e : Γ ⊢ v ∶ levelType) → Supported d → Supported e →
  Either (EventuallyOkGen rs (λ i → convertTermCheck {{fl = i}} Γ u v levelType))
    (Γ ⊢ u ≅ v ∶ levelType → ⊥)
decide rs h d e a b = T.decide rs (snd (evaluate h d a)) (snd (evaluate h e b))
