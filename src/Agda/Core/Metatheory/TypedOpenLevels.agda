{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Metatheory.ErasedCorrectness using (inBindCase-there)
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Metatheory.LevelTermination using
  (Kind; lvl; arrow; Local; nil; push; Lookup; here; there; Program; Ground; global; constant; LocalTerm; base; up;
   maximum; ann; ref; var; lam; app; let-in)
open import Agda.Core.Metatheory.TypedLevelEvaluation using (context; Supported; extract; no-global)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using
  (substTerm-id; substTerm-ext; substTerm-comp; lookupSubst-cons-there-c)
open import Agda.Core.Metatheory.CoreSubjectReduction using
  (ReducesTo-refl-Lam; ReducesTo-refl-LZero; ReducesTo-refl-LSuc; ReducesTo-refl-LMax)
open import Agda.Core.Metatheory.ReductionReplay using
  (Connected; structural; eliminate)
open import Agda.Core.Metatheory.ResumedConversion using (link; annL; same)
open import Agda.Core.Metatheory.ContextualConversion using (instantiate; beta; zeta)
open import Agda.Core.Metatheory.SubstitutionCongruence using (consume-agree)
open import Agda.Core.Metatheory.LambdaTransport using (finish)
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

-- Retain lambda exposure for frame recovery as well as the action
-- of the function on every future interpreted argument.
module In {@0 δ : Scope Name} (@0 Δ : Context δ) where
  private variable
    @0 f g : Term δ
    @0 ρ : α ⇒ δ
    @0 L : Local α

  @0 Lambda : Term δ → Set
  Lambda t = Σ0[ x ∈ Name ] Σ[ b ∈ Term (δ ▸ x) ] ReducesTo Δ t (TLam x b)

  @0 Red : Kind → Term δ → Set
  Red lvl t = Σ[ n ∈ Term δ ] T.Tree Δ t n
  Red (arrow A B) t = Lambda t × (∀ {w} → Red A w → Red B (TApp t w))

  @0 expand : Connected Δ f g → Red A g → Red A f
  expand {A = lvl} p (n , a) = n , T.map-run (finish p) a
  expand {A = arrow A B} p ((⟨ x ⟩ (b , r)) , h) =
    (⟨ x ⟩ (b , finish p r)) , λ {w} a → expand {A = B} (eliminate (FApp w ∷ []) p) (h a)

  @0 Env : Local α → (α ⇒ δ) → Set
  Env L ρ = ∀ {i A} → Lookup L i A → Red A (lookupSubst ρ (proj₁ i) (proj₂ i))

  @0 body : ∀ {@0 x} (σ : α ⇒ δ) (w : Term δ) (b : Term (α ▸ x)) →
    instantiate Δ w (substTerm (liftBindSubst {x = x} {y = x} σ) b) ≡ substTerm (σ ▹ x ↦ w) b
  body {x = x} σ w b = trans (substTerm-comp (liftBindSubst σ) (idSubst (singScope Δ) ▹ x ↦ w) b)
    (substTerm-ext (consume-agree σ Δ w) b)

  -- A requirement records what a free occurrence must supply. Crossing
  -- a binder discharges its own variable and preserves older obligations.
  @0 Policy : Local α → Set₁
  Policy L = ∀ {i A} → Lookup L i A → Set

  @0 lift : ∀ {@0 x} → Policy L → Policy (push {x = x} L A)
  lift P here = ⊤
  lift P (there j) = P j

  @0 Partial : (L : Local α) → Policy L → (α ⇒ δ) → Set
  Partial L P ρ = ∀ {i A} (j : Lookup L i A) → P j → Red A (lookupSubst ρ (proj₁ i) (proj₂ i))

  opaque
    unfolding ScopeThings RScope extScope subExtScope
    @0 extend : ∀ {@0 x} → Env L ρ → Red A f → Env (push {x = x} L A) (ρ ▹ x ↦ f)
    extend h a here = a
    extend {ρ = ρ} {f = f} h a {A = K} (there {i = ⟨ z ⟩ p} j) =
      transport (Red K) (sym (lookupSubst-cons-there-c ρ f z p)) (h j)

    @0 extend-partial : ∀ {@0 x} {P : Policy L} → Partial L P ρ → Red A f →
      Partial (push {x = x} L A) (lift P) (ρ ▹ x ↦ f)
    extend-partial h a here _ = a
    extend-partial {ρ = ρ} {f = f} h a {A = K} (there {i = ⟨ z ⟩ p} j) r =
      transport (Red K) (sym (lookupSubst-cons-there-c ρ f z p)) (h j r)

  module Indexed (selected : NameIn (Globals.defScope globals) → Kind → Set)
    (@0 resolve : ∀ f K → selected f K → Red K (TDef f)) where
    @0 Needs : Policy L → Program selected L u A → Set
    Needs P base = ⊤
    Needs P (up a) = Needs P a
    Needs P (maximum a b) = Needs P a × Needs P b
    Needs P (global i) = ⊤
    Needs P (ann a) = Needs P a
    Needs P (var j) = P j
    Needs P (lam d) = Needs (lift P) d
    Needs P (app a b) = Needs P a × Needs P b
    Needs P (let-in a b) = Needs P a × Needs (lift P) b

    -- Share the traversal between total environments and partial lookup.
    module Collect (F : Set → Set) (unit : ∀ {X} → X → F X)
      (pair : ∀ {X Y} → F X → F Y → F (X × Y)) where
      @0 under : ∀ {@0 x} (P : Policy L) → (∀ {i K} (j : Lookup L i K) → F (P j)) →
        ∀ {i K} (j : Lookup (push {x = x} L A) i K) → F (lift P j)
      under P get here = unit tt
      under P get (there j) = get j

      @0 collect : (P : Policy L) → (∀ {i A} (j : Lookup L i A) → F (P j)) →
        (d : Program selected L u A) → F (Needs P d)
      collect P get base = unit tt
      collect P get (up a) = collect P get a
      collect P get (maximum a b) = pair (collect P get a) (collect P get b)
      collect P get (global i) = unit tt
      collect P get (ann a) = collect P get a
      collect P get (var j) = get j
      collect P get (lam d) = collect (lift P) (under P get) d
      collect P get (app a b) = pair (collect P get a) (collect P get b)
      collect P get (let-in a b) = pair (collect P get a)
        (collect (lift P) (under P get) b)

    open Collect Maybe Just (λ a b → _,_ <$> a <*> b) public renaming (collect to ask; under to ask-under)
    open Collect (λ X → X) (λ x → x) _,_ using () renaming (collect to covered)

    @0 run : (P : Policy L) → (d : Program selected L u A) → Needs P d →
      Partial L P ρ → Red A (substTerm ρ u)
    run P base _ h = _ , T.base ReducesTo-refl-LZero
    run P (up a) r h = _ , T.rise ReducesTo-refl-LSuc (snd (run P a r h))
    run P (maximum a b) (r , s) h = _ , T.join ReducesTo-refl-LMax
      (snd (run P a r h)) (snd (run P b s h))
    run P (global i) _ h = resolve _ _ i
    run P (var j) r h = h j r
    run {A = A} P (ann d) r h = expand {A = A} (structural (link (annL same))) (run P d r h)
    run {A = arrow A B} {ρ} P (lam {x = x} {b = b} d) r h =
      (⟨ x ⟩ (_ , ReducesTo-refl-Lam)) , λ {w} a →
      expand {A = B} (beta Δ w (substTerm (liftBindSubst ρ) b))
        (transport (Red B) (sym (body ρ w b))
          (run {ρ = ρ ▹ x ↦ w} (lift P) d r (extend-partial {ρ = ρ} {P = P} h a)))
    run P (app a b) (r , s) h = snd (run P a r h) (run P b s h)
    run {A = B} {ρ} P (let-in {x = x} {a = a} {b} l r) (s , t) h =
      let w = substTerm ρ a in expand {A = B} (zeta Δ w (substTerm (liftBindSubst ρ) b))
        (transport (Red B) (sym (body ρ w b))
          (run {ρ = ρ ▹ x ↦ w} (lift P) r t (extend-partial {ρ = ρ} {P = P} h (run P l s h))))

    -- Resolve only the free occurrences of this program. This works
    -- both for a substitution and for identity lookup in a mixed context.
    @0 attempt : (∀ {i K} → Lookup L i K →
      Maybe (Red K (lookupSubst ρ (proj₁ i) (proj₂ i)))) →
      Program selected L u A → Maybe (Red A (substTerm ρ u))
    attempt {L = L} {ρ = ρ} obtain d = do
      requirements ← ask P obtain d
      Just (run {ρ = ρ} P d requirements (λ _ v → v))
      where
      @0 P : Policy L
      P {i} {K} _ = Red K (lookupSubst ρ (proj₁ i) (proj₂ i))

    @0 fundamental : Program selected L u A → Env L ρ → Red A (substTerm ρ u)
    fundamental d h = run (λ _ → ⊤) d (covered (λ _ → ⊤) (λ _ → tt) d) (λ j _ → h j)

  module Interpret (selected : NameIn (Globals.defScope globals) → Set)
    (@0 resolve : ∀ f → selected f → Red lvl (TDef f)) where
    private
      @0 ground : ∀ f K → Ground selected f K → Red K (TDef f)
      ground f _ (constant i) = resolve f i
    open Indexed (Ground selected) ground public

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

@0 Application : Context α → Term α → Term α → Set
Application Γ f u = In.Lambda Γ f × In.Red Γ lvl (TApp f u)

module From (@0 Δ : Context α) (selected : NameIn (Globals.defScope globals) → Set)
  (@0 resolve : ∀ f → selected f → In.Red Δ lvl (TDef f)) where
  @0 run : ∀ {t A} → Levels Δ → LocalTerm selected (context Δ) t A → In.Red Δ A t
  run {t} {A} h p = transport (In.Red Δ A) (substTerm-id (singScope Δ) t)
    (In.Interpret.fundamental Δ selected resolve {ρ = idSubst (singScope Δ)} p
      (identity-env {Γ = Δ} h))

  @0 substituted : ∀ {@0 β} {L : Local β} {σ : β ⇒ α} {f u} →
    In.Env Δ L σ → LocalTerm selected L (TApp f u) lvl →
    Application Δ (substTerm σ f) (substTerm σ u)
  substituted {σ = σ} h (app p q) =
    let r , k = In.Interpret.fundamental Δ selected resolve {ρ = σ} p h
    in r , k (In.Interpret.fundamental Δ selected resolve {ρ = σ} q h)

  @0 call : ∀ {f u} → Levels Δ → LocalTerm selected (context Δ) (TApp f u) lvl →
    Application Δ f u
  call h (app p q) = let r , k = run h p in r , k (run h q)

@0 evaluate : Levels Γ → (d : Γ ⊢ u ∶ levelType) → Supported d → In.Red Γ lvl u
evaluate {Γ = Γ} h d a = From.run Γ no-global (λ _ ()) h (extract d a)

@0 application : ∀ {f} → Levels Γ → (d : Γ ⊢ TApp f u ∶ levelType) →
  Supported d → Application Γ f u
application {Γ = Γ} h d a = From.call Γ no-global (λ _ ()) h (extract d a)

@0 decide : (rs : Singleton sig) → Levels Γ →
  (d : Γ ⊢ u ∶ levelType) (e : Γ ⊢ v ∶ levelType) → Supported d → Supported e →
  Either (EventuallyOkGen rs (λ i → convertTermCheck {{fl = i}} Γ u v levelType))
    (Γ ⊢ u ≅ v ∶ levelType → ⊥)
decide rs h d e a b = T.decide rs (snd (evaluate h d a)) (snd (evaluate h e b))
