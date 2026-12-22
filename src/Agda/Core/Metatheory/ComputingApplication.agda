{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.Converter using (reduceTo; synEqTerm; convertTermCheck)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (substTerm-id)
open import Agda.Core.Metatheory.ReductionSubst using (Equations; equations)
open import Agda.Core.Metatheory.ReductionReplay using (Connected; edge; chain; prefix; eliminate)
open import Agda.Core.Metatheory.StackReplay using (enter; append-path)
open import Agda.Core.Metatheory.ResumedConversion using (next; done)
open import Agda.Core.Metatheory.CoreSubjectReduction using (substFrame)
open import Agda.Core.Metatheory.ReverseDomain using (unit-law)
open import Agda.Core.Metatheory.DependentTransport using (same-type)
open import Agda.Core.Metatheory.StableConversion using (same-head)
import Agda.Core.Metatheory.LambdaTransport as L
import Agda.Core.Metatheory.NeutralTransport as N

module Agda.Core.Metatheory.ComputingApplication
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β : Scope Name
  @0 Γ : Context α
  @0 f g u v : Term α
  @0 a : Type α

-- Only the instantiated remainders are run independently. The converter
-- compares their answers at the original substituted result type.
@0 residual : (Γ : Context α) (l r : Term α) (d : Type α) →
  TCM (L.Answers Γ (λ p q → Γ ⊢ p ≅ q ∶ d) l r)
residual Γ l r d = do
  p ⟨ i ⟩ ← reduceTo Γ l
  q ⟨ j ⟩ ← reduceTo Γ r
  (I {{fl}}) ← tcmFuel
  h ← convertTermCheck {{fl = fl}} Γ p q d
  return (L.pair {R = λ p q → Γ ⊢ p ≅ q ∶ d} i j h)

-- A successful machine step under a frame exposes the exact remainder.
-- This also covers a branch or projection that retains an environment.
@0 select : (Γ : Context α) (u : Term α) (k : Frame α) (v : Term α) →
  ReducesTo Γ u v → (t : Maybe (State α)) →
  step Γ (sing sig) (MkState EnvNil v (k ∷ [])) ≡ t →
  TCM (Σ[ w ∈ Term α ] Connected Γ (unFrame k u) w)
select Γ u k v h Nothing _ = tcError "Elimination did not compute"
select Γ u k v h (Just t) e = return (unState (singScope Γ) t ,
  chain (eliminate (k ∷ []) (edge h))
    (prefix {t = t} (append-path (enter v (k ∷ [])) (next e done))))

@0 fire : (Γ : Context α) (u : Term α) (k : Frame α) →
  TCM (Σ[ w ∈ Term α ] Connected Γ (unFrame k u) w)
fire Γ u k = do
  v ⟨ h ⟩ ← reduceTo Γ u
  select Γ u k v h _ refl

@0 frames : (Γ : Context α) (u v : Term α) (k l : Frame α) (a : Type α) →
  TCM (Γ ⊢ unFrame k u ≅ unFrame l v ∶ a)
frames Γ u v k l a = do
  p , h ← fire Γ u k
  q , j ← fire Γ v l
  cert ← residual Γ p q a
  return (L.terms (L.expand h j cert))

-- Inspect the body under its binder, before either argument is installed.
@0 compute : ∀ {t} → ReducesTo Γ f t → TCM (Γ ⊢ u ≅ v ∶ a) → (d : Type _) →
  TCM (Γ ⊢ TApp f u ≅ TApp f v ∶ d)
compute {Γ = Γ} {f} {u} {v} {a} {TLam x b} r arg d = do
  w ⟨ h ⟩ ← reduceTo (Γ , x ∶ a) b
  tryTCM (reuse w h) (continue w h)
  where
  ρ = idSubst (singScope Γ)
  @0 eq : Equations ρ Γ Γ
  eq = equations (unit-law Γ)
  @0 fn : Connected Γ f (substTerm ρ (TLam x b))
  fn = transport (Connected Γ f) (sym (substTerm-id (singScope Γ) (TLam x b))) (edge r)

  module @0 Both = L.Calls {x = x} {a = a} {b = b} eq eq fn fn

  @0 reuse : (w : Term (_ ▸ x)) → ReducesTo (Γ , x ∶ a) b w →
    TCM (Γ ⊢ TApp f u ≅ TApp f v ∶ d)
  reuse w h with synEqTerm w (TVar (⟨ x ⟩ inHere)) | same-type a d
  ... | Just (Erased refl) | Just (Erased refl) = do
    p ← arg
    liftMaybe (Both.argument (edge h) p) "Argument comparison needs weak-head evidence"
  ... | _ | _ = tcError "Cannot reuse argument comparison directly"

  @0 continue : (w : Term (_ ▸ x)) → ReducesTo (Γ , x ∶ a) b w →
    TCM (Γ ⊢ TApp f u ≅ TApp f v ∶ d)
  continue w h = do
    cert ← residual Γ (substTerm (ρ ▹ x ↦ u) w) (substTerm (ρ ▹ x ↦ v) w) d
    return (L.terms (Both.lift-answers (edge h) cert))
compute _ _ _ = tcError "Expected a computed lambda"

@0 shared : ∀ {σ : α ⇒ β} (f g : Term α) → Maybe (Erase (substTerm σ f ≡ substTerm σ g))
shared {σ = σ} f g with same-head f g
... | Just (Erased refl) = Just (Erased refl)
... | Nothing = same-head (substTerm σ f) (substTerm σ g)

@0 apply-both : ∀ {σ : α ⇒ β} {Δ u v a} → TCM (Δ ⊢ u ≅ v ∶ a) → (f g : Term α) → (d : Type β) →
  TCM (Δ ⊢ TApp (substTerm σ f) u ≅ TApp (substTerm σ g) v ∶ d)
apply-both {σ = σ} {Δ} {a = a} p f g d with shared {σ = σ} f g
... | Just (Erased e) = do
  _ ⟨ r ⟩ ← reduceTo Δ (substTerm σ f)
  q ← compute r p d
  return (transport (λ z → Δ ⊢ TApp (substTerm σ f) _ ≅ TApp z _ ∶ d) e q)
... | Nothing = tcError "Expected a shared function"

-- A computed image need not be neutral. Keep the original result index
-- and return a term comparison, so the caller cannot misuse it as a spine.
@0 recover : ∀ {σ : α ⇒ β} {Γ Δ u v a} → Equations σ Γ Δ → Γ ⊢ u ~ v ∶ a →
  TCM (Δ ⊢ substTerm σ u ≅ substTerm σ v ∶ substType σ a)
@0 transport-arg : ∀ {σ : α ⇒ β} {Γ Δ u v a} → Equations σ Γ Δ → Γ ⊢ u ≅ v ∶ a →
  TCM (Δ ⊢ substTerm σ u ≅ substTerm σ v ∶ substType σ a)

@0 exact : (b : Type α) → Γ ⊢ u ≅ v ∶ a → TCM (Γ ⊢ u ≅ v ∶ b)
exact {a = a} b p with same-type a b
... | Just (Erased refl) = return p
... | Nothing = tcError "Could not restore the expected argument type"

@0 rigid : ∀ {σ : α ⇒ β} {Γ Δ u v a} → Equations σ Γ Δ → Γ ⊢ u ~ v ∶ a →
  TCM (Δ ⊢ substTerm σ u ≅ substTerm σ v ∶ substType σ a)
rigid eq n = CNeu <$> N.At.transport-spine eq n

recover {σ = σ} {Δ = Δ} {TApp f u} {TApp g v} {a} eq n@(CNApp _ _ p) =
  tryTCM (rigid eq n) (tryTCM (apply-both {σ = σ} (transport-arg eq p) f g (substType σ a))
    (frames Δ (substTerm σ f) (substTerm σ g) (FApp (substTerm σ u)) (FApp (substTerm σ v)) (substType σ a)))
recover {σ = σ} {Δ = Δ} {TProj u f} {TProj v _} {a} eq n@(CNProj _ _ _) =
  tryTCM (rigid eq n) (frames Δ (substTerm σ u) (substTerm σ v) (FProj f) (FProj f) (substType σ a))
recover {σ = σ} {Δ = Δ} {TCase _ _ u _ _} {TCase _ _ v _ _} {a} eq
  n@(CNCase {x = x} {y} d r s bs bp m l _ _ _ _) =
  tryTCM (rigid eq n) (frames Δ (substTerm σ u) (substTerm σ v)
    (substFrame σ (FCase {x = x} d r bs m)) (substFrame σ (FCase {x = y} d s bp l)) (substType σ a))
recover eq n = rigid eq n

@0 simple : ∀ {σ : α ⇒ β} {Γ Δ u v a} → Equations σ Γ Δ → Γ ⊢ u ≅ v ∶ a →
  TCM (Δ ⊢ substTerm σ u ≅ substTerm σ v ∶ substType σ a)
simple eq p = N.At.argument eq p <$> N.At.inspect-arg eq p

transport-arg {σ = σ} {a = a} eq p@(CNeu n) = tryTCM (simple eq p) (do
  h ← recover eq n
  exact (substType σ a) h)
transport-arg eq p = simple eq p
