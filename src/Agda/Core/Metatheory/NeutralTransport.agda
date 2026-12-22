{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.Metatheory.CoreSubjectReduction
  using (subst-caseReturnType; subst-getType; substType-substTop; subst-projectionType; subst-etaProjTermS)
open import Agda.Core.Metatheory.ReductionSubst using (Equations)
import Agda.Core.Metatheory.CaseTransport as B
import Agda.Core.Metatheory.EquationConversion as C
import Agda.Core.Metatheory.ReductionReplay as R
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.Converter using (reduceTo)
open import Agda.Core.Metatheory.DependentTransport using (same-type)
import Agda.Core.Metatheory.EquationInspection as I
import Agda.Core.Metatheory.ContextualConversion as K
import Agda.Core.Metatheory.IntrinsicSubstitution as IS
open import Agda.Core.Metatheory.IntrinsicApplication using (Family)
open import Agda.Core.Metatheory.IntrinsicLets using (Env; Stable)
open import Agda.Core.Metatheory.ReductionSubst using (equations)
import Agda.Core.Metatheory.ResumedConversion as RC

module Agda.Core.Metatheory.NeutralTransport
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β : Scope Name

module At {@0 σ : α ⇒ β} {@0 Γ Δ} (@0 eq : Equations σ Γ Δ) where
  private variable
    @0 u v : Term α
    @0 a : Type α

  @0 Image : Term α → Term α → Type α → Set
  Image u v a = Δ ⊢ substTerm σ u ~ substTerm σ v ∶ substType σ a

  -- A local root may become any neutral at its substituted type.
  -- No restriction is needed on unrelated variables.
  mutual
    @0 Supports : Γ ⊢ u ~ v ∶ a → Set
    Supports {u} {v} {a} (CNVar _) = Image u v a
    Supports (CNDef _) = ⊤
    Supports (CNApp n _ p) = Supports n × Argument p
    Supports (CNProj _ n _) = Supports n
    Supports (CNCase _ _ _ _ _ _ _ n _ p arms) = Supports n × (C.TypesOK p × B.Supported arms)

    @0 Argument : Γ ⊢ u ≅ v ∶ a → Set
    Argument {u} {v} p = Either (Nested p) (Either (C.TermsOK p)
      (R.Connected Γ u v × (Σ[ w ∈ Term β ] ReducesTo Δ (substTerm σ u) w)))

    @0 Nested : Γ ⊢ u ≅ v ∶ a → Set
    Nested (CNeu n) = Supports n
    Nested (CTypeTerm (CTNeu n)) = Supports n
    Nested _ = ⊥

  @0 replay : (p : Γ ⊢ u ~ v ∶ a) → Supports p → Image u v a
  @0 argument : (p : Γ ⊢ u ≅ v ∶ a) → Argument p →
    Δ ⊢ substTerm σ u ≅ substTerm σ v ∶ substType σ a

  replay (CNVar _) h = h
  replay (CNDef {f = f} r) _ =
    transport (λ t → Δ ⊢ TDef f ~ TDef f ∶ t) (sym (subst-getType σ f)) (CNDef r)
  replay {u = TApp u w} {v = TApp v z} (CNApp {a = El _ _} {c = c} n r p) (h , k) =
    transport (λ t → Δ ⊢ substTerm σ (TApp u w) ~ substTerm σ (TApp v z) ∶ t)
      (sym (substType-substTop σ (singScope Γ) (singScope Δ) w c))
      (CNApp (replay n h) (C.reduce-image eq r tt) (argument p k))
  replay {u = TProj u f} {v = TProj v _}
    (CNProj {a = El _ _} {rn = rn} {pars = ps} fields n r) h =
    let rt = sigRecs sig rn
        proj = TProj {rn = rn} u
        e = trans (subst-projectionType σ Γ Δ (etaProjTermS fields proj) rt ps f)
          (cong (λ ts → projectionType Δ ts rt (substTermS σ ps) f)
            (subst-etaProjTermS σ fields proj))
    in transport (λ t → Δ ⊢ TProj (substTerm σ u) f ~ TProj (substTerm σ v) f ∶ t)
      (sym e) (CNProj fields (replay n h) (C.reduce-image eq r tt))
  replay {u = u@(TCase _ _ t _ _)} {v}
    (CNCase {a = El _ _} {x = x} d r s {pars = ps} {ixs = is} bs bp m l n red p arms) (h , i , j) =
    transport (λ a → Δ ⊢ substTerm σ u ~ substTerm σ v ∶ a)
      (sym (subst-caseReturnType {x = x} σ Γ Δ r t is m))
      (CNCase d r s (substBranches σ bs) (substBranches σ bp) _ _
        (replay n h) (C.reduce-image eq red tt)
        (B.motive d r s ps m l eq p i) (B.branches eq r arms j))

  argument (CNeu n) (Left h) = CNeu (replay n h)
  argument (CTypeTerm (CTNeu n)) (Left h) = CTypeTerm (CTNeu (replay n h))
  argument p (Right (Left h)) = C.terms eq p h
  argument p (Right (Right (c , w , r))) = R.terms (R.At.connected eq c r)

  -- A failed search is inconclusive. In particular same-type is partial.
  @0 variable-root : (x : NameIn β) (b : Type β) (m : Maybe (Term β)) →
    lookupLet Δ (proj₂ x) ≡ m → TCM (Δ ⊢ TVar x ~ TVar x ∶ b)
  variable-root x b Nothing e with same-type (lookupVar Δ x) b
  ... | Just (Erased refl) = return (CNVar e)
  ... | Nothing = tcError "Could not verify the substituted variable type and binding"
  variable-root _ _ (Just _) _ = tcError "Expected a free variable"

  @0 root : (t : Term β) (b : Type β) → TCM (Δ ⊢ t ~ t ∶ b)
  root (TVar x) b = variable-root x b _ refl
  root _ _ = tcError "Expected a neutral variable image"

  @0 resume : (p : Γ ⊢ u ≅ v ∶ a) → TCM (Argument p)
  resume {u} p with K.inspect-terms p
  ...   | Nothing = tcError "Unsupported argument conversion"
  ...   | Just c = do
    w ⟨ h ⟩ ← reduceTo Δ (substTerm σ u)
    return (Right (Right (c , w , h)))

  @0 inspect : (p : Γ ⊢ u ~ v ∶ a) → TCM (Supports p)
  @0 descend : (p : Γ ⊢ u ≅ v ∶ a) → TCM (Argument p)
  @0 inspect-arg : (p : Γ ⊢ u ≅ v ∶ a) → TCM (Argument p)

  inspect (CNVar {x} _) = root (substTerm σ (TVar x)) (substType σ (lookupVar Γ x))
  inspect (CNDef _) = return tt
  inspect (CNApp n _ p) = do
    h ← inspect n
    k ← inspect-arg p
    return (h , k)
  inspect (CNProj _ n _) = inspect n
  inspect (CNCase _ _ _ _ _ _ _ n _ p arms) = do
    h ← inspect n
    i ← liftMaybe (I.inspect-types p) "Unsupported case motive comparison"
    j ← liftMaybe (B.inspect arms) "Unsupported branch comparison"
    return (h , i , j)

  inspect-arg p with I.inspect-terms p
  ... | Just h = return (Right (Left h))
  ... | Nothing = tryTCM (descend p) (resume p)

  descend (CNeu n) = Left <$> inspect n
  descend (CTypeTerm (CTNeu n)) = Left <$> inspect n
  descend _ = tcError "Expected a nested neutral"

  @0 transport-spine : Γ ⊢ u ~ v ∶ a → TCM (Image u v a)
  transport-spine p = replay p <$> inspect p

-- Derive a reusable cast certificate without running a destination checker.
-- A free variable cannot be assumed neutral in every intrinsic environment.
module Uniform {@0 α : Scope Name} {@0 Γ : Context α} where
  private variable
    @0 u v : Term α
    @0 a : Type α

  @0 Across : Γ ⊢ u ~ v ∶ a → Set
  Across p = ∀ {@0 β} {σ : α ⇒ β} {Δ} (e : Env σ Γ Δ) →
    At.Supports {σ = σ} {Γ} {Δ} (equations (snd e)) p

  @0 Args : Γ ⊢ u ≅ v ∶ a → Set
  Args p = ∀ {@0 β} {σ : α ⇒ β} {Δ} (e : Env σ Γ Δ) →
    At.Argument {σ = σ} {Γ} {Δ} (equations (snd e)) p

  @0 connected : (p : Γ ⊢ u ≅ v ∶ a) → R.Connected Γ u v → RC.Ready Γ u → Args p
  connected p h n e = Right (Right (h , n e))

  @0 inspect : (p : Γ ⊢ u ~ v ∶ a) → Maybe (Across p)
  @0 arg : (p : Γ ⊢ u ≅ v ∶ a) → Maybe (Args p)
  inspect (CNVar _) = Nothing
  inspect (CNDef _) = Just (λ {@0 β} {σ} {Δ} _ → tt)
  inspect (CNApp n _ p) = do
    h ← inspect n
    k ← arg p
    Just (λ {@0 β} {σ} {Δ} e → h e , k e)
  inspect (CNProj _ n _) = inspect n
  inspect (CNCase _ _ _ _ _ _ _ n _ p arms) = do
    h ← inspect n
    i ← I.inspect-types p
    j ← B.inspect arms
    Just (λ {@0 β} {σ} {Δ} e → h e , i , j)

  arg p with I.inspect-terms p
  ... | Just h = Just (λ {@0 β} {σ} {Δ} _ → Right (Left h))
  arg (CNeu n) | Nothing = do
    h ← inspect n
    Just (λ {@0 β} {σ} {Δ} e → Left (h e))
  arg (CTypeTerm (CTNeu n)) | Nothing = do
    h ← inspect n
    Just (λ {@0 β} {σ} {Δ} e → Left (h e))
  arg _ | Nothing = Nothing

  @0 stable-cast : ∀ {s t b} → (d : Γ ⊢ s ≅ˢ t) → C.SortsOK d →
    (p : Γ ⊢ u ~ v ∶ a) → Across p → Stable Γ b (El s u) → Family Γ (El t v) →
    Stable Γ b (El t v)
  stable-cast d ok p h f b {σ = σ} {Δ} e =
    let eq : Equations σ Γ Δ
        eq = equations (snd e)
    in IS.cast (f e) (CType (C.sorts eq d ok) (CTNeu (At.replay eq p (h e)))) (b e)
