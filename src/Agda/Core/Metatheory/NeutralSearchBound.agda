{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.Converter using (reduceTo)
open import Agda.Core.Metatheory.CheckerCompleteness
  using (TCMOk; EventuallyOk; FLeNone; fLe-trans; fLe-maxL; fLe-maxR; maxFuel)
open import Agda.Core.Metatheory.EliminationCompleteness using (module Helpers)
open import Agda.Core.Metatheory.ReductionSubst using (Equations)
open import Agda.Core.Metatheory.DependentTransport using (same-type)
open import Agda.Core.Metatheory.LevelComparison using (mapped; first-ok)
import Agda.Core.Metatheory.EquationInspection as I
import Agda.Core.Metatheory.ContextualConversion as K
import Agda.Core.Metatheory.CaseTransport as B
import Agda.Core.Metatheory.NeutralTransport as N
import Agda.Core.Metatheory.ComputingApplication as A
open import Agda.Core.Metatheory.FrameCompleteness using (fallback)

module Agda.Core.Metatheory.NeutralSearchBound
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β : Scope Name

@0 Found : ∀ {X : Set} → Maybe X → Set
Found Nothing = ⊥
Found (Just _) = ⊤

module At {@0 σ : α ⇒ β} {@0 Γ Δ} (@0 eq : Equations σ Γ Δ) where
  private module T = N.At eq
  private variable
    @0 u v : Term α
    @0 a : Type α

  @0 Root : Term β → Type β → Set
  Root (TVar x) b = (lookupLet Δ (proj₂ x) ≡ Nothing) × Found (same-type (lookupVar Δ x) b)
  Root _ _ = ⊥

  @0 variable-ok : (x : NameIn β) (b : Type β) (m : Maybe (Term β))
    (h : lookupLet Δ (proj₂ x) ≡ m) → m ≡ Nothing → Found (same-type (lookupVar Δ x) b) →
    ∀ e → TCMOk e (T.variable-root x b m h)
  variable-ok x b Nothing h _ found e with same-type (lookupVar Δ x) b | found
  ... | Just (Erased refl) | _ = _ , refl
  ... | Nothing | ()

  @0 root-ok : (t : Term β) (b : Type β) → Root t b → ∀ e → TCMOk e (T.root t b)
  root-ok (TVar x) b (free , found) = variable-ok x b _ refl free found

  @0 Resume : Γ ⊢ u ≅ v ∶ a → Set
  Resume {u} p = Found (K.inspect-terms p) × (Σ[ w ∈ Term β ] ReducesTo Δ (substTerm σ u) w)

  @0 resume-ok : (rs : Singleton sig) (p : Γ ⊢ u ≅ v ∶ a) → Resume p →
    EventuallyOk rs (λ _ → T.resume p)
  resume-ok {u} rs p (found , w , r) with K.inspect-terms p | found
  ... | Nothing | ()
  ... | Just c | _ =
    let n , h = Helpers.reduce-ok {rs = rs} r
    in n , λ i l → success i (h i i l l)
    where
    @0 asArg : T.Argument p → T.Argument p
    asArg x = x
    @0 success : ∀ i → (Σ[ d ∈ ReducesTo Δ (substTerm σ u) w ]
      runTCM (reduceTo Δ (substTerm σ u)) (MkTCEnv rs i) ≡ Right (w ⟨ d ⟩)) →
      TCMOk (MkTCEnv rs i) (do
        z ⟨ h ⟩ ← reduceTo Δ (substTerm σ u)
        return (asArg (Right (Right (c , z , h)))))
    success i (d , e) rewrite e = _ , refl

  mutual
    @0 Ready : Γ ⊢ u ~ v ∶ a → Set
    Ready (CNVar {x} _) = Root (substTerm σ (TVar x)) (substType σ (lookupVar Γ x))
    Ready (CNDef _) = ⊤
    Ready (CNApp n _ p) = Ready n × Arg p
    Ready (CNProj _ n _) = Ready n
    Ready (CNCase _ _ _ _ _ _ _ n _ p arms) =
      Ready n × (Found (I.inspect-types p) × Found (B.inspect arms))

    @0 Arg : Γ ⊢ u ≅ v ∶ a → Set
    Arg p with I.inspect-terms p
    ... | Just _ = ⊤
    ... | Nothing = Either (Nested p) (Resume p)

    @0 Nested : Γ ⊢ u ≅ v ∶ a → Set
    Nested (CNeu n) = Ready n
    Nested (CTypeTerm (CTNeu n)) = Ready n
    Nested _ = ⊥

  module Bound (rs : Singleton sig) where
    @0 inspect : (p : Γ ⊢ u ~ v ∶ a) → Ready p → EventuallyOk rs (λ _ → T.inspect p)
    @0 descend : (p : Γ ⊢ u ≅ v ∶ a) → Nested p → EventuallyOk rs (λ _ → T.descend p)
    @0 argument : (p : Γ ⊢ u ≅ v ∶ a) → Arg p → EventuallyOk rs (λ _ → T.inspect-arg p)

    inspect (CNVar {x} _) h = None , λ i _ →
      root-ok (substTerm σ (TVar x)) (substType σ (lookupVar Γ x)) h (MkTCEnv rs i)
    inspect (CNDef _) _ = None , λ _ _ → tt , refl
    inspect (CNProj _ n _) h = inspect n h
    inspect (CNApp n r p) (h , k) =
      let x , f = inspect n h
          y , g = argument p k
      in maxFuel x y , λ i e → both i (f i (fLe-trans (fLe-maxL x y) e)) (g i (fLe-trans (fLe-maxR x y) e))
      where
      @0 both : ∀ i → TCMOk (MkTCEnv rs i) (T.inspect n) → TCMOk (MkTCEnv rs i) (T.inspect-arg p) →
        TCMOk (MkTCEnv rs i) (T.inspect (CNApp n r p))
      both i (d , e) (j , b) rewrite e | b = _ , refl
    inspect c@(CNCase _ _ _ _ _ _ _ n _ p arms) (h , f , g) =
      let b , run = inspect n h in b , λ i e → attach i (run i e) f g
      where
      @0 attach : ∀ i → TCMOk (MkTCEnv rs i) (T.inspect n) →
        Found (I.inspect-types p) → Found (B.inspect arms) → TCMOk (MkTCEnv rs i) (T.inspect c)
      attach i (d , e) f g rewrite e with I.inspect-types p | f | B.inspect arms | g
      ... | Nothing | () | _ | _
      ... | Just _ | _ | Nothing | ()
      ... | Just _ | _ | Just _ | _ = _ , refl

    argument p h with I.inspect-terms p
    ... | Just d = None , λ _ _ → _ , refl
    ... | Nothing with h
    ...   | Right r = fallback {rs = rs} (T.descend p) {T.resume p} (resume-ok rs p r)
    ...   | Left l =
      let b , r = descend p l
      in b , λ i e → first-ok (MkTCEnv rs i) (T.descend p) (T.resume p) (r i e)

    descend (CNeu n) h =
      let b , r = inspect n h in b , λ i e → mapped (MkTCEnv rs i) Left (T.inspect n) (r i e)
    descend (CTypeTerm (CTNeu n)) h =
      let b , r = inspect n h in b , λ i e → mapped (MkTCEnv rs i) Left (T.inspect n) (r i e)

    @0 transport-ok : (p : Γ ⊢ u ~ v ∶ a) → Ready p →
      EventuallyOk rs (λ _ → T.transport-spine p)
    transport-ok p h =
      let n , r = inspect p h
      in n , λ i e → mapped (MkTCEnv rs i) (T.replay p) (T.inspect p) (r i e)

    @0 keep : ∀ i (p : Γ ⊢ u ~ v ∶ a) → TCMOk (MkTCEnv rs i) (A.rigid eq p) →
      TCMOk (MkTCEnv rs i) (A.recover eq p)
    keep i (CNVar _) h = h
    keep i (CNDef _) h = h
    keep i (CNApp _ _ _) (d , e) rewrite e = d , refl
    keep i (CNProj _ _ _) (d , e) rewrite e = d , refl
    keep i (CNCase _ _ _ _ _ _ _ _ _ _ _) (d , e) rewrite e = d , refl

    @0 recover-ok : (p : Γ ⊢ u ~ v ∶ a) → Ready p →
      EventuallyOk rs (λ _ → A.recover eq p)
    recover-ok p h =
      let n , r = transport-ok p h
      in n , λ i e → keep i p (mapped (MkTCEnv rs i) CNeu (T.transport-spine p) (r i e))
