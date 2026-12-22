{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Termination
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.WellFormed using (MkWfFunDef; MkWfAxiomDef)
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Checkers.Converter using (convertTermCheck)
open import Agda.Core.Metatheory.LevelTermination using (Kind; lvl; Lookup; app)
open import Agda.Core.Metatheory.TypedLevelEvaluation using (context; shape; agree; module Indexed)
open import Agda.Core.Metatheory.TypedOpenLevels using (Application; Levels; module In)
open import Agda.Core.Metatheory.CoreSubjectReduction using (inBindCase-there; CtxSubst; ctxSubst-apply)
open import Agda.Core.Metatheory.CheckerCompleteness using (EventuallyOkGen)
open import Agda.Core.Metatheory.ReductionSubst using (Equations; equations; from-context)
import Agda.Core.Metatheory.OpenLevelRecovery as R
import Agda.Core.Metatheory.LevelTree as T
import Agda.Core.Metatheory.LevelTreeSearch as S
import Agda.Core.Metatheory.LevelSearchRecovery as B
import Agda.Core.Metatheory.ComputedLevelType as C
import Agda.Core.Metatheory.ProductionCorrectness as PC
import Agda.Core.Metatheory.TypedGlobalLevels as GL

module Agda.Core.Metatheory.GlobalLevelFunctions (raw : RawSignature) where

open SC.Scoped raw
private
  instance
    @0 ig : Globals
    ig = buildGlobals raw
  open module @0 Names = Globals ig

module Check {{@0 sig : Signature}} where
  private variable
    @0 α : Scope Name
    @0 Γ : Context α
    @0 u v n : Term α

  opaque
    unfolding ScopeThings RScope extScope subExtScope
    @0 lookup-level : Levels Γ → (i : NameIn α) → lookupVar Γ i ≡ levelType
    lookup-level {Γ = CtxEmpty} h (⟨ _ ⟩ (_ ⟨ () ⟩))
    lookup-level {Γ = CtxExtend Γ x _} (refl , h) (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) = refl
    lookup-level {Γ = CtxExtend Γ x _} (refl , h) (⟨ w ⟩ (Suc i ⟨ IsSuc k ⟩)) =
      let wk = weakenType (subBindDrop {y = x} subRefl)
      in trans (inBindCase-there {y = x} (i ⟨ k ⟩) (λ q → wk (lookupVar Γ (⟨ w ⟩ q))) (λ _ → wk levelType))
        (cong wk (lookup-level {Γ = Γ} h (⟨ w ⟩ (i ⟨ k ⟩))))
    lookup-level {Γ = CtxLet _ _ _ _} ()

  @0 declared : Levels Γ → T.Tree Γ u n → S.Declared Γ n
  declared {Γ = Γ} h (T.atom {x = x} _ _) =
    transport (C.LevelAt Γ) (sym (lookup-level {Γ = Γ} h x)) C.exact
  declared h (T.base _) = tt
  declared h (T.rise _ p) = declared h p
  declared h (T.join _ p q) = declared h p , declared h q

  -- Check leaf declarations on an already interpreted tree. This never
  -- spends fuel evaluating the enclosing applications or constructors.
  @0 leaves : GL.Check.At.Target raw Γ → T.Tree Γ u n → Maybe (S.Declared Γ n)
  leaves (Left h) t = Just (declared h t)
  leaves (Right i) t = S.leaves i t

  module Definitions (@0 Δ : Context α) (@0 wf : WfFullSignature sig) where
    private
      @0 Value : NameIn defScope → Kind → Set
      Value f K = In.Red Δ K (TDef f)
      module @0 Run = In.Indexed Δ Value (λ _ _ p → p)

      -- References are resolved before interpreting a binder. A successful
      -- body therefore works for every future interpreted argument.
      @0 body : (resolve : ∀ f K → Maybe (Value f K)) → ∀ f K → Maybe (Value f K)
      body resolve f K with PC.WithRawSig.wfFullSig-defs raw wf f
      ... | MkWfAxiomDef _ _ _ = Nothing
      ... | MkWfFunDef _ b eq _ d = do
        r ← Indexed.derive Value resolve d >>= Indexed.move Value resolve K
        Just (In.expand Δ {A = K} (GL.Check.delta raw eq) (Run.fundamental {ρ = SNil} r (λ ())))

    -- One slot per definition bounds the length of a simple path.
    -- The active set is branch-local, so siblings may share a dependency.
    -- No assumption about declaration order or call matrices is needed.
    @0 descend : List RawDefEntry → (Nat → Bool) → ∀ f K → Maybe (Value f K)
    descend [] active f K = Nothing
    descend (_ ∷ rest) active f K with active (nameInNat f)
    ... | True = Nothing
    ... | False = body (descend rest (λ i → (i == nameInNat f) || active i)) f K

    @0 reject-active : ∀ slots active f K → active (nameInNat f) ≡ True →
      descend slots active f K ≡ Nothing
    reject-active [] active f K _ = refl
    reject-active (_ ∷ rest) active f K hit rewrite hit = refl

    @0 definition : (f : NameIn defScope) (K : Kind) → Maybe (In.Red Δ K (TDef f))
    definition = descend (rawDefs raw) (λ _ → False)

  module WithTarget (@0 Δ : Context α) (@0 wf : WfFullSignature sig)
    (@0 target : GL.Check.At.Target raw Δ) where
    open module @0 Defs = Definitions Δ wf public
    private
      @0 Value : NameIn defScope → Kind → Set
      Value f K = In.Red Δ K (TDef f)
      module @0 Run = In.Indexed Δ Value (λ _ _ p → p)

    @0 move : ∀ {t} (A B : Kind) → In.Red Δ A t → Maybe (In.Red Δ B t)
    move A B p = do
      refl ← agree A B
      Just p

    -- The same recognizer checks the caller and every referenced body.
    @0 spine : ∀ {t a} → Δ ⊢ t ∶ a → Maybe (In.Red Δ (shape a) t)
    spine {t} {a} d = do
      r ← Indexed.derive Value definition d
      GL.Check.At.Execute.run raw Δ Value (λ _ _ p → p) target r

    @0 classify : ∀ {u v} (rs : Singleton sig) → Δ ⊢ u ∶ levelType → Δ ⊢ v ∶ levelType →
      Maybe (Either (EventuallyOkGen rs (λ i → convertTermCheck {{fl = i}} Δ u v levelType))
        (Δ ⊢ u ≅ v ∶ levelType → ⊥) × B.Found (B.classify rs Δ u v levelType))
    classify rs p q = do
      _ , l ← spine p
      _ , r ← spine q
      a ← leaves target l
      b ← leaves target r
      Just (T.decide rs l r , B.classify-ok rs C.exact l a r b)

    -- Retain the lambda at the last application, even when the head
    -- itself was obtained by partial application.
    @0 applied : ∀ {f x a} → Δ ⊢ TApp f x ∶ a → Maybe (Application Δ f x)
    applied {f} {x} (TyApp {c = c} p q) = do
      r ← spine p
      s ← spine q
      t ← move {TApp f x} (shape c) lvl (snd r s)
      Just (fst r , t)
    applied (TyConv p _) = applied p

    @0 try-finish : ∀ {@0 β} {σ : β ⇒ α} {Γ f g x y a}
      (eq : Equations σ Γ Δ) (rs : Singleton sig) (n : Γ ⊢ TApp f x ~ TApp g y ∶ a) →
      C.LevelAt Δ (substType σ a) →
      Application Δ (substTerm σ f) (substTerm σ x) →
      Application Δ (substTerm σ g) (substTerm σ y) →
      Maybe (R.At.Outcome eq rs n × B.Found (B.At.recover eq rs n))
    try-finish eq rs n exposed left@(lf , _ , l) right@(rg , _ , r) = do
      a ← leaves target l
      b ← leaves target r
      Just (R.At.computed eq rs n exposed left right ,
        B.At.recover-ok eq rs n exposed lf l a rg r b)

    -- Clients can supply typings of the substituted endpoints directly.
    -- No interpretation of the entire substitution is required.
    @0 recover : ∀ {@0 β} {σ : β ⇒ α} {Γ f g x y a b c}
      (eq : Equations σ Γ Δ) (rs : Singleton sig) (n : Γ ⊢ TApp f x ~ TApp g y ∶ a) →
      C.LevelAt Δ (substType σ a) →
      Δ ⊢ substTerm σ (TApp f x) ∶ b → Δ ⊢ substTerm σ (TApp g y) ∶ c →
      Maybe (R.At.Outcome eq rs n × B.Found (B.At.recover eq rs n))
    recover eq rs n exposed p q = do
      l ← applied p
      r ← applied q
      try-finish eq rs n exposed l r

    -- Alternatively interpret only the substitution images demanded by
    -- the source. Derive their values from the context substitution.
    @0 substitute : ∀ {@0 β} {σ : β ⇒ α} {Γ f x a} → CtxSubst σ Γ Δ →
      Γ ⊢ TApp f x ∶ a → Maybe (Application Δ (substTerm σ f) (substTerm σ x))
    substitute {σ = σ} {Γ} cs d = do
      app p q ← Indexed.derive Value definition d >>= Indexed.move Value definition lvl
      lf , act ← Run.attempt {ρ = σ} obtain p
      arg ← Run.attempt {ρ = σ} obtain q
      Just (lf , act arg)
      where
      @0 obtain : ∀ {i K} → Lookup (context Γ) i K →
        Maybe (In.Red Δ K (lookupSubst σ (proj₁ i) (proj₂ i)))
      obtain {i} {K} _ = do
        refl ← agree (shape (substType σ (lookupVar Γ i))) K
        spine (ctxSubst-apply cs (proj₂ i))

    @0 recover-source : ∀ {@0 β} {σ : β ⇒ α} {Γ f g x y a b}
      (cs : CtxSubst σ Γ Δ) (rs : Singleton sig) (n : Γ ⊢ TApp f x ~ TApp g y ∶ a) →
      C.LevelAt Δ (substType σ a) →
      Γ ⊢ TApp f x ∶ a → Γ ⊢ TApp g y ∶ b →
      let eq = equations (from-context cs) in
      Maybe (R.At.Outcome eq rs n × B.Found (B.At.recover eq rs n))
    recover-source cs rs n exposed p q = do
      l ← substitute cs p
      r ← substitute cs q
      try-finish (equations (from-context cs)) rs n exposed l r

  module At (@0 Δ : Context α) (@0 wf : WfFullSignature sig) (@0 h : Levels Δ) where
    open module @0 Result = WithTarget Δ wf (Left h) public

    @0 finish : ∀ {@0 β} {σ : β ⇒ α} {Γ f g x y a}
      (eq : Equations σ Γ Δ) (rs : Singleton sig) (n : Γ ⊢ TApp f x ~ TApp g y ∶ a) →
      C.LevelAt Δ (substType σ a) →
      Application Δ (substTerm σ f) (substTerm σ x) →
      Application Δ (substTerm σ g) (substTerm σ y) →
      R.At.Outcome eq rs n × B.Found (B.At.recover eq rs n)
    finish eq rs n exposed left@(lf , _ , l) right@(rg , _ , r) =
      R.At.computed eq rs n exposed left right ,
      B.At.recover-ok eq rs n exposed lf l (declared h l) rg r (declared h r)

  module Mixed (@0 Δ : Context α) (@0 wf : WfFullSignature sig) (@0 fuel : Fuel) where
    open module @0 Result = WithTarget Δ wf (Right fuel) public
