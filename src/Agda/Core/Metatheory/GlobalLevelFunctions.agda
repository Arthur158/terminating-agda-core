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
open import Agda.Core.Metatheory.LevelTermination using (Kind; lvl)
open import Agda.Core.Metatheory.TypedLevelEvaluation using (shape; agree; module Recognize)
open import Agda.Core.Metatheory.TypedOpenLevels using (Application; Levels; module In)
open import Agda.Core.Metatheory.CoreSubjectReduction using
  (inBindCase-there; ReducesTo-refl-LSuc; ReducesTo-refl-LMax)
open import Agda.Core.Metatheory.ReductionReplay using (structural)
open import Agda.Core.Metatheory.ResumedConversion using (link; annL; same)
open import Agda.Core.Metatheory.CheckerCompleteness using (EventuallyOkGen)
open import Agda.Core.Metatheory.ReductionSubst using (Equations)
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

  module At (@0 Δ : Context α) (@0 wf : WfFullSignature sig) (@0 h : Levels Δ) where
    private
      module @0 Env = GL.Check.At raw Δ
      @0 Value : NameIn defScope → Set
      Value f = In.Red Δ lvl (TDef f)
      module @0 Run = In.Interpret Δ Value (λ _ p → p)
      module @0 Parse = Recognize Value (Env.resolve wf)

    -- Unfold one definition at any simple shape. References inside it
    -- still have to pass the graph-based constant resolver.
    @0 definition : (f : NameIn defScope) (K : Kind) → Maybe (In.Red Δ K (TDef f))
    definition f K with PC.WithRawSig.wfFullSig-defs raw wf f
    ... | MkWfAxiomDef _ _ _ = Nothing
    ... | MkWfFunDef _ b eq _ d = do
      r ← Parse.derive d >>= Parse.move K
      Just (In.expand Δ {A = K} (GL.Check.delta raw eq) (Run.fundamental {ρ = SNil} r (λ ())))

    @0 move : ∀ {t} (A B : Kind) → In.Red Δ A t → Maybe (In.Red Δ B t)
    move A B p = do
      refl ← agree A B
      Just p

    -- Both sides of an application may themselves be global spines.
    -- Check the result shape again after dependent instantiation.
    @0 spine : ∀ {t a} → Δ ⊢ t ∶ a → Maybe (In.Red Δ (shape a) t)
    spine {a = a} (TyDef {f}) = definition f (shape a)
    spine {t} {a} (TyApp {c = c} p q) = do
      r ← spine p
      s ← spine q
      move {t} (shape c) (shape a) (snd r s)
    spine {t} {a} (TyConv {a = b} p _) = spine p >>= move {t} (shape b) (shape a)
    spine {a = a} (TyAnn _ _ p) = do
      r ← spine p
      Just (In.expand Δ {A = shape a} (structural (link (annL same))) r)
    spine (TyLSuc p) = do
      _ , r ← spine p
      Just (_ , T.rise ReducesTo-refl-LSuc r)
    spine (TyLMax p q) = do
      _ , r ← spine p
      _ , s ← spine q
      Just (_ , T.join ReducesTo-refl-LMax r s)
    spine d = Env.interpret wf h d

    @0 classify : ∀ {u v} (rs : Singleton sig) → Δ ⊢ u ∶ levelType → Δ ⊢ v ∶ levelType →
      Maybe (Either (EventuallyOkGen rs (λ i → convertTermCheck {{fl = i}} Δ u v levelType))
        (Δ ⊢ u ≅ v ∶ levelType → ⊥) × B.Found (B.classify rs Δ u v levelType))
    classify rs p q = do
      _ , l ← spine p
      _ , r ← spine q
      Just (T.decide rs l r , B.classify-ok rs C.exact l (declared h l) r (declared h r))

    -- Retain the lambda at the last application, even when the head
    -- itself was obtained by partial application.
    @0 applied : ∀ {f x a} → Δ ⊢ TApp f x ∶ a → Maybe (Application Δ f x)
    applied {f} {x} (TyApp {c = c} p q) = do
      r ← spine p
      s ← spine q
      t ← move {TApp f x} (shape c) lvl (snd r s)
      Just (fst r , t)
    applied (TyConv p _) = applied p

    -- Clients can supply typings of the substituted endpoints directly.
    -- No interpretation of the entire substitution is required.
    @0 recover : ∀ {@0 β} {σ : β ⇒ α} {Γ f g x y a b c}
      (eq : Equations σ Γ Δ) (rs : Singleton sig) (n : Γ ⊢ TApp f x ~ TApp g y ∶ a) →
      C.LevelAt Δ (substType σ a) →
      Δ ⊢ substTerm σ (TApp f x) ∶ b → Δ ⊢ substTerm σ (TApp g y) ∶ c →
      Maybe (R.At.Outcome eq rs n × B.Found (B.At.recover eq rs n))
    recover eq rs n exposed p q = do
      lf , _ , l ← applied p
      rg , _ , r ← applied q
      Just (R.At.computed eq rs n exposed (lf , _ , l) (rg , _ , r) ,
        B.At.recover-ok eq rs n exposed lf l (declared h l) rg r (declared h r))
