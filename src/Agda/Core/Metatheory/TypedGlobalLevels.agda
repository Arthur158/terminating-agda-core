{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Termination
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.WellFormed using (WfDef; MkWfFunDef; MkWfAxiomDef)
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Checkers.Converter using (convertTermCheck)
open import Agda.Core.Metatheory.LevelTermination using
  (Local; LocalTerm; lvl; base; up; maximum; ref; ann; var; lam; app; let-in)
open import Agda.Core.Metatheory.LevelCalls using (Refs; Calls; module Extract)
open import Agda.Core.Metatheory.CallAccessibility using (Access; enter; Link; accessible)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (substTerm-id; substTerm-weaken-gen)
open import Agda.Core.Metatheory.ReductionReplay using (Connected; prefix)
open import Agda.Core.Metatheory.ResumedConversion using (next; done)
open import Agda.Core.Metatheory.CheckerCompleteness using (EventuallyOkGen)
open import Agda.Core.Metatheory.TypedLevelEvaluation using (module Recognize)
open import Agda.Core.Metatheory.TypedOpenLevels using (Levels; identity-env; module In)
import Agda.Core.Metatheory.LevelTree as T
import Agda.Core.Metatheory.GlobalLevels as G
import Agda.Core.Metatheory.ProductionCorrectness as PC

module Agda.Core.Metatheory.TypedGlobalLevels (raw : RawSignature) where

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
    @0 u v : Term α

  -- A single delta step reads a closed body back in the caller's scope.
  opaque
    unfolding ScopeThings
    @0 delta : ∀ {f b} → getDefinition sig f ≡ FunctionDef b →
      Connected Γ (TDef f) (substTerm SNil b)
    delta {Γ = Γ} {f} {b} eq =
      transport (Connected Γ (TDef f))
        (substTerm-weaken-gen {p = subEmpty} {σ = idSubst (singScope Γ)} {τ = SNil}
          (λ where _ (_ ⟨ () ⟩)) b)
        (prefix {t = makeState (weakenTerm subEmpty b)}
          (next (cong (stepDefBody EnvNil []) (cong defBody eq)) done))

  module At (@0 Δ : Context α) where
    private
      @0 Value : NameIn defScope → Set
      Value f = In.Red Δ lvl (TDef f)
      module @0 Run = In.Interpret Δ Value (λ _ h → h)
      module @0 Parse = Recognize (λ _ → ⊤) (λ _ → Just tt)

    -- Only demand a graph edge at a computational occurrence. Annotations
    -- are traversed at their term, never at their type.
    module Decorate (P : NameIn defScope → Set)
      (@0 resolve : ∀ f → P f → Maybe (Value f)) where
      @0 visit : ∀ {@0 β} {L : Local β} {t A} →
        LocalTerm (λ _ → ⊤) L t A → Refs P t → Maybe (LocalTerm Value L t A)
      visit base _ = Just base
      visit (up p) h = up <$> visit p h
      visit (maximum p q) (h , k) = maximum <$> visit p h <*> visit q k
      visit (ref {f = f} _) h = ref <$> resolve f h
      visit (ann p) h = ann <$> visit p h
      visit (var j) _ = Just (var j)
      visit (lam p) h = lam <$> visit p h
      visit (app p q) (h , k) = app <$> visit p h <*> visit q k
      visit (let-in p q) (h , k) = let-in <$> visit p h <*> visit q k

    module Graph (g : List CallEdge)
      (@0 defs : ∀ f → WfDef f)
      (@0 coverage : ∀ f → DefCallsCovered g f) where

      -- A positive-arity function is outside the level-constant fragment.
      -- In particular we cannot assume that every call witnesses a Link.
      @0 follow : ∀ {x} → (∀ f → Link g x (nameInNat f) → Maybe (Value f)) →
        ∀ f → Calls g x f → Maybe (Value f)
      follow go f edge with coverage f
      ... | DCCAxiom _ _ = Nothing
      ... | DCCFun _ b eq _ with funArity b in ar
      ...   | Zero = go f (edge b eq ar)
      ...   | Suc _ = Nothing

      @0 run-body : ∀ f → (∀ h → Calls g (nameInNat f) h → Maybe (Value h)) →
        WfDef f → DefCallsCovered g f → Maybe (Value f)
      run-body f go (MkWfAxiomDef _ _ _) _ = Nothing
      run-body f go (MkWfFunDef _ _ _ _ _) (DCCAxiom _ _) = Nothing
      run-body f go (MkWfFunDef _ b eq _ d) (DCCFun _ c e calls) with trans (sym eq) e
      ... | refl = do
        p ← Parse.derive d >>= Parse.move lvl
        r ← Decorate.visit (Calls g (nameInNat f)) go p (Extract.peel g (nameInNat f) calls)
        Just (In.expand Δ {A = lvl} (delta eq) (Run.fundamental {ρ = SNil} r (λ ())))

      @0 unfold : ∀ f → Access (Link g) (nameInNat f) → Maybe (Value f)
      unfold f (enter rec) =
        run-body f (follow (λ h edge → unfold h (rec _ edge))) (defs f) (coverage f)

    @0 resolve : WfFullSignature sig → ∀ f → Maybe (Value f)
    resolve wf@(MkWfFullSignature _ _ _ _ _ _ (MkWfTermination g tab cl tr)) f =
      Graph.unfold g (PC.WithRawSig.wfFullSig-defs raw wf) (G.lookup-calls raw tab)
        f (accessible cl tr (nameInNat f))

    @0 evaluate : ∀ {t} → WfFullSignature sig → Levels Δ →
      Δ ⊢ t ∶ levelType → Maybe (In.Red Δ lvl t)
    evaluate {t} wf h d = do
      p ← Recognize.derive Value (resolve wf) d
      Just (transport (In.Red Δ lvl) (substTerm-id (singScope Δ) t)
        (Run.fundamental {ρ = idSubst (singScope Δ)} p (identity-env {Γ = Δ} h)))

  @0 classify : (rs : Singleton sig) → WfFullSignature sig → Levels Γ →
    Γ ⊢ u ∶ levelType → Γ ⊢ v ∶ levelType →
    Maybe (Either (EventuallyOkGen rs (λ i → convertTermCheck {{fl = i}} Γ u v levelType))
      (Γ ⊢ u ≅ v ∶ levelType → ⊥))
  classify {Γ = Γ} rs wf h d e = do
    _ , a ← At.evaluate Γ wf h d
    _ , b ← At.evaluate Γ wf h e
    Just (T.decide rs a b)
