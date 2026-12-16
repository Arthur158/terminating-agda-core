{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Metatheory.Normalization using (substTerm-SNil-id; substTop-liftBind)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (lookupSubst-cons-there-c)
open import Agda.Core.Metatheory.LevelCalls
open import Agda.Core.Metatheory.CallAccessibility
open import Agda.Core.Metatheory.ErasureCorrectness using
  (EvalC; EvCDefNone; EvCDefSome; EvCLZero; EvCLSuc; EvCLMax; EvCAnn; EvCLam; EvCLet; EvCAppBeta)
open import Agda.Core.Metatheory.ConversionSubst using (evalC-reduces)
open import Agda.Core.Metatheory.LevelDepth
open import Agda.Core.Metatheory.TypedPredicativity using (no-self)

module Agda.Core.Metatheory.LevelTermination
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals

private variable
  @0 f : NameIn defScope
  @0 u v : Term mempty
  @0 g : List CallEdge
  @0 x : Nat
  @0 o : Order

record Result (u : Term mempty) : Set where
  constructor result
  field
    @0 whnf : Term mempty
    @0 evaluation : EvalC u whnf
    @0 depth : Index
    @0 witness : Depth CtxEmpty u depth
open Result public

@0 propagate : (∀ {w} → EvalC u w → EvalC v w) → Result u → Result v
propagate step (result w h i d) =
  result w (step h) i (expand (evalC-reduces (step h)) (reduced d (evalC-reduces h)))

@0 opaque-def : getDefinition sig f ≡ AxiomDef → Result (TDef f)
opaque-def h =
  let e = EvCDefNone (cong defBody h)
  in result _ e Zero (leaf (evalC-reduces e) refl)

@0 successor : Result u → Result (TLSuc u)
successor l = result _ EvCLSuc _ (rise (evalC-reduces EvCLSuc) (witness l))

@0 join-results : Result u → Result v → Result (TLMax u v)
join-results l r = result _ EvCLMax _ (join (evalC-reduces EvCLMax) (witness l) (witness r))

-- Local lambdas may have higher order. The selected globals are level
-- constants. This typing only describes computation, ignoring annotations.
data Kind : Set where
  lvl : Kind
  arrow : Kind → Kind → Kind

data Local : @0 Scope Name → Set where
  nil : Local mempty
  push : ∀ {@0 α x} → Local α → Kind → Local (α ▸ x)

private variable
  @0 α : Scope Name
  @0 Γ : Local α
  @0 A B : Kind
  @0 t : Term α
  @0 θ : Subst α mempty

data Lookup : ∀ {@0 α} → Local α → NameIn α → Kind → Set where
  here : ∀ {@0 x} → Lookup (push {x = x} Γ A) (⟨ x ⟩ inHere) A
  there : ∀ {@0 x} {i : NameIn α} → Lookup Γ i A →
    Lookup (push {x = x} Γ B) (⟨ proj₁ i ⟩ inThere (proj₂ i)) A

data LocalTerm (selected : NameIn defScope → Set) : ∀ {@0 α} → Local α → Term α → Kind → Set where
  base : LocalTerm selected Γ TLZero lvl
  up : LocalTerm selected Γ t lvl → LocalTerm selected Γ (TLSuc t) lvl
  maximum : ∀ {a b} → LocalTerm selected Γ a lvl → LocalTerm selected Γ b lvl →
    LocalTerm selected Γ (TLMax a b) lvl
  ref : selected f → LocalTerm selected Γ (TDef f) lvl
  ann : ∀ {a} → LocalTerm selected Γ t A → LocalTerm selected Γ (TAnn t a) A
  var : ∀ {i} → Lookup Γ i A → LocalTerm selected Γ (TVar i) A
  lam : ∀ {@0 x} {b} → LocalTerm selected (push {x = x} Γ A) b B →
    LocalTerm selected Γ (TLam x b) (arrow A B)
  app : ∀ {a b} → LocalTerm selected Γ a (arrow A B) → LocalTerm selected Γ b A →
    LocalTerm selected Γ (TApp a b) B
  let-in : ∀ {@0 x} {a b} → LocalTerm selected Γ a A → LocalTerm selected (push {x = x} Γ A) b B →
    LocalTerm selected Γ (TLet x a b) B

Expression : (NameIn defScope → Set) → Term mempty → Set
Expression selected u = LocalTerm selected nil u lvl

@0 Red : Kind → Term mempty → Set
Red lvl u = Result u
Red (arrow A B) u = Σ0[ x ∈ Name ] Σ[ b ∈ Term (mempty ▸ x) ]
  EvalC u (TLam x b) × (∀ {v} → Red A v → Red B (substTerm (SNil ▹ x ↦ v) b))

@0 lift-result : ∀ {A} → (∀ {w} → EvalC u w → EvalC v w) → Red A u → Red A v
lift-result {A = lvl} = propagate
lift-result {A = arrow _ _} step (⟨ x ⟩ (b , e , h)) = ⟨ x ⟩ (b , step e , h)

@0 Env : Local α → Subst α mempty → Set
Env Γ θ = ∀ {i A} → Lookup Γ i A → Red A (lookupSubst θ (proj₁ i) (proj₂ i))

opaque
  unfolding ScopeThings
  @0 extend : ∀ {@0 x} → Env Γ θ → Red A u → Env (push {x = x} Γ A) (θ ▹ x ↦ u)
  extend ρ r here = r
  extend {θ = θ} {u = u} ρ r (there {i = ⟨ z ⟩ p} j) =
    transport (Red _) (sym (lookupSubst-cons-there-c θ u z p)) (ρ j)

module Interpret (selected : NameIn defScope → Set) (P : NameIn defScope → Set)
  (resolve : ∀ f → selected f → P f → Result (TDef f)) where

  @0 fundamental : LocalTerm selected Γ t A → Refs P t → Env Γ θ → Red A (substTerm θ t)
  fundamental base _ _ = result _ EvCLZero Zero (leaf (evalC-reduces EvCLZero) refl)
  fundamental (up a) p ρ = successor (fundamental a p ρ)
  fundamental (maximum a b) (p , q) ρ = join-results (fundamental a p ρ) (fundamental b q ρ)
  fundamental (ref {f = f} i) p ρ = resolve f i p
  fundamental (ann a) p ρ = lift-result EvCAnn (fundamental a p ρ)
  fundamental (var j) p ρ = ρ j
  fundamental {θ = θ} (lam {x = x} {b = b} d) p ρ =
    ⟨ x ⟩ (substTerm (liftBindSubst {x = x} θ) b , EvCLam , λ {v} r →
      transport (Red _) (sym (substTop-liftBind θ v b)) (fundamental d p (extend {θ = θ} ρ r)))
  fundamental (app a b) (p , q) ρ with fundamental a p ρ
  ... | ⟨ _ ⟩ (_ , e , h) = lift-result (EvCAppBeta e) (h (fundamental b q ρ))
  fundamental {θ = θ} (let-in {a = a} {b} l r) (p , q) ρ =
    lift-result EvCLet (transport (Red _) (sym (substTop-liftBind θ (substTerm θ a) b))
      (fundamental r q (extend {θ = θ} ρ (fundamental l p ρ))))

  @0 run : Expression selected u → Refs P u → Result u
  run {u} e p = transport Result (substTerm-SNil-id u) (fundamental {θ = SNil} e p (λ ()))

module Slice (selected : NameIn defScope → Set)
  (bodies : ∀ f → selected f → ∀ u → getDefinition sig f ≡ FunctionDef u → Expression selected u) where

  @0 arity : Expression selected u → funArity u ≡ Zero
  arity base = refl
  arity (up _) = refl
  arity (maximum _ _) = refl
  arity (ref _) = refl
  arity (ann _) = refl
  arity (var ())
  arity (app _ _) = refl
  arity (let-in _ _) = refl

  @0 trivial : LocalTerm selected Γ t A → Refs (λ _ → ⊤) t
  trivial base = tt
  trivial (up a) = trivial a
  trivial (maximum a b) = trivial a , trivial b
  trivial (ref _) = tt
  trivial (ann a) = trivial a
  trivial (var _) = tt
  trivial (lam a) = trivial a
  trivial (app a b) = trivial a , trivial b
  trivial (let-in a b) = trivial a , trivial b

  module Graph (graph : List CallEdge)
    (covered : ∀ f → DefCallsCovered graph f)
    (closed : isClosedGraph graph ≡ True)
    (terminating : isTerminatingGraph graph ≡ True) where

    @0 resolve : ∀ {x}
      → (∀ f → selected f → Link graph x (nameInNat f) → Result (TDef f))
      → ∀ f → selected f → Calls graph x f → Result (TDef f)
    resolve go f i p with covered f
    ... | DCCAxiom _ eq = opaque-def eq
    ... | DCCFun _ b eq calls = go f i (p b eq (arity (bodies f i b eq)))

    @0 unfold : ∀ f → selected f → Access (Link graph) (nameInNat f) → Result (TDef f)
    unfold f i (enter rec) with covered f
    ... | DCCAxiom _ eq = opaque-def eq
    ... | DCCFun _ b eq calls =
      propagate (EvCDefSome (cong defBody eq))
        (Interpret.run selected (Calls graph (nameInNat f)) (resolve (λ h j p → unfold h j (rec _ p)))
          (bodies f i b eq) (Extract.peel graph (nameInNat f) calls))

    @0 evaluate : Expression selected u → Result u
    evaluate e = Interpret.run selected (λ _ → ⊤)
      (λ f i _ → unfold f i (accessible closed terminating (nameInNat f))) e (trivial e)

@0 predicative : Result u → CtxEmpty ⊢ TSort (STyp u) ∶ sortType (STyp u) → ⊥
predicative {u} r = no-self (STyp u) (witness r)

@0 acyclic-level : Result u → CtxEmpty ⊢ TLSuc u +[ Zero ]≤ˡ u → ⊥
acyclic-level r = no-cycle (witness r)
