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

import Agda.Core.Metatheory.SemanticFunction as F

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

-- Local lambdas may have higher order. Each global supplies evidence
-- at its use shape. This typing only describes computation, ignoring annotations.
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

data Program (selected : NameIn defScope → Kind → Set) : ∀ {@0 α} → Local α → Term α → Kind → Set where
  base : Program selected Γ TLZero lvl
  up : Program selected Γ t lvl → Program selected Γ (TLSuc t) lvl
  maximum : ∀ {a b} → Program selected Γ a lvl → Program selected Γ b lvl →
    Program selected Γ (TLMax a b) lvl
  global : selected f A → Program selected Γ (TDef f) A
  ann : ∀ {a} → Program selected Γ t A → Program selected Γ (TAnn t a) A
  var : ∀ {i} → Lookup Γ i A → Program selected Γ (TVar i) A
  lam : ∀ {@0 x} {b} → Program selected (push {x = x} Γ A) b B →
    Program selected Γ (TLam x b) (arrow A B)
  app : ∀ {a b} → Program selected Γ a (arrow A B) → Program selected Γ b A →
    Program selected Γ (TApp a b) B
  let-in : ∀ {@0 x} {a b} → Program selected Γ a A → Program selected (push {x = x} Γ A) b B →
    Program selected Γ (TLet x a b) B

-- Keep the numeric interpretation and the zero-arity call graph
-- restricted to constants by construction.
data Ground (P : NameIn defScope → Set) (f : NameIn defScope) : Kind → Set where
  constant : P f → Ground P f lvl

LocalTerm : (NameIn defScope → Set) → ∀ {@0 α} → Local α → Term α → Kind → Set
LocalTerm P = Program (Ground P)

pattern ref i = global (constant i)

Expression : (NameIn defScope → Set) → Term mempty → Set
Expression selected u = LocalTerm selected nil u lvl

-- Keep the higher-order interpretation independent of what is observed
-- at ground level. Opaque constants can have depth without a numeric value.
module Model (@0 Value : F.Predicate) (@0 back : F.Closed Value)
  (@0 initial : Value TLZero)
  (@0 next : ∀ {u} → Value u → Value (TLSuc u))
  (@0 merge : ∀ {u v} → Value u → Value v → Value (TLMax u v)) where

  @0 Red : Kind → Term mempty → Set
  Red lvl u = Value u
  Red (arrow A B) u = F.Pi.Holds (Red A) (λ _ → Red B) u

  @0 lift-result : ∀ {A} → (∀ {w} → EvalC u w → EvalC v w) → Red A u → Red A v
  lift-result {A = lvl} = back
  lift-result {A = arrow A B} = F.Pi.expand (Red A) (λ _ → Red B)

  @0 Env : Local α → Subst α mempty → Set
  Env Γ θ = ∀ {i A} → Lookup Γ i A → Red A (lookupSubst θ (proj₁ i) (proj₂ i))

  opaque
    unfolding ScopeThings
    @0 extend : ∀ {@0 x} → Env Γ θ → Red A u → Env (push {x = x} Γ A) (θ ▹ x ↦ u)
    extend ρ r here = r
    extend {θ = θ} {u = u} ρ r {A = K} (there {i = ⟨ z ⟩ p} j) =
      transport (Red K) (sym (lookupSubst-cons-there-c θ u z p)) (ρ j)

  module Interpret (selected : NameIn defScope → Set) (P : NameIn defScope → Set)
    (resolve : ∀ f → selected f → P f → Value (TDef f)) where

    @0 fundamental : LocalTerm selected Γ t A → Refs P t → Env Γ θ → Red A (substTerm θ t)
    fundamental base _ _ = initial
    fundamental (up a) p ρ = next (fundamental a p ρ)
    fundamental (maximum a b) (p , q) ρ = merge (fundamental a p ρ) (fundamental b q ρ)
    fundamental (global {f = f} (constant i)) p ρ = resolve f i p
    fundamental {t = TAnn u a} {A = A} {θ} (ann d) p ρ =
      lift-result {A = A} (EvCAnn {u = substTerm θ u} {a = substType θ a}) (fundamental {θ = θ} d p ρ)
    fundamental (var j) p ρ = ρ j
    fundamental {A = arrow A B} {θ} (lam {x = x} {b = b} d) p ρ =
      ⟨ x ⟩ (substTerm (liftBindSubst {x = x} θ) b , EvCLam , λ {v} r →
        transport (Red B) (sym (substTop-liftBind θ v b)) (fundamental {θ = θ ▹ x ↦ v} d p (extend {θ = θ} ρ r)))
    fundamental (app {A = A} {B} a b) (p , q) ρ =
      F.Pi.apply (Red A) (λ _ → Red B) (lift-result {A = B})
        (fundamental a p ρ) (fundamental b q ρ)
    fundamental {t = TLet x a b} {A = B} {θ} (let-in l r) (p , q) ρ =
      lift-result {A = B} (EvCLet {y = x} {u = substTerm θ a} {body = substTerm (liftBindSubst θ) b})
        (transport (Red B) (sym (substTop-liftBind θ (substTerm θ a) b))
          (fundamental {θ = θ ▹ x ↦ substTerm θ a} r q
            (extend {θ = θ} ρ (fundamental {θ = θ} l p ρ))))

    @0 closed : LocalTerm selected nil u A → Refs P u → Red A u
    closed {u} {A} e p = transport (Red A) (substTerm-SNil-id u) (fundamental {θ = SNil} e p (λ ()))

    @0 run : Expression selected u → Refs P u → Value u
    run = closed

open Model Result propagate (result _ EvCLZero Zero (leaf (evalC-reduces EvCLZero) refl))
  successor join-results public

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
