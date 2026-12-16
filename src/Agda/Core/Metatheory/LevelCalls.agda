{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
open import Agda.Core.Metatheory.CallAccessibility

module Agda.Core.Metatheory.LevelCalls
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals

private variable
  @0 α : Scope Name
  @0 u : Term α
  @0 g : List CallEdge
  @0 x : Nat
  @0 o : Order

-- Only computational occurrences used by the local level calculus matter.
-- The property on each occurrence can be instantiated with a graph edge
-- or with the interpretation of a global name.
@0 Refs : (NameIn defScope → Set) → Term α → Set
Refs P (TDef f) = P f
Refs P (TLSuc a) = Refs P a
Refs P (TLMax a b) = Refs P a × Refs P b
Refs P (TApp a b) = Refs P a × Refs P b
Refs P (TLet _ a b) = Refs P a × Refs P b
Refs P (TLam _ a) = Refs P a
Refs P (TAnn a _) = Refs P a
Refs _ _ = ⊤

@0 Args : (NameIn defScope → Set) → List (Term α) → Set
Args P [] = ⊤
Args P (u ∷ us) = Refs P u × Args P us

private
  @0 rebuild : (P : NameIn defScope → Set) (u : Term α) (us : List (Term α)) →
    let h , vs = unAppsAcc u us in Refs P h → Args P vs → Refs P u × Args P us
  rebuild P (TApp a b) us h vs =
    let l , r , rest = rebuild P a (b ∷ us) h vs
    in (l , r) , rest
  rebuild P (TVar _) us h vs = h , vs
  rebuild P (TDef _) us h vs = h , vs
  rebuild P (TData _ _ _) us h vs = h , vs
  rebuild P (TRec _ _) us h vs = h , vs
  rebuild P (TDataCon _ _) us h vs = h , vs
  rebuild P (TRecCon _ _) us h vs = h , vs
  rebuild P (TLam _ _) us h vs = h , vs
  rebuild P (TProj _ _) us h vs = h , vs
  rebuild P (TCase _ _ _ _ _) us h vs = h , vs
  rebuild P (TPi _ _ _ _) us h vs = h , vs
  rebuild P (TSort _) us h vs = h , vs
  rebuild P (TLevel) us h vs = h , vs
  rebuild P (TLZero) us h vs = h , vs
  rebuild P (TLSuc _) us h vs = h , vs
  rebuild P (TLMax _ _) us h vs = h , vs
  rebuild P (TPrimTy _) us h vs = h , vs
  rebuild P (TLit _) us h vs = h , vs
  rebuild P (TLet _ _ _) us h vs = h , vs
  rebuild P (TAnn _ _) us h vs = h , vs

  @0 spine : (P : NameIn defScope → Set) (t h : Term α) (args : List (Term α))
    → unAppSpine t ≡ (h , args) → Refs P h → Args P args → Refs P t
  spine P t ._ ._ refl p q = fst (rebuild P t [] p q)

@0 Calls : List CallEdge → Nat → NameIn defScope → Set
Calls g x f = ∀ b → getDefinition sig f ≡ FunctionDef b → funArity b ≡ Zero → Link g x (nameInNat f)

module Extract (g : List CallEdge) (x : Nat) where
  private
    @0 P : NameIn defScope → Set
    P = Calls g x

    @0 called : ∀ {ar env eqs} {args : List (Term α)} {f b} → Weak o
      → getDefinition sig f ≡ FunctionDef b
      → edgeInBool (MkCallEdge x (Suc ar) (nameInNat f)
          (buildCallMat o ar (funArity b) env eqs args)) g ≡ True → P f
    called {o = o} {ar = ar} {f = f} w h edge b eq z with trans (sym h) eq
    ... | refl rewrite z = direct {g = g} {x = x} {y = nameInNat f} {o = o} {n = ar} {ar = Suc ar} w edge

    @0 axiom : ∀ {f} → getDefinition sig f ≡ AxiomDef → P f
    axiom h b eq _ with trans (sym h) eq
    ... | ()

  mutual
    @0 term : ∀ {ar env eqs} → Weak o → TermCallsCovered g x ar o env eqs u → Refs P u
    term w (TCVar _) = tt
    term {u = u} w (TCFunCall {env = env} {eqs = eqs} f b h args eq edge l) =
      spine P u (TDef f) args eq (called {env = env} {eqs} {args} {f} {b} w h edge) (args-ok l)
    term {u = u} w (TCAxiomCall f h args eq l) =
      spine P u (TDef f) args eq (axiom {f} h) (args-ok l)
    term w (TCData _ _ _) = tt
    term w (TCRec _ _) = tt
    term w (TCDataCon _ _) = tt
    term w (TCRecCon _ _) = tt
    term w (TCLam c) = term w c
    term w (TCApp a b) = term lost a , term lost b
    term w (TCProj _ _) = tt
    term w (TCCaseVar _ _ _ _ _) = tt
    term w (TCCaseTerm _ _ _ _ _) = tt
    term w (TCPi _ _) = tt
    term w (TCSort _) = tt
    term w TCLevel = tt
    term w TCLZero = tt
    term w (TCLSuc c) = term lost c
    term w (TCLMax a b) = term lost a , term lost b
    term w TCPrimTy = tt
    term w TCLit = tt
    term w (TCLet a b) = term lost a , term w b
    term w (TCAnn c _) = term w c
    term {u = u} w (TCSpine h args eq l c) = spine P u h args eq (head-ok w c) (args-ok l)

    @0 args-ok : ∀ {ar env eqs} {args : List (Term α)} → ListCallsCovered g x ar env eqs args → Args P args
    args-ok TCLNil = tt
    args-ok (TCLCons c l) = term lost c , args-ok l

    @0 head-ok : ∀ {ar env eqs rs} → Weak o → SpineCallsCovered g x ar o env eqs rs u → Refs P u
    head-ok w (SCSDone c) = term w c
    head-ok _ (SCSDrop c) = term lost c
    head-ok w (SCSLam c) = head-ok w c
    head-ok w (SCSAnn c _) = head-ok w c
    head-ok w (SCSLet a b) = term lost a , head-ok w b
    head-ok w (SCSCaseVar _ _ _ _ _) = tt
    head-ok w (SCSCaseTerm _ _ _ _ _) = tt

  @0 peel : ∀ {ar cur env} → PeelCallsCovered g x ar cur env u → Refs P u
  peel (PLLam c) = peel c
  peel (PLBody c) = term same c
