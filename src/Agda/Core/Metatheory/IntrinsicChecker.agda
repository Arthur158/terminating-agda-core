{-# OPTIONS --erasure #-}

-- Certify the supplied derivation without substituting a different proof.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Regular using (_⊢ʳ_∶_)
open import Agda.Core.Rules.WellFormed using (WfType)

open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Checkers.TypeCheck
open import Agda.Core.TCM.Instances

module Agda.Core.Metatheory.IntrinsicChecker
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u : Term α
  @0 a : Type α


private
  @0 both : ∀ {A B : Set} → TCM A → TCM B → TCM (A × B)
  both p q = do
    x ← p
    y ← q
    return (x , y)

@0 atLeaf : (n : Nat) (l : Leaf Γ) → TCM (AtLeaf n l)
@0 base : (n : Nat) (t : Γ ⊢ u ∶ a) → TCM (Base n t)
@0 inspect : (n : Nat) (t : Γ ⊢ u ∶ a) → TCM (Tree n t)
@0 children : (n : Nat) (t : Γ ⊢ u ∶ a) → TCM (Children n t)
@0 fields : ∀ {@0 r} {Γ : Context α} {us : TermS α r} {tel} → (n : Nat) (t : Γ ⊢ˢ us ∶ tel) → TCM (Fields n t)
@0 branches : ∀ {@0 d : NameData} {@0 cs : RScope (NameDataCon d)} {@0 x : Name}
  {Γ : Context α} {dt : Datatype d} {ps ixs u} {rt : Type (α ◂▸ dataIxScope d ▸ x)}
  {bs : Branches α d cs} → (n : Nat) (t : TyBranches Γ dt ps ixs u rt bs) → TCM (BranchesOK n t)
@0 branch : ∀ {@0 d : NameData} {@0 c : NameDataCon d} {@0 x : Name}
  {Γ : Context α} {dt : Datatype d} {ps ixs u} {rt : Type (α ◂▸ dataIxScope d ▸ x)}
  {b : Branch α c} → (n : Nat) (t : TyBranch Γ dt ps ixs u rt b) → TCM (BranchOK n t)

@0 form : (n : Nat) (Γ : Context α) (a : Type α) → TCM (Form n Γ a)
@0 extra : (b : Boundary α) (n : Nat) (Γ : Context α) (a : Type α) (wf : WfType Γ a) → TCM (Extra b n Γ a wf)
@0 levels : (n : Nat) (Γ : Context α) (s : Sort α) → TCM (Levels n Γ s)
@0 level : (n : Nat) (Γ : Context α) (l : Term α) → TCM (LevelTerm n Γ l)

inspect zero _ = tcError "intrinsic typing depth exhausted"
inspect {Γ = Γ} {a = a} (suc n) d = both (form n Γ a) (children n d)
form n Γ a = do
  wf ← checkType Γ (unType a) (sortType (typeSort a))
  h ← extra (boundary a) n Γ a wf
  return (wf , h)

base n t = atLeaf n (leaf (snd (peel t)))
atLeaf n constant = return tt
atLeaf n invalid-leaf = tcError "expected direct level or sort formation"
atLeaf n (at-level d) = inspect n d

extra canonical n Γ a wf = base n wf
extra (universe s k) n Γ a wf = both (base n wf) (both (levels n Γ s) (levels n Γ k))
extra descend n Γ a wf = inspect n wf

level n Γ l = do
  t ← checkType Γ l levelType
  h ← inspect n t
  return (t , h)
levels n Γ (STyp l) = level n Γ l
levels n Γ (SProp l) = level n Γ l
levels n Γ (SSSet l) = level n Γ l
levels n Γ (SInf _) = return tt
levels n Γ (SPropInf _) = return tt
levels n Γ (SSSetInf _) = return tt

children n TyTVar = return tt
children n TyDef = return tt
children n (TyData p i) = both (fields n p) (fields n i)
children n (TyRec p) = fields n p
children {Γ = Γ} n (TyDataCon {d = d} {pars = ps} args) = do
  p ← checkTermS Γ (instDataParTel (sigData sig d)) ps
  h ← fields n p
  rest ← fields n args
  return ((p , h) , rest)
children {Γ = Γ} n (TyRecCon {rn = r} {pars = ps} args) = do
  p ← checkTermS Γ (instRecParTel (sigRecs sig r)) ps
  h ← fields n p
  rest ← fields n args
  return ((p , h) , rest)
children {Γ = Γ} n (TyLam {a = dom} t) = both (form n Γ dom) (inspect n t)
children n (TyApp f v) = both (inspect n f) (inspect n v)
children n (TyCase _ m bs v) = both (inspect n m) (both (branches n bs) (inspect n v))
children n (TyProj _ _ t) = inspect n t
children n (TyPi l k t v) = both (inspect n l) (both (inspect n k) (both (inspect n t) (inspect n v)))
children n (TyType l) = inspect n l
children n (TyProp l) = inspect n l
children n (TySSet l) = inspect n l
children n TyInf = return tt
children n TyPropInf = return tt
children n TySSetInf = return tt
children n TyLevel = return tt
children n TyLZero = return tt
children n (TyLSuc l) = inspect n l
children n (TyLMax l k) = both (inspect n l) (inspect n k)
children n (TyPrimTy _) = return tt
children n (TyLit _) = return tt
children n (TyLet t v) = both (inspect n t) (inspect n v)
children n (TyAnn l w t) = both (inspect n l) (both (inspect n w) (inspect n t))
children n (TyConv t _) = inspect n t
fields n TyNil = return tt
fields n (TyCons t ts) = both (inspect n t) (fields n ts)
branches n TyBsNil = return tt
branches n (TyBsCons b bs) = both (branch n b) (branches n bs)
branch n (TyBBranch _ _ t) = inspect n t
branch n (TyBBranchUnify _ _ _ t) = inspect n t
branch n (TyBBranchRed _ _ _ t) = inspect n t
branch n (TyBAbsurd _ _) = return tt
branch n (TyBAbsurdRed _ _ _ _) = return tt

@0 formed : Nat → (Γ : Context α) → (a : Type α) → TCM (Σ[ n ∈ Nat ] Form n Γ a)
formed n Γ a = do
  f ← form n Γ a
  return (n , f)

@0 certify : (n : Nat) (d : Γ ⊢ u ∶ a) → TCM (Certified d)
certify n d = do
  h ← inspect n d
  return (n , h)

@0 check : Nat → (Γ : Context α) (u : Term α) (a : Type α) → TCM (Γ ⊢ⁱ u ∶ a)
check n Γ u a = do
  t ← checkType Γ u a
  h ← certify n t
  return (t , h)

@0 infer : Nat → (Γ : Context α) (u : Term α) → TCM (Σ[ a ∈ Type _ ] Γ ⊢ⁱ u ∶ a)
infer n Γ u = do
  a , t ← inferType Γ u
  h ← certify n t
  return (a , t , h)
