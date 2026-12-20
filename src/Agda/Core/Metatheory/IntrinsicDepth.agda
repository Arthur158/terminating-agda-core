{-# OPTIONS --erasure #-}

-- Increasing a depth bound preserves the exact derivation and all premises.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.WellFormed using (WfType)

open import Agda.Core.Rules.Intrinsic

module Agda.Core.Metatheory.IntrinsicDepth
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u : Term α
  @0 a : Type α

data Fits : Nat → Nat → Set where
  start : ∀ {n} → Fits zero n
  next : ∀ {n m} → Fits n m → Fits (suc n) (suc m)

@0 same : ∀ n → Fits n n
same zero = start
same (suc n) = next (same n)

@0 merge : ∀ n m → Σ[ k ∈ Nat ] (Fits n k × Fits m k)
merge zero m = m , start , same m
merge (suc n) zero = suc n , same (suc n) , start
merge (suc n) (suc m) with merge n m
... | k , l , r = suc k , next l , next r

@0 atLeaf : ∀ {n m} → Fits n m → (l : Leaf Γ) → AtLeaf n l → AtLeaf m l
@0 base : ∀ {n m} → Fits n m → (t : Γ ⊢ u ∶ a) → Base n t → Base m t
@0 inspect : ∀ {n m} → Fits n m → (t : Γ ⊢ u ∶ a) → Tree n t → Tree m t
@0 children : ∀ {n m} → Fits n m → (t : Γ ⊢ u ∶ a) → Children n t → Children m t
@0 fields : ∀ {@0 r} {Γ : Context α} {us : TermS α r} {tel} → ∀ {n m} → Fits n m → (t : Γ ⊢ˢ us ∶ tel) → Fields n t → Fields m t
@0 branches : ∀ {@0 d : NameData} {@0 cs : RScope (NameDataCon d)} {@0 x : Name}
  {Γ : Context α} {dt : Datatype d} {ps ixs u} {rt : Type (α ◂▸ dataIxScope d ▸ x)}
  {bs : Branches α d cs} → ∀ {n m} → Fits n m → (t : TyBranches Γ dt ps ixs u rt bs) → BranchesOK n t → BranchesOK m t
@0 branch : ∀ {@0 d : NameData} {@0 c : NameDataCon d} {@0 x : Name}
  {Γ : Context α} {dt : Datatype d} {ps ixs u} {rt : Type (α ◂▸ dataIxScope d ▸ x)}
  {b : Branch α c} → ∀ {n m} → Fits n m → (t : TyBranch Γ dt ps ixs u rt b) → BranchOK n t → BranchOK m t

@0 form : ∀ {n m} → Fits n m → (Γ : Context α) (a : Type α) → Form n Γ a → Form m Γ a
@0 extra : (b : Boundary α) → ∀ {n m} → Fits n m → (Γ : Context α) (a : Type α) (wf : WfType Γ a) → Extra b n Γ a wf → Extra b m Γ a wf
@0 levels : ∀ {n m} → Fits n m → (Γ : Context α) (s : Sort α) → Levels n Γ s → Levels m Γ s
@0 level : ∀ {n m} → Fits n m → (Γ : Context α) (l : Term α) → LevelTerm n Γ l → LevelTerm m Γ l

inspect {Γ = Γ} {a = a} (next h) t (w , c) = form h Γ a w , children h t c
form h Γ a (w , p) = w , extra (boundary a) h Γ a w p
base h t p = atLeaf h (leaf (snd (peel t))) p
atLeaf h constant p = tt
atLeaf h invalid-leaf ()
atLeaf h (at-level d) p = inspect h d p
extra canonical h Γ a wf p = base h wf p
extra (universe s k) h Γ a wf (p , x , y) = base h wf p , levels h Γ s x , levels h Γ k y
extra descend h Γ a wf p = inspect h wf p
level h Γ l (d , p) = d , inspect h d p
levels h Γ (STyp l) p = level h Γ l p
levels h Γ (SProp l) p = level h Γ l p
levels h Γ (SSSet l) p = level h Γ l p
levels h Γ (SInf _) p = tt
levels h Γ (SPropInf _) p = tt
levels h Γ (SSSetInf _) p = tt

children h TyTVar x = tt
children h TyDef x = tt
children h (TyData p i) (x , y) = fields h p x , fields h i y
children h (TyRec p) x = fields h p x
children {Γ = Γ} h (TyDataCon {d = d} {pars = ps} args) ((p , x) , y) = (p , fields h p x) , fields h args y
children {Γ = Γ} h (TyRecCon {rn = r} {pars = ps} args) ((p , x) , y) = (p , fields h p x) , fields h args y
children {Γ = Γ} h (TyLam {a = dom} t) (x , y) = form h Γ dom x , inspect h t y
children h (TyApp f v) (x , y) = inspect h f x , inspect h v y
children h (TyCase _ m bs v) (x , y , z) = inspect h m x , branches h bs y , inspect h v z
children h (TyProj _ _ t) x = inspect h t x
children h (TyPi l k t v) (a , b , x , y) = inspect h l a , inspect h k b , inspect h t x , inspect h v y
children h (TyType l) x = inspect h l x
children h (TyProp l) x = inspect h l x
children h (TySSet l) x = inspect h l x
children h TyInf x = tt
children h TyPropInf x = tt
children h TySSetInf x = tt
children h TyLevel x = tt
children h TyLZero x = tt
children h (TyLSuc l) x = inspect h l x
children h (TyLMax l k) (x , y) = inspect h l x , inspect h k y
children h (TyPrimTy _) x = tt
children h (TyLit _) x = tt
children h (TyLet t v) (x , y) = inspect h t x , inspect h v y
children h (TyAnn l w t) (z , x , y) = inspect h l z , inspect h w x , inspect h t y
children h (TyConv t _) x = inspect h t x
fields h TyNil x = tt
fields h (TyCons t ts) (x , y) = inspect h t x , fields h ts y
branches h TyBsNil x = tt
branches h (TyBsCons b bs) (x , y) = branch h b x , branches h bs y
branch h (TyBBranch _ _ t) x = inspect h t x
branch h (TyBBranchUnify _ _ _ t) x = inspect h t x
branch h (TyBBranchRed _ _ _ t) x = inspect h t x
branch h (TyBAbsurd _ _) x = tt
branch h (TyBAbsurdRed _ _ _ _) x = tt
