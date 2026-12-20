{-# OPTIONS --erasure #-}

-- A certificate is indexed by the exact derivation it validates. The
-- bound counts nested premises, including newly supplied type proofs.
-- At zero there is no certificate, so running out cannot skip a check.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Regular using (_⊢ʳ_∶_)
open import Agda.Core.Rules.WellFormed using (WfType)

module Agda.Core.Rules.Intrinsic
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u : Term α
  @0 a : Type α

data Boundary (@0 α : Scope Name) : Set where
  canonical : Boundary α
  universe : Sort α → Sort α → Boundary α
  descend : Boundary α

-- Keep the head information for inversion of finite formation evidence.
-- The ordinary case is only selected by classify below.
data Head {@0 α : Scope Name} : Type α → Set where
  level-head : Head levelType
  sort-head : ∀ s k → Head (El s (TSort k))
  other-head : ∀ {a} → Head a

private
  @0 level-head-of : (s : Sort α) → Head (El s TLevel)
  level-head-of (STyp TLZero) = level-head
  level-head-of _ = other-head

@0 classify : (a : Type α) → Head a
classify (El s TLevel) = level-head-of s
classify (El s (TSort k)) = sort-head s k
classify _ = other-head

@0 tag : ∀ {a : Type α} → Head a → Boundary α
tag level-head = canonical
tag (sort-head s k) = universe s k
tag other-head = descend

@0 boundary : Type α → Boundary α
boundary a = tag (classify a)

-- A formation proof at a boundary may have the final coercion
-- introduced by checkTypeF. Its source must be a direct introduction.
-- This excludes a chain of casts hiding an unchecked intermediate type.
@0 peel : Γ ⊢ u ∶ a → Σ[ b ∈ Type _ ] Γ ⊢ u ∶ b
peel (TyConv {a = b} d _) = b , d
peel {a = a} d = a , d

data Leaf (@0 Γ : Context α) : Set where
  constant invalid-leaf : Leaf Γ
  at-level : ∀ {l} → Γ ⊢ l ∶ levelType → Leaf Γ

@0 leaf : Γ ⊢ u ∶ a → Leaf Γ
leaf TyLevel = constant
leaf TyInf = constant
leaf TyPropInf = constant
leaf TySSetInf = constant
leaf (TyType l) = at-level l
leaf (TyProp l) = at-level l
leaf (TySSet l) = at-level l
leaf _ = invalid-leaf

@0 AtLeaf : Nat → Leaf Γ → Set
@0 Base : Nat → Γ ⊢ u ∶ a → Set
@0 Tree : Nat → Γ ⊢ u ∶ a → Set
@0 Children : Nat → Γ ⊢ u ∶ a → Set
@0 Fields : ∀ {@0 r} {Γ : Context α} {us : TermS α r} {tel} → Nat → Γ ⊢ˢ us ∶ tel → Set
@0 BranchesOK : ∀ {@0 d : NameData} {@0 cs : RScope (NameDataCon d)} {@0 x : Name}
  {Γ : Context α} {dt : Datatype d} {ps ixs u} {rt : Type (α ◂▸ dataIxScope d ▸ x)}
  {bs : Branches α d cs} → Nat → TyBranches Γ dt ps ixs u rt bs → Set
@0 BranchOK : ∀ {@0 d : NameData} {@0 c : NameDataCon d} {@0 x : Name}
  {Γ : Context α} {dt : Datatype d} {ps ixs u} {rt : Type (α ◂▸ dataIxScope d ▸ x)}
  {b : Branch α c} → Nat → TyBranch Γ dt ps ixs u rt b → Set
@0 Form : Nat → (Γ : Context α) → Type α → Set
@0 Extra : Boundary α → Nat → (Γ : Context α) → (a : Type α) → WfType Γ a → Set
@0 Levels : Nat → (Γ : Context α) → Sort α → Set
@0 LevelTerm : Nat → (Γ : Context α) → Term α → Set

Tree zero t = ⊥
Tree {Γ = Γ} {a = a} (suc n) t = Form n Γ a × Children n t

Form n Γ a = Σ[ wf ∈ WfType Γ a ] Extra (boundary a) n Γ a wf

-- A sort needs well-typed levels, not an infinite tower of successors.
-- Level itself has canonical formation TyLevel. Every other type
-- expression gets a recursively checked formation derivation.
Base n wf = AtLeaf n (leaf (snd (peel wf)))
AtLeaf n constant = ⊤
AtLeaf n invalid-leaf = ⊥
AtLeaf n (at-level d) = Tree n d

Extra canonical n Γ a wf = Base n wf
Extra (universe s k) n Γ a wf = Base n wf × (Levels n Γ s × Levels n Γ k)
Extra descend n Γ a wf = Tree n wf

LevelTerm n Γ l = Σ[ d ∈ (Γ ⊢ l ∶ levelType) ] Tree n d
Levels n Γ (STyp l) = LevelTerm n Γ l
Levels n Γ (SProp l) = LevelTerm n Γ l
Levels n Γ (SSSet l) = LevelTerm n Γ l
Levels n Γ (SInf _) = ⊤
Levels n Γ (SPropInf _) = ⊤
Levels n Γ (SSSetInf _) = ⊤

Children n TyTVar = ⊤
Children n TyDef = ⊤
Children n (TyData p i) = Fields n p × Fields n i
Children n (TyRec p) = Fields n p
Children {Γ = Γ} n (TyDataCon {d = d} {pars = ps} args) =
  (Σ[ p ∈ (Γ ⊢ˢ ps ∶ instDataParTel (sigData sig d)) ] Fields n p) × Fields n args
Children {Γ = Γ} n (TyRecCon {rn = r} {pars = ps} args) =
  (Σ[ p ∈ (Γ ⊢ˢ ps ∶ instRecParTel (sigRecs sig r)) ] Fields n p) × Fields n args
Children {Γ = Γ} n (TyLam {a = dom} t) = Form n Γ dom × Tree n t
Children n (TyApp f v) = Tree n f × Tree n v
Children n (TyCase _ m bs v) = Tree n m × (BranchesOK n bs × Tree n v)
Children n (TyProj _ _ t) = Tree n t
Children n (TyPi l k t v) = Tree n l × (Tree n k × (Tree n t × Tree n v))
Children n (TyType l) = Tree n l
Children n (TyProp l) = Tree n l
Children n (TySSet l) = Tree n l
Children n TyInf = ⊤
Children n TyPropInf = ⊤
Children n TySSetInf = ⊤
Children n TyLevel = ⊤
Children n TyLZero = ⊤
Children n (TyLSuc l) = Tree n l
Children n (TyLMax l k) = Tree n l × Tree n k
Children n (TyPrimTy _) = ⊤
Children n (TyLit _) = ⊤
Children n (TyLet t v) = Tree n t × Tree n v
Children n (TyAnn l w t) = Tree n l × (Tree n w × Tree n t)
Children n (TyConv t _) = Tree n t

Fields n TyNil = ⊤
Fields n (TyCons t ts) = Tree n t × Fields n ts
BranchesOK n TyBsNil = ⊤
BranchesOK n (TyBsCons b bs) = BranchOK n b × BranchesOK n bs
BranchOK n (TyBBranch _ _ t) = Tree n t
BranchOK n (TyBBranchUnify _ _ _ t) = Tree n t
BranchOK n (TyBBranchRed _ _ _ t) = Tree n t
BranchOK n (TyBAbsurd _ _) = ⊤
BranchOK n (TyBAbsurdRed _ _ _ _) = ⊤

@0 Certified : Γ ⊢ u ∶ a → Set
Certified d = Σ[ n ∈ Nat ] Tree n d

infix 3 _⊢ⁱ_∶_
@0 _⊢ⁱ_∶_ : (Γ : Context α) → Term α → Type α → Set
Γ ⊢ⁱ u ∶ a = Σ[ d ∈ (Γ ⊢ u ∶ a) ] Certified d

@0 regular : Γ ⊢ⁱ u ∶ a → Γ ⊢ʳ u ∶ a
regular (d , suc n , (wf , _) , _) = d , wf

@0 validity : Γ ⊢ⁱ u ∶ a → WfType Γ a
validity p = snd (regular p)
