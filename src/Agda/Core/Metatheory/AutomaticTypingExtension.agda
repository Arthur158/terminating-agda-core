{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Metatheory.RawSignatureExtension using (Slot; Prefix; New; module Extend)
open import Agda.Core.Metatheory.RawScopeCompleteness using (RawSignatureScoped; RawDefEntryScoped)
open import Agda.Core.Metatheory.StructuralSignature using (scopedSigOf; scopedEqOf)
import Agda.Core.Metatheory.GlobalTyping as Typing
import Agda.Core.Metatheory.GlobalBodies as Bodies
import Agda.Core.Metatheory.ScopedSignatureExtension as Map
import Agda.Core.Checkers.ScopeCheck as SC
import Agda.Core.Rules.Regular as Regular

import Agda.Core.Metatheory.CheckedTableAgreement as Tables
import Agda.Core.Metatheory.RawTypingExtension as Raw

module Agda.Core.Metatheory.AutomaticTypingExtension
  {xs ys} (p : Prefix xs ys) (ds : List RawDataEntry) (rs : List RawRecEntry)
  (sc : RawSignatureScoped (MkRawSignature xs ds rs))
  (fresh : New (RawDefEntryScoped (MkRawSignature ys ds rs)) p) where

private
  src = SC.buildGlobals (MkRawSignature xs ds rs)
  @0 target : RawSignatureScoped (MkRawSignature ys ds rs)
  target = Extend.signature p ds rs sc fresh
  module M = Map p ds rs
  module T = Typing.Lift p ds rs (scopedSigOf sc) (scopedSigOf target)
  module X = Raw p ds rs sc fresh
  module D = Bodies.Grow p ds rs sc fresh
  module A = T.A
  module C = T.C
  module U = T.U
  module H = Tables p ds rs (scopedSigOf sc) (scopedSigOf target) (scopedEqOf sc) (scopedEqOf target)
  open module @0 G = Globals src
  variable
    @0 α : Scope Name

-- Only conversion and unification restrictions survive. In particular
-- references and declaration uses impose no field or lookup equations.
@0 Needed : ∀ {Γ : Context {{src}} α} {u a} → A.TyTerm Γ u a → Set
@0 SpineNeeds : ∀ {@0 r} {Γ : Context {{src}} α} {us : TermS {{src}} α r} {Δ} →
  A.TyTermS Γ us Δ → Set
@0 BranchNeeds : ∀ {@0 x d cs} {Γ : Context {{src}} α} {ps is u}
  {a : Type {{src}} (α ◂▸ dataIxScope d ▸ x)} {bs : Branches {{src}} α d cs} →
  A.TyBranches {x = x} Γ {d = d} (sigData {{src}} (scopedSigOf sc) d) ps is u a bs → Set
@0 ArmNeeds : ∀ {@0 x d c} {Γ : Context {{src}} α} {ps is u}
  {a : Type {{src}} (α ◂▸ dataIxScope d ▸ x)} {b : Branch {{src}} α {d = d} c} →
  A.TyBranch {x = x} Γ {d = d} (sigData {{src}} (scopedSigOf sc) d) ps is u a b → Set
SpineNeeds A.TyNil = ⊤
SpineNeeds (A.TyCons d ds′) = Needed d × SpineNeeds ds′
BranchNeeds A.TyBsNil = ⊤
BranchNeeds (A.TyBsCons b bs) = ArmNeeds b × BranchNeeds bs
ArmNeeds (A.TyBBranch _ _ t) = Needed t
ArmNeeds (A.TyBBranchRed _ _ _ t) = Needed t
ArmNeeds (A.TyBAbsurdRed _ _ _ _) = ⊤
ArmNeeds (A.TyBBranchUnify _ _ z t) = U.Steps z × Needed t
ArmNeeds (A.TyBAbsurd _ z) = U.Stops z
Needed A.TyTVar = ⊤
Needed A.TyDef = ⊤
Needed (A.TyData a b) = SpineNeeds a × SpineNeeds b
Needed (A.TyRec a) = SpineNeeds a
Needed (A.TyDataCon a) = SpineNeeds a
Needed (A.TyRecCon a) = SpineNeeds a
Needed (A.TyLam b) = Needed b
Needed (A.TyApp f v) = Needed f × Needed v
Needed (A.TyCase _ m bs u) = Needed m × (BranchNeeds bs × Needed u)
Needed (A.TyProj _ _ d) = Needed d
Needed (A.TyPi i j a b) = Needed i × (Needed j × (Needed a × Needed b))
Needed (A.TyType i) = Needed i
Needed (A.TyProp i) = Needed i
Needed (A.TySSet i) = Needed i
Needed A.TyInf = ⊤
Needed A.TyPropInf = ⊤
Needed A.TySSetInf = ⊤
Needed A.TyLevel = ⊤
Needed A.TyLZero = ⊤
Needed (A.TyLSuc i) = Needed i
Needed (A.TyLMax i j) = Needed i × Needed j
Needed (A.TyPrimTy _) = ⊤
Needed (A.TyLit _) = ⊤
Needed (A.TyLet a b) = Needed a × Needed b
Needed (A.TyAnn i a u) = Needed i × (Needed a × Needed u)
Needed (A.TyConv u c) = Needed u × C.Types c

-- Share the same traversal between clients of the two raw typing APIs.
module With (@0 Allowed : (@0 α : Scope Name) → Slot xs → Set)
  (@0 stable : ∀ {@0 α} f → Allowed α f → T.Lookup α f)
  (@0 at-slot : (@0 α : Scope Name) → (f : Slot xs) → Allowed α f) where
  private module R = T.Over Allowed stable
  @0 supply : ∀ {Γ : Context {{src}} α} {u a} → (d : A.TyTerm Γ u a) → Needed d → R.Supported d
  @0 spine : ∀ {@0 r} {Γ : Context {{src}} α} {us : TermS {{src}} α r} {Δ} →
    (d : A.TyTermS Γ us Δ) → SpineNeeds d → R.Spine d
  @0 branches : ∀ {@0 x d cs} {Γ : Context {{src}} α} {ps is u}
    {a : Type {{src}} (α ◂▸ dataIxScope d ▸ x)} {bs : Branches {{src}} α d cs} →
    (e : A.TyBranches {x = x} Γ {d = d} (sigData {{src}} (scopedSigOf sc) d) ps is u a bs) → BranchNeeds e → R.Arms e
  @0 arm : ∀ {@0 x d c} {Γ : Context {{src}} α} {ps is u}
    {a : Type {{src}} (α ◂▸ dataIxScope d ▸ x)} {b : Branch {{src}} α {d = d} c} →
    (e : A.TyBranch {x = x} Γ {d = d} (sigData {{src}} (scopedSigOf sc) d) ps is u a b) → ArmNeeds e → R.Arm e
  spine A.TyNil _ = tt
  spine (A.TyCons d ds′) (i , j) = supply d i , spine ds′ j
  branches A.TyBsNil _ = tt
  branches (A.TyBsCons b bs) (i , j) = arm b i , branches bs j
  arm {d = d} (A.TyBBranch c _ t) i = H.con d c , supply t i
  arm (A.TyBBranchRed _ _ _ t) i = supply t i
  arm (A.TyBAbsurdRed _ _ _ _) _ = tt
  arm {d = d} (A.TyBBranchUnify c _ z t) (j , i) = H.datatype d , H.con d c , j , supply t i
  arm {d = d} (A.TyBAbsurd c z) i = H.datatype d , H.con d c , i
  supply A.TyTVar _ = tt
  supply {α} (A.TyDef {f}) _ = at-slot α f
  supply (A.TyData {d} a b) (i , j) = H.datatype d , spine a i , spine b j
  supply (A.TyRec {r} a) i = fst (H.record-fields r) , spine a i
  supply (A.TyDataCon {d} {c} a) i = H.con d c , spine a i
  supply (A.TyRecCon {r} a) i = snd (H.record-fields r) , spine a i
  supply (A.TyLam b) i = supply b i
  supply (A.TyApp f v) (i , j) = supply f i , supply v j
  supply (A.TyCase {d = d} _ m bs u) (i , j , k) = H.datatype d , supply m i , branches bs j , supply u k
  supply (A.TyProj {r} _ _ d) i = snd (snd (H.record-fields r)) , supply d i
  supply (A.TyPi a b c d) (i , j , k , l) = supply a i , supply b j , supply c k , supply d l
  supply (A.TyType i) j = supply i j
  supply (A.TyProp i) j = supply i j
  supply (A.TySSet i) j = supply i j
  supply A.TyInf _ = tt
  supply A.TyPropInf _ = tt
  supply A.TySSetInf _ = tt
  supply A.TyLevel _ = tt
  supply A.TyLZero _ = tt
  supply (A.TyLSuc i) j = supply i j
  supply (A.TyLMax i j) (k , l) = supply i k , supply j l
  supply (A.TyPrimTy _) _ = tt
  supply (A.TyLit _) _ = tt
  supply (A.TyLet a b) (i , j) = supply a i , supply b j
  supply (A.TyAnn a b c) (i , j , k) = supply a i , supply b j , supply c k
  supply (A.TyConv u _) (i , j) = supply u i , j


open With (λ _ _ → ⊤) (λ f _ → D.lookup-type f (D.declared f)) (λ _ _ → tt) public

module Declared = With (λ _ f → D.Declared f) (λ f h → D.lookup-type f h) (λ _ f → D.declared f)

@0 reuse : ∀ {Γ : Context {{src}} α} {u a} (d : A.TyTerm Γ u a) →
  Needed d → T.B.TyTerm (M.context Γ) (M.term u) (M.ty a)
reuse d i = X.reuse-automatic d (supply d i)

-- Carry the public judgment's separate result formation derivation through
-- the same extension. A raw conversion alone cannot supply this derivation.
module Source = Regular {{src}} {{scopedSigOf sc}}
module Target = Regular {{SC.buildGlobals (MkRawSignature ys ds rs)}} {{scopedSigOf target}}

opaque
  unfolding Map.term
  @0 regular : ∀ {Γ : Context {{src}} α} {u a}
    (d : Source._⊢ʳ_∶_ Γ u a) → Needed (fst d) → Needed (snd d) →
    Target._⊢ʳ_∶_ (M.context Γ) (M.term u) (M.ty a)
  regular {Γ = Γ} {a = El s b} (d , form) i j =
    reuse d i , subst0 (T.B.TyTerm (M.context Γ) (M.term b)) (T.universe s) (reuse form j)
