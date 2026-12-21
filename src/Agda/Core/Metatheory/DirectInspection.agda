{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Metatheory.CoreTypingMetatheory
  using (DirectTy; DirectTyS; DirectTyBranch; DirectTyBranches)

module Agda.Core.Metatheory.DirectInspection
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 α : Scope Name
  @0 rβ : RScope Name

private
  infixr 4 _and-dec_
  @0 _and-dec_ : ∀ {A B : Set} → Dec A → Dec B → Dec (Σ A (λ _ → B))
  (False ⟨ f ⟩) and-dec _ = False ⟨ (λ where (x , _) → f x) ⟩
  (True ⟨ _ ⟩) and-dec (False ⟨ g ⟩) = False ⟨ (λ where (_ , y) → g y) ⟩
  (True ⟨ x ⟩) and-dec (True ⟨ y ⟩) = True ⟨ (x , y) ⟩

-- Decide directness of this derivation. A negative answer rules out
-- this weakening witness, without ruling out other typing derivations.
@0 decideDirectTy       : {Γ : Context α} {u : Term α} {a : Type α} → (h : Γ ⊢ u ∶ a) → Dec (DirectTy h)
@0 decideDirectTyS      : {Γ : Context α} {us : TermS α rβ} {tel : Telescope α rβ} → (h : Γ ⊢ˢ us ∶ tel) → Dec (DirectTyS h)
@0 decideDirectTyBranch : {@0 d : NameData} {@0 x : Name} {Γ : Context α} {dt : Datatype d}
                    {ps : TermS α (dataParScope d)} {ixs : TermS α (dataIxScope d)}
                    {u : Term α} {rt : Type (α ◂▸ dataIxScope d ▸ x)}
                    {@0 c : NameDataCon d} {b : Branch α c}
                  → (h : TyBranch Γ dt ps ixs u rt b) → Dec (DirectTyBranch h)
@0 decideDirectTyBranches : {@0 d : NameData} {@0 x : Name} {Γ : Context α} {dt : Datatype d}
                      {ps : TermS α (dataParScope d)} {ixs : TermS α (dataIxScope d)}
                      {u : Term α} {rt : Type (α ◂▸ dataIxScope d ▸ x)}
                      {@0 cs : RScope (NameDataCon d)} {bs : Branches α d cs}
                    → (h : TyBranches Γ dt ps ixs u rt bs) → Dec (DirectTyBranches h)

decideDirectTy TyTVar = True ⟨ tt ⟩
decideDirectTy TyDef = True ⟨ tt ⟩
decideDirectTy (TyData tp ti) = decideDirectTyS tp and-dec decideDirectTyS ti
decideDirectTy (TyRec tp) = decideDirectTyS tp
decideDirectTy (TyDataCon tu) = decideDirectTyS tu
decideDirectTy (TyRecCon ta) = decideDirectTyS ta
decideDirectTy (TyLam tu) = decideDirectTy tu
decideDirectTy (TyApp tu tv) = decideDirectTy tu and-dec decideDirectTy tv
decideDirectTy (TyCase _ tm tbs tu) = decideDirectTy tm and-dec decideDirectTyBranches tbs and-dec decideDirectTy tu
decideDirectTy (TyProj _ _ tr) = decideDirectTy tr
decideDirectTy (TyPi lu lv tu tv) = decideDirectTy lu and-dec decideDirectTy lv and-dec decideDirectTy tu and-dec decideDirectTy tv
decideDirectTy (TyType tl) = decideDirectTy tl
decideDirectTy (TyProp tl) = decideDirectTy tl
decideDirectTy (TySSet tl) = decideDirectTy tl
decideDirectTy TyInf = True ⟨ tt ⟩
decideDirectTy TyPropInf = True ⟨ tt ⟩
decideDirectTy TySSetInf = True ⟨ tt ⟩
decideDirectTy TyLevel = True ⟨ tt ⟩
decideDirectTy TyLZero = True ⟨ tt ⟩
decideDirectTy (TyLSuc tu) = decideDirectTy tu
decideDirectTy (TyLMax tu tv) = decideDirectTy tu and-dec decideDirectTy tv
decideDirectTy (TyPrimTy _) = True ⟨ tt ⟩
decideDirectTy (TyLit _) = True ⟨ tt ⟩
decideDirectTy (TyLet tu tv) = decideDirectTy tu and-dec decideDirectTy tv
decideDirectTy (TyAnn dl ta tu) = decideDirectTy dl and-dec (decideDirectTy ta and-dec decideDirectTy tu)
decideDirectTy (TyConv tu _) = decideDirectTy tu

decideDirectTyS TyNil = True ⟨ tt ⟩
decideDirectTyS (TyCons tu tus) = decideDirectTy tu and-dec decideDirectTyS tus

decideDirectTyBranch (TyBBranch _ _ tr) = decideDirectTy tr
decideDirectTyBranch (TyBBranchRed _ _ _ tr) = decideDirectTy tr
decideDirectTyBranch (TyBAbsurdRed _ _ _ _) = True ⟨ tt ⟩
decideDirectTyBranch (TyBBranchUnify _ _ _ _) = False ⟨ (λ ()) ⟩
decideDirectTyBranch (TyBAbsurd _ _) = False ⟨ (λ ()) ⟩

decideDirectTyBranches TyBsNil = True ⟨ tt ⟩
decideDirectTyBranches (TyBsCons tb tbs) = decideDirectTyBranch tb and-dec decideDirectTyBranches tbs
