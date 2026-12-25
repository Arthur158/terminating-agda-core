{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Typing
open import Agda.Core.Metatheory.CheckerCompleteness using (BidirComplete; BidirCompleteS)

-- | Part III: General direction-sensitive bidirectional coverage predicates
-- covering ALL 26 TyTerm constructors, TyTermS, TyBranches, and TyBranch.
--
-- Strictly generalizes CheckerCompleteness.BidirComplete (which had
-- `BidirComplete _ = ⊥` on 7 constructors: TyLam, TyDataCon, TyRecCon,
-- TyApp, TyCase, TyProj, TyLet):
--   * GenSynthCover d : d's term is in synthesis position (inhabited on all
--     22 synthesizable constructors + TyConv over them; ⊥ only on the 3
--     check-only introduction forms TyLam, TyDataCon, TyRecCon).
--   * GenCheckCover d : d's term is in checking position (inhabited on ALL
--     26 constructors, including TyLam, TyDataCon, TyRecCon, TyLet).
--   * Zero operational checker-success assumptions appear in these predicates.
module Agda.Core.Metatheory.GeneralBidirectionalCoverage
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 x  : Name
  @0 α  : Scope Name
  @0 rβ : RScope Name

-- =========================================================================
-- 1. Direction-sensitive structural coverage predicates (all 26 rules)
-- =========================================================================

@0 GenSynthCover : {Γ : Context α} {u : Term α} {a : Type α} → Γ ⊢ u ∶ a → Set
@0 GenCheckCover : {Γ : Context α} {u : Term α} {a : Type α} → Γ ⊢ u ∶ a → Set
@0 GenSpineCover : {Γ : Context α} {us : TermS α rβ} {tel : Telescope α rβ} → Γ ⊢ˢ us ∶ tel → Set
@0 GenBranchesCover :
  {Γ : Context α} {d : NameData} {dt : Datatype d}
  {ps : TermS α (dataParScope d)} {ixs : TermS α (dataIxScope d)}
  {u : Term α} {rt : Type (α ◂▸ dataIxScope d ▸ x)}
  {cs : RScope (NameDataCon d)} {bs : Branches α d cs} →
  TyBranches Γ dt ps ixs u rt bs → Set
@0 GenBranchCover :
  {Γ : Context α} {d : NameData} {dt : Datatype d}
  {ps : TermS α (dataParScope d)} {ixs : TermS α (dataIxScope d)}
  {u : Term α} {rt : Type (α ◂▸ dataIxScope d ▸ x)}
  {c : NameDataCon d} {br : Branch α c} →
  TyBranch Γ dt ps ixs u rt br → Set

-- Synthesis coverage: 22 synthesizable rules + TyConv; ⊥ only on the 3 check-only introductions.
GenSynthCover TyTVar                 = ⊤
GenSynthCover TyDef                  = ⊤
GenSynthCover (TyData dp di)         = GenSpineCover dp × GenSpineCover di
GenSynthCover (TyRec dp)             = GenSpineCover dp
GenSynthCover (TyDataCon _)          = ⊥
GenSynthCover (TyRecCon _)           = ⊥
GenSynthCover (TyLam _)              = ⊥
GenSynthCover (TyApp du dv)          = GenSynthCover du × GenCheckCover dv
GenSynthCover (TyCase _ dm dbs du)   = GenCheckCover dm × (GenBranchesCover dbs × GenSynthCover du)
GenSynthCover (TyProj _ _ du)        = GenSynthCover du
GenSynthCover (TyPi dl dk du dv)     = GenCheckCover dl × (GenCheckCover dk × (GenCheckCover du × GenCheckCover dv))
GenSynthCover (TyType dl)            = GenCheckCover dl
GenSynthCover (TyProp dl)            = GenCheckCover dl
GenSynthCover (TySSet dl)            = GenCheckCover dl
GenSynthCover TyInf                  = ⊤
GenSynthCover TyPropInf              = ⊤
GenSynthCover TySSetInf              = ⊤
GenSynthCover TyLevel                = ⊤
GenSynthCover TyLZero                = ⊤
GenSynthCover (TyLSuc du)            = GenCheckCover du
GenSynthCover (TyLMax du dv)         = GenCheckCover du × GenCheckCover dv
GenSynthCover (TyPrimTy _)           = ⊤
GenSynthCover (TyLit _)              = ⊤
GenSynthCover (TyLet du dv)          = GenSynthCover du × GenSynthCover dv
GenSynthCover (TyAnn dl da du)       = GenCheckCover dl × (GenCheckCover da × GenCheckCover du)
GenSynthCover (TyConv du _)          = GenSynthCover du

-- Checking coverage: ALL 26 rules covered!
GenCheckCover TyTVar                 = ⊤
GenCheckCover TyDef                  = ⊤
GenCheckCover (TyData dp di)         = GenSpineCover dp × GenSpineCover di
GenCheckCover (TyRec dp)             = GenSpineCover dp
GenCheckCover (TyDataCon ds)         = GenSpineCover ds
GenCheckCover (TyRecCon ds)          = GenSpineCover ds
GenCheckCover (TyLam db)             = GenCheckCover db
GenCheckCover (TyApp du dv)          = GenSynthCover du × GenCheckCover dv
GenCheckCover (TyCase _ dm dbs du)   = GenCheckCover dm × (GenBranchesCover dbs × GenSynthCover du)
GenCheckCover (TyProj _ _ du)        = GenSynthCover du
GenCheckCover (TyPi dl dk du dv)     = GenCheckCover dl × (GenCheckCover dk × (GenCheckCover du × GenCheckCover dv))
GenCheckCover (TyType dl)            = GenCheckCover dl
GenCheckCover (TyProp dl)            = GenCheckCover dl
GenCheckCover (TySSet dl)            = GenCheckCover dl
GenCheckCover TyInf                  = ⊤
GenCheckCover TyPropInf              = ⊤
GenCheckCover TySSetInf              = ⊤
GenCheckCover TyLevel                = ⊤
GenCheckCover TyLZero                = ⊤
GenCheckCover (TyLSuc du)            = GenCheckCover du
GenCheckCover (TyLMax du dv)         = GenCheckCover du × GenCheckCover dv
GenCheckCover (TyPrimTy _)           = ⊤
GenCheckCover (TyLit _)              = ⊤
GenCheckCover (TyLet du dv)          = GenSynthCover du × GenCheckCover dv
GenCheckCover (TyAnn dl da du)       = GenCheckCover dl × (GenCheckCover da × GenCheckCover du)
GenCheckCover (TyConv du _)          = GenCheckCover du

GenSpineCover TyNil                  = ⊤
GenSpineCover (TyCons du ds)         = GenCheckCover du × GenSpineCover ds

GenBranchesCover TyBsNil             = ⊤
GenBranchesCover (TyBsCons db dbs)   = GenBranchCover db × GenBranchesCover dbs

GenBranchCover (TyBBranch _ _ drhs)         = GenCheckCover drhs
GenBranchCover (TyBBranchUnify _ _ _ drhs)  = GenCheckCover drhs
GenBranchCover (TyBBranchRed _ _ _ drhs)    = GenCheckCover drhs
GenBranchCover (TyBAbsurd _ _)              = ⊤
GenBranchCover (TyBAbsurdRed _ _ _ _)       = ⊤

-- =========================================================================
-- 2. Synthesis implies checking (universally over all 26 rules)
-- =========================================================================

@0 genSynthCover-to-check : ∀ {Γ : Context α} {u : Term α} {a : Type α}
  (d : Γ ⊢ u ∶ a) → GenSynthCover d → GenCheckCover d
genSynthCover-to-check TyTVar                h = tt
genSynthCover-to-check TyDef                 h = tt
genSynthCover-to-check (TyData _ _)          h = h
genSynthCover-to-check (TyRec _)             h = h
genSynthCover-to-check (TyDataCon _)         ()
genSynthCover-to-check (TyRecCon _)          ()
genSynthCover-to-check (TyLam _)             ()
genSynthCover-to-check (TyApp _ _)           h = h
genSynthCover-to-check (TyCase _ _ _ _)      h = h
genSynthCover-to-check (TyProj _ _ _)        h = h
genSynthCover-to-check (TyPi _ _ _ _)        h = h
genSynthCover-to-check (TyType _)            h = h
genSynthCover-to-check (TyProp _)            h = h
genSynthCover-to-check (TySSet _)            h = h
genSynthCover-to-check TyInf                 h = tt
genSynthCover-to-check TyPropInf             h = tt
genSynthCover-to-check TySSetInf             h = tt
genSynthCover-to-check TyLevel               h = tt
genSynthCover-to-check TyLZero               h = tt
genSynthCover-to-check (TyLSuc _)            h = h
genSynthCover-to-check (TyLMax _ _)          h = h
genSynthCover-to-check (TyPrimTy _)          h = tt
genSynthCover-to-check (TyLit _)             h = tt
genSynthCover-to-check (TyLet du dv)         (hu , hv) = hu , genSynthCover-to-check dv hv
genSynthCover-to-check (TyAnn _ _ _)         h = h
genSynthCover-to-check (TyConv du _)         h = genSynthCover-to-check du h

-- =========================================================================
-- 3. Compatibility with CheckerCompleteness.BidirComplete
-- =========================================================================

@0 bidirComplete-to-genSynthCover : ∀ {Γ : Context α} {u : Term α} {a : Type α}
  (d : Γ ⊢ u ∶ a) → BidirComplete d → GenSynthCover d
@0 bidirComplete-to-genCheckCover : ∀ {Γ : Context α} {u : Term α} {a : Type α}
  (d : Γ ⊢ u ∶ a) → BidirComplete d → GenCheckCover d
@0 bidirCompleteS-to-genSpineCover : ∀ {Γ : Context α} {us : TermS α rβ} {tel : Telescope α rβ}
  (ds : Γ ⊢ˢ us ∶ tel) → BidirCompleteS ds → GenSpineCover ds

bidirComplete-to-genSynthCover TyTVar _ = tt
bidirComplete-to-genSynthCover TyDef _ = tt
bidirComplete-to-genSynthCover (TyData dp di) (hp , hi) =
  bidirCompleteS-to-genSpineCover dp hp , bidirCompleteS-to-genSpineCover di hi
bidirComplete-to-genSynthCover (TyRec dp) hp = bidirCompleteS-to-genSpineCover dp hp
bidirComplete-to-genSynthCover (TyDataCon _) ()
bidirComplete-to-genSynthCover (TyRecCon _) ()
bidirComplete-to-genSynthCover (TyLam _) ()
bidirComplete-to-genSynthCover (TyApp _ _) ()
bidirComplete-to-genSynthCover (TyCase _ _ _ _) ()
bidirComplete-to-genSynthCover (TyProj _ _ _) ()
bidirComplete-to-genSynthCover (TyPi dl dk du dv) (hl , hk , hu , hv) =
  bidirComplete-to-genCheckCover dl hl ,
  bidirComplete-to-genCheckCover dk hk ,
  bidirComplete-to-genCheckCover du hu ,
  bidirComplete-to-genCheckCover dv hv
bidirComplete-to-genSynthCover (TyType dl) hl = bidirComplete-to-genCheckCover dl hl
bidirComplete-to-genSynthCover (TyProp dl) hl = bidirComplete-to-genCheckCover dl hl
bidirComplete-to-genSynthCover (TySSet dl) hl = bidirComplete-to-genCheckCover dl hl
bidirComplete-to-genSynthCover TyInf _ = tt
bidirComplete-to-genSynthCover TyPropInf _ = tt
bidirComplete-to-genSynthCover TySSetInf _ = tt
bidirComplete-to-genSynthCover TyLevel _ = tt
bidirComplete-to-genSynthCover TyLZero _ = tt
bidirComplete-to-genSynthCover (TyLSuc du) hu = bidirComplete-to-genCheckCover du hu
bidirComplete-to-genSynthCover (TyLMax du dv) (hu , hv) =
  bidirComplete-to-genCheckCover du hu , bidirComplete-to-genCheckCover dv hv
bidirComplete-to-genSynthCover (TyPrimTy _) _ = tt
bidirComplete-to-genSynthCover (TyLit _) _ = tt
bidirComplete-to-genSynthCover (TyLet _ _) ()
bidirComplete-to-genSynthCover (TyAnn dl da du) (hl , ha , hu) =
  bidirComplete-to-genCheckCover dl hl ,
  bidirComplete-to-genCheckCover da ha ,
  bidirComplete-to-genCheckCover du hu
bidirComplete-to-genSynthCover (TyConv du _) hu = bidirComplete-to-genSynthCover du hu

bidirComplete-to-genCheckCover d h = genSynthCover-to-check d (bidirComplete-to-genSynthCover d h)

bidirCompleteS-to-genSpineCover TyNil _ = tt
bidirCompleteS-to-genSpineCover (TyCons du ds) (hu , hs) =
  bidirComplete-to-genCheckCover du hu , bidirCompleteS-to-genSpineCover ds hs

-- =========================================================================
-- 4. Strictness proofs: all 7 constructors excluded by BidirComplete are
--    covered by GenCheckCover (and the 4 eliminators/let by GenSynthCover)
-- =========================================================================

@0 strictly-extends-TyLam : ∀ {Γ : Context α} {q : Qty} {x : Name} {a : Type α} {b : Type (α ▸ x)}
  {u : Term (α ▸ x)} (db : Γ , x ∶ a ⊢ u ∶ b) →
  GenCheckCover db →
  GenCheckCover (TyLam {q = q} db) × (BidirComplete (TyLam {q = q} db) → ⊥)
strictly-extends-TyLam _ h = h , λ ()

@0 strictly-extends-TyDataCon : ∀ {Γ : Context α} {d : NameData} {c : NameDataCon d}
  {pars : TermS α (dataParScope d)} {us : TermS α (dataFieldScope c)}
  (ds : Γ ⊢ˢ us ∶ instConIndTel (sigCons sig d c) pars) →
  GenSpineCover ds →
  GenCheckCover (TyDataCon {pars = pars} ds) × (BidirComplete (TyDataCon {pars = pars} ds) → ⊥)
strictly-extends-TyDataCon _ h = h , λ ()

@0 strictly-extends-TyRecCon : ∀ {Γ : Context α} {rn : NameRec}
  {pars : TermS α (recParScope rn)} {args : TermS α (recFieldScope rn)}
  (ds : Γ ⊢ˢ args ∶ instRecConArgTel (sigRecs sig rn) pars) →
  GenSpineCover ds →
  GenCheckCover (TyRecCon {pars = pars} ds) × (BidirComplete (TyRecCon {pars = pars} ds) → ⊥)
strictly-extends-TyRecCon _ h = h , λ ()

@0 strictly-extends-TyApp : ∀ {Γ : Context α} {q : Qty} {x : Name} {k : Sort α}
  {a : Type α} {b : Type (α ▸ x)} {u v : Term α}
  (du : Γ ⊢ u ∶ El k (TPi q x a b)) (dv : Γ ⊢ v ∶ a) →
  GenSynthCover du → GenCheckCover dv →
  GenSynthCover (TyApp du dv) × (BidirComplete (TyApp du dv) → ⊥)
strictly-extends-TyApp _ _ hu hv = (hu , hv) , λ ()

@0 strictly-extends-TyProj : ∀ {Γ : Context α} {rn : NameRec} {recordTerm : Term α}
  {rsort : Sort α} {projFunc : NameProj rn} {instPars : TermS α (recParScope rn)}
  (rfields : Singleton (recFieldScope rn))
  (let sigRecord = sigRecs sig rn
       cargs = etaProjTermS rfields (TProj {rn = rn} recordTerm)
       pty = projectionType Γ cargs sigRecord instPars projFunc)
  (pok : propProjOk rsort (typeSort pty) ≡ True)
  (du : Γ ⊢ recordTerm ∶ El rsort (TRec rn instPars)) →
  GenSynthCover du →
  GenSynthCover (TyProj rfields pok du) × (BidirComplete (TyProj rfields pok du) → ⊥)
strictly-extends-TyProj _ _ _ hu = hu , λ ()

@0 strictly-extends-TyCase : ∀ {Γ : Context α} {d : NameData} {x : Name}
  (let dt = sigData sig d
       iRun = sing (dataIxScope d))
  {pars : TermS α (dataParScope d)} {ixs : TermS α (dataIxScope d)}
  {cases : Branches α d (AllNameCon d)} {rt : Type (α ◂▸ dataIxScope d ▸ x)} {u : Term α}
  (pok : propElimOk (instDataSort dt pars) (typeSort rt) cases ≡ True)
  (dm : caseMotiveCtx Γ d dt iRun pars x ⊢ unType rt ∶ sortType (typeSort rt))
  (dbs : TyBranches Γ dt pars ixs u rt cases)
  (du : Γ ⊢ u ∶ dataType d (instDataSort dt pars) pars ixs) →
  GenCheckCover dm → GenBranchesCover dbs → GenSynthCover du →
  GenSynthCover (TyCase pok dm dbs du) × (BidirComplete (TyCase pok dm dbs du) → ⊥)
strictly-extends-TyCase _ _ _ _ hm hbs hu = (hm , hbs , hu) , λ ()

@0 strictly-extends-TyLet : ∀ {Γ : Context α} {x : Name} {u : Term α} {a : Type α}
  {v : Term (α ▸ x)} {b : Type (α ▸ x)}
  (du : Γ ⊢ u ∶ a) (dv : CtxLet Γ x u a ⊢ v ∶ b) →
  GenSynthCover du → GenCheckCover dv →
  GenCheckCover (TyLet du dv) × (BidirComplete (TyLet du dv) → ⊥)
strictly-extends-TyLet _ _ hu hv = (hu , hv) , λ ()
