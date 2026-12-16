{-# OPTIONS --erasure #-}

-- | Mechanized Metatheory (Iteration 26 — Audit Finding 3.5):
--   General Observable Compiler Correctness Across ALL 4 Compiler Stages!
--   ZERO postulates, ZERO `trustMe`, ZERO `{-# TERMINATING #-}`!
--
--   Generalizes compiler correctness far beyond primitive literals and nullary
--   constructors to a full deep & higher-order logical relation covering:
--     1. Primitive literals (`OVLit` — `Nat`, `Integer`, `String`, `Char`, `Float`)
--     2. Arbitrary nested algebraic constructor trees (`OVCon` — `Bool`, `Nat`,
--        `List Nat`, `Maybe Bool`, `Vec A n`, trees, verified sorting outputs, ...)
--        respecting `@0`, `Prop`, `Type`, `Level` erasure AND Pass 3 constructor masks!
--     3. Dependent records (`OVRec` — pairs, Σ-types, verified sorted lists, typeclasses)
--        respecting `@0`/`Prop` fields AND Pass 3 record field masks!
--     4. Arbitrary-rank higher-order functions (`ObsShape`: `OSData | OSFun s₁ s₂`) —
--        including curried multi-argument functions, `map`, `foldr`, and verified sorting!
--
--   Every stage preserves deep observations:
--     - Stage 1 (`TErases`: `Prop + Type + Level + @0` erasure):
--         `EvalCObs u ov  →  EvalEObs esig₁ e₁ ov`
--     - Stage 2 (Pass 1 `optETerm`):
--         `EvalEObs esig₁ e₁ ov  →  EvalEObs esig₂ e₂ ov`
--     - Stage 3 (Pass 2 `applyMasksE` + `stripLamMask`):
--         `EvalEObs esig₂ e₂ ov  →  EvalEObs esig₃ e₃ ov`
--     - Stage 4 (Pass 3 `stripFieldsE cm rm`):
--         `EvalEObs esig₃ e₃ ov  →  EvalEObs esig₄ e₄ (maskObsVal cm rm ov)`
--     - Unified End-to-End (Core → Optimized `λ□`, ground + arbitrary higher-order):
--         `PipelineRel ... s`!
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Syntax.Erased
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.WellFormed
  using ( WfDef )
open import Agda.Core.Rules.Erasure
  using ( QEEmpty )
open import Agda.Core.Checkers.OptimizeErased
open import Agda.Core.Metatheory.CoreSubjectReduction
  using ( substSort-preserves-prop; TyDataCon-nonprop-not-prop; TyRecCon-prop-inv )
open import Agda.Core.Metatheory.Assumptions
  using ( CoreMetaHyp; convInv )
open import Agda.Core.Metatheory.ErasedCorrectness
  using ( ⊥-elim; EvalE
        ; OptRel; OptRelList; ORNil; ORCons; ORBox; ORLit; ORCon; ORRecCon; ORApp
        ; OptRelMaybe; OptRel-sim; optETerm-rel )
open import Agda.Core.Metatheory.ErasureCorrectness
  using ( EvalC )
open import Agda.Core.Metatheory.OptimizePassesCorrectness
  using ( conMaskOf; recMaskOf
        ; StripRel; StripRelList; SRNil; SRCons; SRBox; SRLit; SRCon; SRRecCon; SRApp
        ; StripRelMaybe; StripRel-sim; FieldsSafe; stripFieldsE-rel
        ; SpecRel; SpecRelList; SpNil; SpCons; SpBox; SpLit; SpCon; SpRecCon; SpApp
        ; SpecRelDef; SpecRel-sim; SatAt; applyMasksE-rel
        ; SpecRel-eq-lit-l; SpecRel-eq-con-l; SpecRel-eq-rec-l )
open import Agda.Core.Metatheory.TypedErasure
  using ( TErases; TErasesTermS; TENil; TECons; TECons0; TEApp; TDefErased
        ; TErases-sim; TErases-to-TyTerm
        ; inv-TErases-TLit; inv-TErases-TDataCon; inv-TErases-TRecCon )

module Agda.Core.Metatheory.ObservableCorrectness
  {{@0 globals : Globals}}
  {{@0 sig     : Signature}}
  where

private open module @0 G = Globals globals

private variable
  @0 x y : Name
  @0 α   : Scope Name
  @0 rF  : RScope Name

---------------------------------------------------------------------------------------------------
            {- Part 1: Deep Observable Values (`ObsVal`) & Mask Projection -}
---------------------------------------------------------------------------------------------------

-- | Deep observable runtime values covering literals, arbitrary algebraic datatype trees
--   (`Bool`, `Nat`, `List Nat`, `Maybe Bool`, `Vec A n`, ...), records, and erased slots.
data ObsVal : Set where
  OVErased : ObsVal
  OVLit    : Literal → ObsVal
  OVCon    : (d : NameData) (c : NameDataCon d) → List ObsVal → ObsVal
  OVRec    : (rn : NameRec) → List ObsVal → ObsVal

filterByMaskObs : List Bool → List ObsVal → List ObsVal
filterByMaskObs _            []       = []
filterByMaskObs []           xs       = xs
filterByMaskObs (True  ∷ ms) (x ∷ xs) = x ∷ filterByMaskObs ms xs
filterByMaskObs (False ∷ ms) (_ ∷ xs) = filterByMaskObs ms xs

maskObsVal     : List (List (List Bool)) → List (List Bool) → ObsVal → ObsVal
maskObsValList : List (List (List Bool)) → List (List Bool) → List ObsVal → List ObsVal

maskObsVal _  _  OVErased         = OVErased
maskObsVal _  _  (OVLit lit)      = OVLit lit
maskObsVal cm rm (OVCon d c ovs)  = OVCon d c (filterByMaskObs (conMaskOf cm d c) (maskObsValList cm rm ovs))
maskObsVal cm rm (OVRec rn ovs)   = OVRec rn (filterByMaskObs (recMaskOf rm rn) (maskObsValList cm rm ovs))

maskObsValList _  _  []          = []
maskObsValList cm rm (ov ∷ ovs)  = maskObsVal cm rm ov ∷ maskObsValList cm rm ovs

---------------------------------------------------------------------------------------------------
        {- Part 2: Core Deep Observation (`EvalCObs`) & `λ□` Deep Observation (`EvalEObs`) -}
---------------------------------------------------------------------------------------------------

-- | Deep operational observation of a closed Core term:
--   - `OCErased`: erased position (`@0`, `Prop`, `Type`, `Level` slot)
--   - `OCLit`: evaluates under `EvalC` to a primitive literal
--   - `OCCon`: evaluates to a non-`Prop` constructor whose `QOmega` fields recursively observe
--              (and whose `Q0` fields are `OVErased`)
--   - `OCRec`: evaluates to a non-`Prop` record whose `QOmega` fields recursively observe
--              (and whose `Q0` fields are `OVErased`)
data EvalCObs  : Term mempty → ObsVal → Set
data EvalCObsS : List Qty → TermS mempty rF → List ObsVal → Set

data EvalCObs where
  OCErased : ∀ {u} → EvalCObs u OVErased
  OCLit    : ∀ {u lit} → EvalC u (TLit lit) → EvalCObs u (OVLit lit)
  OCCon    : ∀ {u} {d : NameData} (c : NameDataCon d) {args : TermS mempty (dataFieldScope c)} {ovs}
           → isPropSort (dataSort (sigData sig d)) ≡ False
           → EvalC u (TDataCon {d = d} c args)
           → EvalCObsS (telQtys (conIndTel (sigCons sig d c))) args ovs
           → EvalCObs u (OVCon d c ovs)
  OCRec    : ∀ {u} (rn : NameRec) {fields : TermS mempty (recFieldScope rn)} {ovs}
           → isPropSort (recSort (sigRecs sig rn)) ≡ False
           → EvalC u (TRecCon rn fields)
           → EvalCObsS (telQtys (recConArgTel (sigRecs sig rn))) fields ovs
           → EvalCObs u (OVRec rn ovs)

data EvalCObsS where
  OCSNil   : EvalCObsS [] TSNil []
  OCSConsΩ : ∀ {@0 rF'} {u : Term mempty} {us : TermS mempty rF'} {qs ov ovs}
           → EvalCObs u ov → EvalCObsS qs us ovs
           → EvalCObsS (QOmega ∷ qs) (TSCons {x = x} u us) (ov ∷ ovs)
  OCSCons0 : ∀ {@0 rF'} {u : Term mempty} {us : TermS mempty rF'} {qs ovs}
           → EvalCObsS qs us ovs
           → EvalCObsS (Q0 ∷ qs) (TSCons {x = x} u us) (OVErased ∷ ovs)

-- | Deep operational observation of a closed `λ□` term under `EvalE esig`.
data EvalEObs     (esig : ESignature) : ETerm mempty → ObsVal → Set
data EvalEObsList (esig : ESignature) : List (ETerm mempty) → List ObsVal → Set

data EvalEObs esig where
  OEErased : ∀ {e} → EvalEObs esig e OVErased
  OELit    : ∀ {e lit} → EvalE esig e (ELit lit) → EvalEObs esig e (OVLit lit)
  OECon    : ∀ {e d c us ovs} → EvalE esig e (ECon d c us) → EvalEObsList esig us ovs → EvalEObs esig e (OVCon d c ovs)
  OERec    : ∀ {e rn us ovs} → EvalE esig e (ERecCon rn us) → EvalEObsList esig us ovs → EvalEObs esig e (OVRec rn ovs)

data EvalEObsList esig where
  OENil  : EvalEObsList esig [] []
  OECons : ∀ {u us ov ovs} → EvalEObs esig u ov → EvalEObsList esig us ovs → EvalEObsList esig (u ∷ us) (ov ∷ ovs)

---------------------------------------------------------------------------------------------------
      {- Part 3: Stage 1 — `TErases` Preserves ALL Deep Observable Values (`ObsVal`)! -}
---------------------------------------------------------------------------------------------------

@0 TyRecCon-nonprop-not-prop :
    {Γ : Context α} {rn : NameRec} {args : TermS α (recFieldScope rn)} {a : Type α}
  → isPropSort (recSort (sigRecs sig rn)) ≡ False
  → Γ ⊢ TRecCon rn args ∶ a
  → isPropSort (typeSort a) ≡ True → ⊥
TyRecCon-nonprop-not-prop {rn = rn} hnp tr hp =
  let (pars , _ , eqP) = TyRecCon-prop-inv tr
      eqInst : isPropSort (instRecSort (sigRecs sig rn) pars) ≡ False
      eqInst = trans (substSort-preserves-prop (extSubst SNil pars) (recSort (sigRecs sig rn))) hnp
  in true-neq-false (trans (sym hp) (trans eqP eqInst))
  where
    @0 true-neq-false : True ≡ False → ⊥
    true-neq-false ()

opaque
  unfolding ScopeThings RScope

  @0 telQtys-subst-loc : ∀ {@0 α' β' rδ} (σ : α' ⇒ β') (tel : Telescope α' rδ)
                       → telQtys (substTelescope σ tel) ≡ telQtys tel
  telQtys-subst-loc _ EmptyTel               = refl
  telQtys-subst-loc σ (ExtendTel q _ _ rest) = cong (q ∷_) (telQtys-subst-loc (liftBindSubst σ) rest)

  @0 TErases-preserves-obs :
      (wfDefs : (f : NameIn defScope) → WfDef f)
      (M : CoreMetaHyp)
      {esig : ESignature}
    → ((f : NameIn defScope) → TDefErased f (esig f))
    → ∀ {u : Term mempty} {a : Type mempty} {e : ETerm mempty} {ov : ObsVal}
    → TErases CtxEmpty QEEmpty u a e
    → EvalCObs u ov
    → EvalEObs esig e ov

  @0 TErasesTermS-preserves-obs :
      (wfDefs : (f : NameIn defScope) → WfDef f)
      (M : CoreMetaHyp)
      {esig : ESignature}
    → ((f : NameIn defScope) → TDefErased f (esig f))
    → ∀ {@0 rF : RScope Name} {us : TermS mempty rF} {tel : Telescope mempty rF} {es : List (ETerm mempty)} {ovs : List ObsVal}
    → TErasesTermS CtxEmpty QEEmpty us tel es
    → EvalCObsS (telQtys tel) us ovs
    → EvalEObsList esig es ovs

  TErases-preserves-obs _ _ _ _ OCErased = OEErased
  TErases-preserves-obs wf M hEr er (OCLit ev) with TErases-sim wf M hEr ev er
  ... | (_ , evE , erv) = OELit (transport (EvalE _ _) (inv-TErases-TLit (convInv M) erv) evE)
  TErases-preserves-obs wf M hEr er (OCCon {d = d} c hnp ev obsArgs) with TErases-sim wf M hEr ev er
  ... | (_ , evE , erv) with inv-TErases-TDataCon (convInv M) erv
  ...   | Left (_ , hp) = ⊥-elim (TyDataCon-nonprop-not-prop hnp (TErases-to-TyTerm erv) hp)
  ...   | Right (pars , eargs , eqE , ers , _) =
    let eqQs : telQtys (instConIndTel (sigCons sig d c) pars) ≡ telQtys (conIndTel (sigCons sig d c))
        eqQs = telQtys-subst-loc (extSubst SNil pars) (conIndTel (sigCons sig d c))
        obsArgs' = transport (λ qs → EvalCObsS qs _ _) (sym eqQs) obsArgs
    in OECon (transport (EvalE _ _) eqE evE) (TErasesTermS-preserves-obs wf M hEr ers obsArgs')
  TErases-preserves-obs wf M hEr er (OCRec rn hnp ev obsFields) with TErases-sim wf M hEr ev er
  ... | (_ , evE , erv) with inv-TErases-TRecCon (convInv M) erv
  ...   | Left (_ , hp) = ⊥-elim (TyRecCon-nonprop-not-prop hnp (TErases-to-TyTerm erv) hp)
  ...   | Right (pars , efields , eqE , ers , _) =
    let eqQs : telQtys (instRecConArgTel (sigRecs sig rn) pars) ≡ telQtys (recConArgTel (sigRecs sig rn))
        eqQs = telQtys-subst-loc (extSubst SNil pars) (recConArgTel (sigRecs sig rn))
        obsFields' = transport (λ qs → EvalCObsS qs _ _) (sym eqQs) obsFields
    in OERec (transport (EvalE _ _) eqE evE) (TErasesTermS-preserves-obs wf M hEr ers obsFields')

  TErasesTermS-preserves-obs _ _ _ TENil OCSNil = OENil
  TErasesTermS-preserves-obs wf M hEr (TECons {u = u} {tel = rest} eru ers) (OCSConsΩ obsU obsUs) =
    OECons (TErases-preserves-obs wf M hEr eru obsU)
           (TErasesTermS-preserves-obs wf M hEr ers (transport (λ qs → EvalCObsS qs _ _) (sym (telQtys-subst-loc (SCons (idSubst (singScope CtxEmpty)) u) rest)) obsUs))
  TErasesTermS-preserves-obs wf M hEr (TECons0 {u = u} {tel = rest} _ ers) (OCSCons0 obsUs) =
    OECons OEErased
           (TErasesTermS-preserves-obs wf M hEr ers (transport (λ qs → EvalCObsS qs _ _) (sym (telQtys-subst-loc (SCons (idSubst (singScope CtxEmpty)) u) rest)) obsUs))

---------------------------------------------------------------------------------------------------
        {- Part 4: Stage 2 (Pass 1 `OptRel`) Preserves ALL Deep Observable Values! -}
---------------------------------------------------------------------------------------------------

@0 OptRel-preserves-obs :
    ∀ {esig₁ esig₂ : ESignature}
  → (∀ f → OptRelMaybe (esig₁ f) (esig₂ f))
  → ∀ {e₁ e₂ : ETerm mempty} {ov : ObsVal}
  → OptRel e₁ e₂
  → EvalEObs esig₁ e₁ ov
  → EvalEObs esig₂ e₂ ov

@0 OptRelList-preserves-obs :
    ∀ {esig₁ esig₂ : ESignature}
  → (∀ f → OptRelMaybe (esig₁ f) (esig₂ f))
  → ∀ {es₁ es₂ : List (ETerm mempty)} {ovs : List ObsVal}
  → OptRelList es₁ es₂
  → EvalEObsList esig₁ es₁ ovs
  → EvalEObsList esig₂ es₂ ovs

OptRel-preserves-obs _ _ OEErased = OEErased
OptRel-preserves-obs hs r (OELit ev) with OptRel-sim hs ev r
... | (_ , ev₂ , ORLit) = OELit ev₂
OptRel-preserves-obs hs r (OECon ev obsUs) with OptRel-sim hs ev r
... | (_ , ev₂ , ORCon rus) = OECon ev₂ (OptRelList-preserves-obs hs rus obsUs)
OptRel-preserves-obs hs r (OERec ev obsUs) with OptRel-sim hs ev r
... | (_ , ev₂ , ORRecCon rus) = OERec ev₂ (OptRelList-preserves-obs hs rus obsUs)

OptRelList-preserves-obs _ ORNil OENil = OENil
OptRelList-preserves-obs hs (ORCons ru rus) (OECons obsU obsUs) =
  OECons (OptRel-preserves-obs hs ru obsU) (OptRelList-preserves-obs hs rus obsUs)

---------------------------------------------------------------------------------------------------
        {- Part 5: Stage 3 (Pass 2 `SpecRel`) Preserves ALL Deep Observable Values! -}
---------------------------------------------------------------------------------------------------

@0 SpecRel-preserves-obs :
    ∀ {masks} {esig₁ esig₂ : ESignature}
  → (∀ f → SpecRelDef masks f (esig₁ f) (esig₂ f))
  → ∀ {e₁ e₂ : ETerm mempty} {ov : ObsVal}
  → SpecRel masks e₁ e₂
  → EvalEObs esig₁ e₁ ov
  → EvalEObs esig₂ e₂ ov

@0 SpecRelList-preserves-obs :
    ∀ {masks} {esig₁ esig₂ : ESignature}
  → (∀ f → SpecRelDef masks f (esig₁ f) (esig₂ f))
  → ∀ {es₁ es₂ : List (ETerm mempty)} {ovs : List ObsVal}
  → SpecRelList masks es₁ es₂
  → EvalEObsList esig₁ es₁ ovs
  → EvalEObsList esig₂ es₂ ovs

SpecRel-preserves-obs _ _ OEErased = OEErased
SpecRel-preserves-obs hs r (OELit ev) with SpecRel-sim hs ev r
... | (_ , ev₂ , rv) = OELit (transport (EvalE _ _) (SpecRel-eq-lit-l rv refl) ev₂)
SpecRel-preserves-obs hs r (OECon ev obsUs) with SpecRel-sim hs ev r
... | (_ , ev₂ , rv) with SpecRel-eq-con-l rv refl
...   | (_ , eqCon , rus) = OECon (transport (EvalE _ _) eqCon ev₂) (SpecRelList-preserves-obs hs rus obsUs)
SpecRel-preserves-obs hs r (OERec ev obsUs) with SpecRel-sim hs ev r
... | (_ , ev₂ , rv) with SpecRel-eq-rec-l rv refl
...   | (_ , eqRec , rus) = OERec (transport (EvalE _ _) eqRec ev₂) (SpecRelList-preserves-obs hs rus obsUs)

SpecRelList-preserves-obs _ SpNil OENil = OENil
SpecRelList-preserves-obs hs (SpCons ru rus) (OECons obsU obsUs) =
  OECons (SpecRel-preserves-obs hs ru obsU) (SpecRelList-preserves-obs hs rus obsUs)

---------------------------------------------------------------------------------------------------
     {- Part 6: Stage 4 (Pass 3 `StripRel cm rm`) Preserves `maskObsVal cm rm ov`! -}
---------------------------------------------------------------------------------------------------

@0 EvalEObsList-filterByMask :
    ∀ {esig : ESignature} (m : List Bool) {us : List (ETerm mempty)} {ovs : List ObsVal}
  → EvalEObsList esig us ovs
  → EvalEObsList esig (filterByMask m us) (filterByMaskObs m ovs)
EvalEObsList-filterByMask []           OENil          = OENil
EvalEObsList-filterByMask []           (OECons hu hs) = OECons hu hs
EvalEObsList-filterByMask (True  ∷ _)  OENil          = OENil
EvalEObsList-filterByMask (False ∷ _)  OENil          = OENil
EvalEObsList-filterByMask (True  ∷ ms) (OECons hu hs) = OECons hu (EvalEObsList-filterByMask ms hs)
EvalEObsList-filterByMask (False ∷ ms) (OECons _  hs) = EvalEObsList-filterByMask ms hs

@0 StripRel-preserves-obs :
    ∀ {cm rm} {esig₁ esig₂ : ESignature}
  → (∀ f → StripRelMaybe cm rm (esig₁ f) (esig₂ f))
  → ∀ {e₁ e₂ : ETerm mempty} {ov : ObsVal}
  → StripRel cm rm e₁ e₂
  → EvalEObs esig₁ e₁ ov
  → EvalEObs esig₂ e₂ (maskObsVal cm rm ov)

@0 StripRelList-preserves-obs :
    ∀ {cm rm} {esig₁ esig₂ : ESignature}
  → (∀ f → StripRelMaybe cm rm (esig₁ f) (esig₂ f))
  → ∀ {es₁ es₂ : List (ETerm mempty)} {ovs : List ObsVal}
  → StripRelList cm rm es₁ es₂
  → EvalEObsList esig₁ es₁ ovs
  → EvalEObsList esig₂ es₂ (maskObsValList cm rm ovs)

StripRel-preserves-obs _ _ OEErased = OEErased
StripRel-preserves-obs hs r (OELit ev) with StripRel-sim hs ev r
... | (_ , ev₂ , SRLit) = OELit ev₂
StripRel-preserves-obs {cm = cm} hs r (OECon {d = d} {c = c} ev obsUs) with StripRel-sim hs ev r
... | (_ , ev₂ , SRCon rus) =
  OECon ev₂ (EvalEObsList-filterByMask (conMaskOf cm d c) (StripRelList-preserves-obs hs rus obsUs))
StripRel-preserves-obs {rm = rm} hs r (OERec {rn = rn} ev obsUs) with StripRel-sim hs ev r
... | (_ , ev₂ , SRRecCon rus) =
  OERec ev₂ (EvalEObsList-filterByMask (recMaskOf rm rn) (StripRelList-preserves-obs hs rus obsUs))

StripRelList-preserves-obs _ SRNil OENil = OENil
StripRelList-preserves-obs hs (SRCons ru rus) (OECons obsU obsUs) =
  OECons (StripRel-preserves-obs hs ru obsU) (StripRelList-preserves-obs hs rus obsUs)

---------------------------------------------------------------------------------------------------
   {- Part 7: Unified End-to-End Observable Correctness (Ground + Arbitrary Higher-Order!) -}
---------------------------------------------------------------------------------------------------

-- | Full 4-stage pipeline correspondence for an entire program signature.
record PipelineSigs
    (esig₁ esig₂ esig₃ esig₄ : ESignature)
    (masks : List (List Bool))
    (cm : List (List (List Bool)))
    (rm : List (List Bool)) : Set where
  constructor mkPipelineSigs
  field
    psErase : (f : NameIn defScope) → TDefErased f (esig₁ f)
    psPass1 : (f : NameIn defScope) → OptRelMaybe (esig₁ f) (esig₂ f)
    psPass2 : (f : NameIn defScope) → SpecRelDef masks f (esig₂ f) (esig₃ f)
    psPass3 : (f : NameIn defScope) → StripRelMaybe cm rm (esig₃ f) (esig₄ f)
open PipelineSigs public

-- | Full 4-stage pipeline correspondence for an individual closed term `(u : Term mempty)`
--   and its final optimized `λ□` image `e₄ : ETerm mempty`.
record PipelineTerm
    (masks : List (List Bool))
    (cm : List (List (List Bool)))
    (rm : List (List Bool))
    (u : Term mempty) (a : Type mempty) (e₄ : ETerm mempty) : Set where
  constructor mkPipelineTerm
  field
    ptE1    : ETerm mempty
    ptE2    : ETerm mempty
    ptE3    : ETerm mempty
    ptErase : TErases CtxEmpty QEEmpty u a ptE1
    ptPass1 : OptRel ptE1 ptE2
    ptPass2 : SpecRel masks ptE2 ptE3
    ptPass3 : StripRel cm rm ptE3 e₄
open PipelineTerm public

-- | Convenience constructor directly from `TErases` + `SatAt` + `FieldsSafe`!
@0 mkPipelineTerm-compile :
    ∀ {masks cm rm u a e₁}
  → TErases CtxEmpty QEEmpty u a e₁
  → SatAt masks (optETerm e₁)
  → FieldsSafe cm rm (applyMasksE masks (optETerm e₁))
  → PipelineTerm masks cm rm u a (stripFieldsE cm rm (applyMasksE masks (optETerm e₁)))
mkPipelineTerm-compile er sat fs =
  mkPipelineTerm _ _ _ er (optETerm-rel _) (applyMasksE-rel sat) (stripFieldsE-rel fs)

-- | Theorem 7.1 (Unified End-to-End Ground Deep Observable Preservation!):
--   For ANY closed Core term `u` (producing literals, `Nat`, `List Nat`, `Maybe Bool`,
--   `Vec A n`, nested datatypes, or records), deep Core evaluation to `ov` guarantees
--   deep optimized `λ□` evaluation to `maskObsVal cm rm ov`!
@0 pipeline-preserves-obs :
    ∀ {esig₁ esig₂ esig₃ esig₄ masks cm rm}
  → (wfDefs : (f : NameIn defScope) → WfDef f)
  → (M : CoreMetaHyp)
  → PipelineSigs esig₁ esig₂ esig₃ esig₄ masks cm rm
  → ∀ {u a e₄ ov}
  → PipelineTerm masks cm rm u a e₄
  → EvalCObs u ov
  → EvalEObs esig₄ e₄ (maskObsVal cm rm ov)
pipeline-preserves-obs wf M ps pt obsC =
  StripRel-preserves-obs (psPass3 ps) (ptPass3 pt)
    (SpecRel-preserves-obs (psPass2 ps) (ptPass2 pt)
      (OptRel-preserves-obs (psPass1 ps) (ptPass1 pt)
        (TErases-preserves-obs wf M (psErase ps) (ptErase pt) obsC)))

-- | Arbitrary-rank higher-order observable shapes:
--     - `OSData`         : ground observable data (`Nat`, `List Nat`, `Maybe Bool`, `Vec A n`, records, literals)
--     - `OSFun s₁ s₂`    : relevant function taking an input at shape `s₁` and returning output at shape `s₂`
data ObsShape : Set where
  OSData : ObsShape
  OSFun  : ObsShape → ObsShape → ObsShape

-- | Higher-order extensional observational refinement relation (`ObsRefines`)!
--   At `OSData`, requires exact deep observation preservation (`EvalCObs u ov → EvalEObs esig₄ e₄ (maskObsVal cm rm ov)`).
--   At `OSFun s₁ s₂`, for ANY relevant `Pi`-typed function `(u : Term mempty)` and ANY
--   compiled argument `(arg, earg₄)` (which itself satisfies `ObsRefines ... s₁`),
--   the application `(TApp u arg, EApp e₄ earg₄)` satisfies `ObsRefines ... s₂`!
@0 ObsRefines :
    ∀ {esig₁ esig₂ esig₃ esig₄ masks cm rm}
  → (wfDefs : (f : NameIn defScope) → WfDef f)
  → (M : CoreMetaHyp)
  → PipelineSigs esig₁ esig₂ esig₃ esig₄ masks cm rm
  → ObsShape
  → (u : Term mempty) → (a : Type mempty) → (e₄ : ETerm mempty) → Set
ObsRefines {esig₄ = esig₄} {cm = cm} {rm = rm} _ _ _ OSData u _ e₄ =
  ∀ {ov : ObsVal} → EvalCObs u ov → EvalEObs esig₄ e₄ (maskObsVal cm rm ov)
ObsRefines {esig₁ = esig₁} {esig₂ = esig₂} {esig₃ = esig₃} {esig₄ = esig₄} {masks = masks} {cm = cm} {rm = rm} wf M ps (OSFun s₁ s₂) u ty e₄ =
  ∀ {@0 x : Name} {k : Sort mempty} {dom : Type mempty} {cod : Type (mempty ▸ x)}
  → ty ≡ El k (TPi QOmega x dom cod)
  → ∀ {arg : Term mempty} {earg₄ : ETerm mempty}
  → PipelineTerm masks cm rm arg dom earg₄
  → ObsRefines wf M ps s₁ arg dom earg₄
  → ObsRefines wf M ps s₂ (TApp u arg) (substTop (singScope CtxEmpty) arg cod) (EApp e₄ earg₄)

-- | Theorem 7.2 (Fundamental Theorem of Higher-Order Observable Compiler Correctness!):
--   EVERY 4-stage compiled closed term (`PipelineTerm`) satisfies `ObsRefines` at EVERY
--   higher-order shape `s : ObsShape` — covering ground data, first-order functions,
--   multi-argument curried functions (`List Nat → List Nat`), and arbitrary-rank
--   higher-order combinators (`(Nat → Nat) → List Nat → List Nat`)!
@0 pipeline-fundamental-obs :
    ∀ {esig₁ esig₂ esig₃ esig₄ masks cm rm}
  → (wfDefs : (f : NameIn defScope) → WfDef f)
  → (M : CoreMetaHyp)
  → (ps : PipelineSigs esig₁ esig₂ esig₃ esig₄ masks cm rm)
  → (s : ObsShape)
  → ∀ {u a e₄}
  → PipelineTerm masks cm rm u a e₄
  → ObsRefines wfDefs M ps s u a e₄
pipeline-fundamental-obs wf M ps OSData pt = pipeline-preserves-obs wf M ps pt
pipeline-fundamental-obs wf M ps (OSFun _ s₂) pt refl ptArg _ =
  let ptApp : PipelineTerm _ _ _ (TApp _ _) (substTop (singScope CtxEmpty) _ _) (EApp _ _)
      ptApp = mkPipelineTerm _ _ _
                (TEApp (ptErase pt) (ptErase ptArg))
                (ORApp (ptPass1 pt) (ptPass1 ptArg))
                (SpApp (ptPass2 pt) (ptPass2 ptArg))
                (SRApp (ptPass3 pt) (ptPass3 ptArg))
  in pipeline-fundamental-obs wf M ps s₂ ptApp
