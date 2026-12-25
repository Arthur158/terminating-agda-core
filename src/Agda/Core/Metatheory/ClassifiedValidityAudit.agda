{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Metatheory.ClassifiedValidity
open import Agda.Core.Metatheory.AuditSupport
import Agda.Core.Checkers.ScopeCheck as SC
import Agda.Core.Metatheory.ResultFormation as RF
import Agda.Core.Metatheory.BranchAudit as B
import Agda.Core.Metatheory.ConversionValidityAudit as C

module Agda.Core.Metatheory.ClassifiedValidityAudit where

module Tags {{@0 globals : Globals}} {{@0 sig : Signature}} where
  private variable
    @0 α : Scope Name
    @0 Γ : Context α
    @0 u : Term α
    @0 a : Type α

  @0 tag : ∀ {d : Γ ⊢ u ∶ a} → Classification d → Maybe Gap
  tag (closed _ _) = Nothing
  tag (pending gap _) = Just gap

  @0 gap : Γ ⊢ u ∶ a → Maybe Gap
  gap d = tag (classify d)

module Datatypes where
  private
    instance
      @0 ig : Globals
      ig = B.branch-globals
      @0 sg : Signature
      sg = B.sig
    open Tags

  opaque
    unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope SC.lookupList RF.premise B.sig B.B B.no B.good B.bool
      B.ff B.f extScope subExtScope subToSubst
    @0 variable-gap : gap (TyTVar {Γ = CtxExtend CtxEmpty "v" levelType} {x = ⟨ "v" ⟩ inHere}) ≡ Just context-lookup
    variable-gap = refl
    @0 global-gap : gap (TyDef {Γ = CtxEmpty} {f = B.f}) ≡ Just global-lookup
    global-gap = refl
    @0 domain-gap : gap (TyLam {Γ = CtxEmpty} {x = "i"} {a = levelType} {q = QOmega} TyLZero) ≡ Just domain-and-kind
    domain-gap = refl
    @0 product-gap : gap (TyPi {Γ = CtxEmpty} {x = "i"} {q = QOmega} TyLZero TyLZero TyLevel TyLevel) ≡ Just pi-kind
    product-gap = refl
    @0 case-gap : gap B.good ≡ Just motive-image
    case-gap = refl
    @0 cast-gap : gap C.witness ≡ Just cast-target
    cast-gap = refl

    private
      @0 data-code : CtxEmpty ⊢ unType B.bool ∶ sortType levelSort
      data-code = TyData {d = B.B} {pars = TSNil} {ixs = TSNil} TyNil TyNil
      @0 con : CtxEmpty ⊢ B.ff ∶ B.bool
      con = TyDataCon TyNil
    @0 data-gap : gap data-code ≡ Just data-kind
    data-gap = refl
    @0 constructor-gap : gap con ≡ Just data-parameters
    constructor-gap = refl

    private
      -- A raw cast can hide an ill-typed unused let value. Both sites
      -- must retain the image obligation when the family cannot be built.
      @0 bad : ∀ {@0 α} → Type α
      bad = El levelSort (TLet "unused" (TApp TLZero TLZero) TLevel)
      @0 broken : ∀ {@0 α} {Γ : Context α} → Γ ⊢ TLZero ∶ bad
      broken = TyConv TyLZero (CType CSortRefl (CTRedR (⟨ sing sg ⟩ (fuel 12 ⟨ refl ⟩)) CTRefl))
      @0 app let′ : Maybe Gap
      app = gap (TyApp {Γ = CtxEmpty} {x = "i"} {c = bad} {q = QOmega} {b = levelType}
        (TyLam broken) TyLZero)
      let′ = gap (TyLet {Γ = CtxEmpty} {x = "i"} TyLZero broken)

    @0 app-gap : app ≡ Just application-image
    app-gap = refl
    @0 let-gap : let′ ≡ Just let-image
    let-gap = refl

module Records where
  private
    rs = MkRawSignature [] [] (MkRawRecEntry "R" (RSTyp RLZero) False False []
      ((QOmega , REl (RSTyp RLZero) RLevel) ∷ []) ∷ [])
    open SC.Scoped rs
    instance
      @0 ig : Globals
      ig = SC.buildGlobals rs
    open module @0 G = Globals ig

  opaque
    unfolding ScopeThings RScope ScopeCheckThings SC.listToRScope SC.lookupList extScope subExtScope subToSubst
    private
      instance
        @0 sg : Signature
        sg = extract scopeCheckSignature tt
      open Tags
      @0 R : NameRec
      R = ⟨ "R" ⟩ (Zero ⟨ IsZero refl ⟩)
      @0 f : NameProj R
      f = ⟨ "f" ⟩ (Zero ⟨ IsZeroR refl ⟩)
      @0 rec-tag con-tag proj-tag : Maybe Gap
      rec-tag = gap (TyRec {Γ = CtxEmpty} {rn = R} {pars = TSNil} TyNil)
      con-tag = gap (TyRecCon {Γ = CtxEmpty} {rn = R} {pars = TSNil} (TyCons TyLZero TyNil))
      proj-tag = gap (TyProj {Γ = CtxEmpty} {rn = R} {projFunc = f} {instPars = TSNil}
        (singRecFieldScope R) refl (TyRecCon (TyCons TyLZero TyNil)))

    @0 record-gap : rec-tag ≡ Just record-kind
    record-gap = refl
    @0 fields-gap : con-tag ≡ Just record-parameters
    fields-gap = refl
    @0 projection-gap : proj-tag ≡ Just projection-image
    projection-gap = refl
