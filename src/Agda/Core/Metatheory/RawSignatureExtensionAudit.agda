{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax using (Globals; Signature; Term; CtxEmpty; TDef; TLZero; TPi; TVar; sortType; STyp; TLSuc; TLMax; levelType)
open import Agda.Core.Rules.Intrinsic using (_⊢ⁱ_∶_)
import Agda.Core.Checkers.ScopeCheck as SC
import Agda.Core.Metatheory.LevelDeclarationExtension as Level
open import Agda.Core.Metatheory.StructuralSignature using (scopedSigOf)
open import Agda.Core.Metatheory.RawScopeCompleteness
open import Agda.Core.Metatheory.RawSignatureExtension

module Agda.Core.Metatheory.RawSignatureExtensionAudit where

private
  lev = REl (RSTyp RLZero) RLevel
  f = MkRawDefEntry "f" QOmega lev (RFunctionDef RLZero)
  g = MkRawDefEntry "g" QOmega lev (RFunctionDef (RDef 0))
  h = MkRawDefEntry "h" QOmega lev (RFunctionDef (RLMax (RDef 0) (RDef 1)))
  changed = MkRawDefEntry "f" QOmega lev (RFunctionDef (RLSuc RLZero))
  one = f ∷ []
  two = f ∷ g ∷ []
  three = f ∷ g ∷ h ∷ []

  @0 level-ok : ∀ {rs} → RawTypeScoped rs 0 lev
  level-ok = rtyScoped (rssTyp rtLZero) rtLevel

  @0 first : Prefix one two
  first = keep start
  @0 second : Prefix two three
  second = keep (keep start)

  @0 source : RawSignatureScoped (MkRawSignature one [] [])
  source = rawSignatureScoped (allCons (rawDefEntryScoped level-ok (rsdFun rtLZero)) allNil) allNil allNil

@0 additions : New (RawDefEntryScoped (MkRawSignature three [] [])) (compose first second)
additions = (old (suffix (allCons (rawDefEntryScoped level-ok (rsdFun (rtDef z<s)))
    (allCons (rawDefEntryScoped level-ok (rsdFun (rtLMax (rtDef z<s) (rtDef (s<s z<s))))) allNil))))

@0 batch : RawSignatureScoped (MkRawSignature three [] [])
batch = Extend.signature (compose first second) [] [] source additions

@0 original : nthL three 0 (bound (compose first second) z<s) ≡ f
original = old-lookup (compose first second) 0 z<s

-- Matching names, types and quantities do not license a body change.
@0 rejects-replacement : Prefix one (changed ∷ g ∷ []) → ⊥
rejects-replacement ()

open import Agda.Core.Metatheory.RawDefinitionDependencies using
  (rawCheckAcyclic; rdoCons; rdoNil; rsdoFun; rcroDef; rcroLMax)

@0 batch-order : rawCheckAcyclic (MkRawSignature three [] []) id ≡ True
batch-order = acyclic {ord = id} (compose first second) [] [] refl
  (rdoCons (rsdoFun (rcroDef refl))
    (rdoCons (rsdoFun (rcroLMax (rcroDef refl) (rcroDef refl))) rdoNil))

module Reuse where
  private
    instance
      @0 ig : Globals
      ig = SC.buildGlobals (MkRawSignature three [] [])
      @0 sig : Signature
      sig = scopedSigOf batch

  opaque
    unfolding ScopeThings SC.listToScope SC.lookupList embed
    @0 old-name : Slot one
    old-name = ⟨ "f" ⟩ (Zero ⟨ IsZero refl ⟩)

    @0 transported : CtxEmpty ⊢ⁱ TDef (embed (compose first second) old-name) ∶ levelType
    transported = Level.Grow.reuse (compose first second) [] [] source additions CtxEmpty old-name refl

import Agda.Core.Metatheory.GlobalMachine as Global
import Agda.Core.Metatheory.GlobalLevelConversion as Levels
import Agda.Core.Metatheory.GlobalBodies as BodiesFromRaw
import Agda.Core.Metatheory.ScopedSignatureExtension as ScopeMap

module @0 Unfold where
  private
    @0 before : Signature {{SC.buildGlobals (MkRawSignature one [] [])}}
    before = scopedSigOf source
    @0 after : Signature {{SC.buildGlobals (MkRawSignature three [] [])}}
    after = scopedSigOf batch

  open Global.Machine (compose first second) [] [] before after
  module Derive = BodiesFromRaw.Grow (compose first second) [] [] source additions
  opaque
    unfolding ScopedProofs.scopeCheckSignature-complete Reuse.old-name ScopeMap.term ScopeMap.context SC.Scoped.ScopeCheckThings ScopeThings SC.listToScope SC.lookupList embed
    @0 stable : Bodies
    stable = Derive.derive λ where
      (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) → Derive.level-zero
      (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩))

    @0 original-run : A.ReducesTo CtxEmpty (TDef Reuse.old-name) TLZero
    original-run = ⟨ sing before ⟩ (More {{More {{None}}}} ⟨ refl ⟩)

    @0 reused-run : B.ReducesTo CtxEmpty (TDef (embed (compose first second) Reuse.old-name)) TLZero
    reused-run = preserves stable original-run

import Agda.Core.Metatheory.GlobalScopeTransport as S

import Agda.Core.Syntax as Syn
import Agda.Core.Metatheory.RawTypingExtension as RawTyping
import Agda.Core.Metatheory.AutomaticTypingExtension as Automatic
import Agda.Core.Metatheory.FreshDefinition as Plugin
import Agda.Core.Metatheory.InstalledDefinition as InstalledProof
import Agda.Core.Rules.WellFormed as WF

module @0 Nested where
  private
    body = RLet (RDef 0) (RApp (RLam (RVar 0)) (RVar 0))
    alias = MkRawDefEntry "alias" QOmega lev (RFunctionDef body)
    xs = f ∷ alias ∷ []
    ys = f ∷ alias ∷ h ∷ []
    srcG = SC.buildGlobals (MkRawSignature xs [] [])
    dstG = SC.buildGlobals (MkRawSignature ys [] [])
    p : Prefix xs ys
    p = keep (keep start)
    sc : RawSignatureScoped (MkRawSignature xs [] [])
    sc = rawSignatureScoped (allCons (rawDefEntryScoped level-ok (rsdFun rtLZero))
      (allCons (rawDefEntryScoped level-ok (rsdFun
        (rtLet (rtDef z<s) (rtApp (rtLam (rtVar z<s)) (rtVar z<s))))) allNil)) allNil allNil
    fresh : New (RawDefEntryScoped (MkRawSignature ys [] [])) p
    fresh = old (old (suffix (allCons (rawDefEntryScoped level-ok
      (rsdFun (rtLMax (rtDef z<s) (rtDef (s<s z<s))))) allNil)))

  module D = BodiesFromRaw.Grow p [] [] sc fresh
  open D.M
  module Tr = RawTyping p [] [] sc fresh
  module L = Levels.Lift p [] [] (scopedSigOf sc) (scopedSigOf (Extend.signature p [] [] sc fresh))
  -- The executable addition refers to both old definitions. Its scope
  -- witness comes from recognition in the old environment.
  input : RawSignature
  input = MkRawSignature xs [] []
  isJust : ∀ {A : Set} → Maybe A → Bool
  isJust Nothing = False
  isJust (Just _) = True
  require : ∀ {A : Set} (m : Maybe A) → isJust m ≡ True → A
  require (Just x) refl = x
  run : Plugin.Installation input h
  run = require (Plugin.tryInstall input h) refl
  accepted : Plugin.tryInstall input h ≡ Just run
  accepted = refl

  module Installed = Plugin.Success xs [] [] h sc run
  module Public = Automatic p [] [] sc (Plugin.Insert.addition xs [] [] h (Plugin.accepted run))
  opaque
    unfolding ScopedProofs.scopeCheckSignature-complete ScopeMap.term ScopeMap.context
      SC.Scoped.ScopeCheckThings ScopeThings SC.listToScope SC.lookupList SC.scopeCheckNatIn SC.scopeCheckNatInGo embed

    body-syntax : AllL (λ e → D.Supported (rawDefBody e)) xs
    body-syntax = allCons S.lz (allCons
      (S.let′ (S.def 0) (S.app (S.lam (S.var 0)) (S.var 0))) allNil)

    stable : Bodies
    stable = D.from-source body-syntax

    ref : Slot xs
    ref = ⟨ "alias" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)

    original-run : A.ReducesTo CtxEmpty (TDef ref) TLZero
    original-run = ⟨ sing (scopedSigOf sc) ⟩ (More {{More {{More {{More {{More {{More {{More {{More {{None}}}}}}}}}}}}}}}} ⟨ refl ⟩)

    reused-run : B.ReducesTo CtxEmpty (TDef (embed p ref)) TLZero
    reused-run = preserves stable original-run


    source-sort : L.A.ConvSort CtxEmpty (STyp (TLMax (TDef ref) (TLSuc TLZero))) (STyp (TLSuc TLZero))
    source-sort = L.A.CSortTyp
      (L.A.LLMaxL (L.A.LLRedL original-run L.A.LLZero) L.A.LLRefl)
      (L.A.LLMaxR2 L.A.LLRefl)

    target-sort : L.B.ConvSort CtxEmpty
      (STyp (TLMax (TDef (embed p ref)) (TLSuc TLZero))) (STyp (TLSuc TLZero))
    target-sort = L.sorts stable source-sort ((tt , tt) , tt)

    family : (g : Globals) → Name → Term {{g}} mempty
    family g x = TPi {{g}} QOmega x (levelType {{g}})
      (sortType {{g}} (STyp {{g}} (TVar {{g}} (⟨ x ⟩ inHere))))

    source-product : L.A.ConvTypeTerm CtxEmpty
      (family (SC.buildGlobals (MkRawSignature xs [] [])) "i")
      (family (SC.buildGlobals (MkRawSignature xs [] [])) "j")
    source-product = L.A.CTPi L.A.CTypeRefl L.A.CTypeRefl

    target-product : L.B.ConvTypeTerm CtxEmpty
      (family (SC.buildGlobals (MkRawSignature ys [] [])) "i")
      (family (SC.buildGlobals (MkRawSignature ys [] [])) "j")
    target-product = L.codes stable source-product (tt , tt)

    -- The level variable escapes the dropped binder, forcing the Inf fallback.
    typed-family : Tr.A.TyTerm CtxEmpty
      (family srcG "i")
      (sortType {{srcG}} (Syn.SInf {{srcG}} 0))
    typed-family = Tr.A.TyPi Tr.A.TyLZero (Tr.A.TyLSuc Tr.A.TyTVar)
      Tr.A.TyLevel (Tr.A.TyType Tr.A.TyTVar)

    moved-family : Tr.B.TyTerm CtxEmpty
      (family dstG "i")
      (sortType {{dstG}} (Syn.SInf {{dstG}} 0))
    moved-family = Tr.reuse body-syntax typed-family (tt , tt , tt , tt)

    source-let : Tr.A.TyTerm CtxEmpty
      (Syn.TLet "j" (TDef ref) (TLSuc (TVar (⟨ "j" ⟩ inHere)))) (levelType {{srcG}})
    source-let = Tr.A.TyLet {b = levelType {{srcG}}} Tr.A.TyDef (Tr.A.TyLSuc Tr.A.TyTVar)

    moved-let : Tr.B.TyTerm CtxEmpty
      (Syn.TLet "j" (TDef (embed p ref)) (TLSuc (TVar (⟨ "j" ⟩ inHere)))) (levelType {{dstG}})
    moved-let = Tr.reuse body-syntax source-let (S.el (S.typ S.lz) S.level , tt)
    reused : Installed.B.TyTerm CtxEmpty
      (Syn.TLet "j" (TDef (embed p ref)) (TLSuc (TVar (⟨ "j" ⟩ inHere)))) (levelType {{dstG}})
    reused = Installed.reuse-automatic source-let (tt , tt)

    regular-let : Public.Target._⊢ʳ_∶_ CtxEmpty
      (Syn.TLet "j" (TDef (embed p ref)) (TLSuc (TVar (⟨ "j" ⟩ inHere)))) (levelType {{dstG}})
    regular-let = Public.regular (source-let , Tr.A.TyLevel) (tt , tt) tt

    module Cert = InstalledProof.Function xs [] [] "h" QOmega lev (RLMax (RDef 0) (RDef 1)) sc run
    module Target = WF {{dstG}} {{scopedSigOf Installed.scoped}}
    first-ref : Slot xs
    first-ref = ⟨ "f" ⟩ (Zero ⟨ IsZero refl ⟩)
    new-body : Tr.A.TyTerm CtxEmpty (TLMax (TDef first-ref) (TDef ref)) (levelType {{srcG}})
    new-body = Tr.A.TyLMax Tr.A.TyDef Tr.A.TyDef
    new-definition : Target.WfDef (InstalledProof.last-slot xs h)
    new-definition = Cert.certify body-syntax
      {s = Syn.levelSort {{srcG}}} {b = Syn.TLevel {{srcG}}}
      {v = TLMax (TDef first-ref) (TDef ref)}
      (S.el (S.typ S.lz) S.level) (S.lm (S.def 0) (S.def 1))
      refl refl Tr.A.TyLevel tt new-body
      (S.el (S.typ S.lz) S.level , S.el (S.typ S.lz) S.level)

    ordered-output : rawCheckAcyclic (Plugin.output run) id ≡ True
    ordered-output = Plugin.Insert.preserves-order xs [] [] h {ord = id} refl
      (rsdoFun (rcroLMax (rcroDef refl) (rcroDef refl)))

    rejected-self : Plugin.tryInstall input
      (MkRawDefEntry "loop" QOmega lev (RFunctionDef (RDef (Plugin.nextSlot input)))) ≡ Nothing
    rejected-self = refl


import Agda.Core.Rules.Typing as Typing
import Agda.Core.Rules.Intrinsic as Intrinsic

module @0 UniverseReference where
  private
    u = RSTyp (RDef 0)
    a = MkRawDefEntry "A" QOmega (REl (RSTyp (RLSuc (RDef 0))) (RSort u)) RAxiomDef
    xs = f ∷ a ∷ []
    ys = f ∷ a ∷ g ∷ []
    p : Prefix xs ys
    p = keep (keep start)
    sc : RawSignatureScoped (MkRawSignature xs [] [])
    sc = rawSignatureScoped (allCons (rawDefEntryScoped level-ok (rsdFun rtLZero))
      (allCons (rawDefEntryScoped (rtyScoped (rssTyp (rtLSuc (rtDef z<s)))
        (rtSort (rssTyp (rtDef z<s)))) rsdAxiom) allNil)) allNil allNil
    fresh : New (RawDefEntryScoped (MkRawSignature ys [] [])) p
    fresh = old (old (suffix (allCons (rawDefEntryScoped level-ok (rsdFun (rtDef z<s))) allNil)))
    dst = SC.buildGlobals (MkRawSignature ys [] [])
    module D = BodiesFromRaw.Grow p [] [] sc fresh
    module T = Typing {{dst}} {{scopedSigOf (Extend.signature p [] [] sc fresh)}}

  opaque
    unfolding ScopedProofs.scopeCheckSignature-complete ScopeMap.term SC.Scoped.ScopeCheckThings
      ScopeThings SC.listToScope SC.lookupList embed

    nameA : Slot ys
    nameA = ⟨ "A" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)
    nameF : Slot ys
    nameF = ⟨ "f" ⟩ (Zero ⟨ IsZero refl ⟩)

    reuse : ∀ {@0 α} (Γ : Syn.Context {{dst}} α) →
      T.TyTerm Γ (TDef nameA) (sortType {{dst}} (STyp (TDef nameF)))
    reuse Γ = D.reference Γ (⟨ "A" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩))
      (S.el (S.typ (S.ls (S.def 0))) (S.sort′ (S.typ (S.def 0))))

    certified : ∀ {@0 α} (Γ : Syn.Context {{dst}} α) →
      Intrinsic._⊢ⁱ_∶_ {{dst}} {{scopedSigOf (Extend.signature p [] [] sc fresh)}}
        Γ (TDef nameA) (sortType {{dst}} (STyp (TDef nameF)))
    certified Γ = D.Valid.universe-reference Γ (⟨ "A" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩))
      (S.el (S.typ (S.ls (S.def 0))) (S.sort′ (S.typ (S.def 0))))
      (D.defL (⟨ "f" ⟩ (Zero ⟨ IsZero refl ⟩)) refl) refl

import Agda.Core.Metatheory.GlobalStrengthening as Strength

-- A syntax test only. The bare global survives removal of i, but its
-- annotation mentions i. Extension must preserve the failed removal.
module @0 AnnotationDependency where
  private
    p = compose first second
    module E = ScopeMap p [] []
    module P = Strength p [] []
    baseGlobals = SC.buildGlobals (MkRawSignature one [] [])
    baseGlobals′ = SC.buildGlobals (MkRawSignature three [] [])
    drop-i : mempty ⊆ (mempty ▸ "i")
    drop-i = subBindDrop subRefl
    bare : Term {{baseGlobals}} (mempty ▸ "i")
    bare = TDef Reuse.old-name
    annotated : Term {{baseGlobals}} (mempty ▸ "i")
    annotated = Syn.TAnn {{baseGlobals}} bare (sortType {{baseGlobals}} (STyp {{baseGlobals}} (TVar {{baseGlobals}} (⟨ "i" ⟩ inHere))))

  opaque
    unfolding ScopeThings
    bare-ok : Syn.strengthenTerm {{baseGlobals}} drop-i bare ≡ Just (TDef Reuse.old-name)
    bare-ok = refl

    cannot-drop : Syn.strengthenTerm {{baseGlobals}} drop-i annotated ≡ Nothing
    cannot-drop = refl

    still-cannot-drop : Syn.strengthenTerm {{baseGlobals′}} drop-i (E.term annotated) ≡ Nothing
    still-cannot-drop = sym (P.str drop-i annotated)
