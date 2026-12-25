{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Metatheory.AuditSupport
open import Agda.Core.Metatheory.RawSignatureExtension using (Prefix; start)
import Agda.Core.Rules.Unification as Unification
import Agda.Core.Checkers.ScopeCheck as SC
import Agda.Core.Metatheory.GlobalMachine as Machine
import Agda.Core.Metatheory.GlobalTyping as Typing
import Agda.Core.Metatheory.ScopedSignatureExtension as Map

open import Agda.Core.Metatheory.RawScopeCompleteness
open import Agda.Core.Metatheory.RawSignatureExtension using (New; suffix)
import Agda.Core.Metatheory.AutomaticTypingExtension as Auto
import Agda.Core.Metatheory.RawTypingExtension as RawLift

module Agda.Core.Metatheory.GlobalDeclarationsAudit where

private
  s = RSTyp RLZero
  flag payload : Qty × RawType
  flag = QOmega , REl s (RData 0 [] [])
  payload = QOmega , REl s (RData 1 [] (RVar 0 ∷ []))
  ds = MkRawDataEntry "B" s [] []
         (MkRawConEntry "no" [] [] ∷ MkRawConEntry "yes" [] [] ∷ [])
     ∷ MkRawDataEntry "D" s [] (flag ∷ [])
         (MkRawConEntry "only" [] (RDataCon 0 0 [] ∷ []) ∷ []) ∷ []
  rs = MkRawRecEntry "Pair" s False False [] (flag ∷ payload ∷ []) ∷ []
  more = MkRawDefEntry "extra" QOmega (REl s RLevel) (RFunctionDef RLZero) ∷ []
  src = MkRawSignature [] ds rs
  dst = MkRawSignature more ds rs
  p : Prefix [] more
  p = start
  module O = SC.Scoped src
  module N = SC.Scoped dst
  instance
    @0 ig : Globals
    ig = SC.buildGlobals src
  open module @0 G = Globals ig

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToScope SC.lookupList
    SC.listToRScope SC.lookupListR etaProjTermS lookupNameRinTel Map.term Machine.Machine.Bodies
  @0 old : Signature
  old = fst (extract (O.checkRawSignature (fuel 20)) tt)
  @0 new : Signature {{SC.buildGlobals dst}}
  new = fst (extract (N.checkRawSignature (fuel 20)) tt)

  module T = Typing.Lift p ds rs old new
  module E = Map p ds rs
  @0 stable : T.C.M.Bodies
  stable (⟨ _ ⟩ (_ ⟨ () ⟩))

  @0 bit family : NameData
  bit = ⟨ "B" ⟩ (Zero ⟨ IsZero refl ⟩)
  family = ⟨ "D" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)
  @0 pair : NameRec
  pair = ⟨ "Pair" ⟩ (Zero ⟨ IsZero refl ⟩)
  @0 second : NameProj pair
  second = ⟨ "f" ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)
  @0 no only : Term mempty
  no = TDataCon {d = bit} (⟨ "no" ⟩ (Zero ⟨ IsZeroR refl ⟩)) TSNil
  only = TDataCon {d = family} (⟨ "only" ⟩ (Zero ⟨ IsZeroR refl ⟩)) TSNil

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToScope SC.lookupList SC.singListScope
    SC.singListRScope SC.listToRScope SC.lookupListR etaProjTermS lookupNameRinTel Map.term
    old new bit family pair no only second Unification.telescopeDrop extScope subToSubst Globals.AllNameCon termSrepeat
  @0 indexedTerm : Term mempty
  indexedTerm = TData family TSNil (TSCons no TSNil)
  @0 indexed : T.A.TyTerm CtxEmpty indexedTerm (sortType levelSort)
  indexed = T.A.TyData {d = family} {pars = TSNil} {ixs = TSCons no TSNil} T.A.TyNil (T.A.TyCons (T.A.TyDataCon {d = bit} {pars = TSNil} T.A.TyNil) T.A.TyNil)

  @0 receiver : Term mempty
  receiver = TRecCon pair (TSCons no (TSCons only TSNil))
  @0 recty : Type mempty
  recty = El levelSort (TRec {{ig}} pair TSNil)
  @0 formed : T.A.TyTerm CtxEmpty (unType recty) (sortType levelSort)
  formed = T.A.TyRec T.A.TyNil
  @0 constructed : T.A.TyTerm CtxEmpty receiver recty
  constructed = T.A.TyRecCon {rn = pair} {pars = TSNil}
    (T.A.TyCons (T.A.TyDataCon {d = bit} {pars = TSNil} T.A.TyNil)
      (T.A.TyCons (T.A.TyDataCon {d = family} {pars = TSNil} T.A.TyNil) T.A.TyNil))
  @0 result : Type mempty
  result = projectionType CtxEmpty (etaProjTermS (sing (recFieldScope pair)) (TProj {rn = pair} receiver))
    (sigRecs old pair) TSNil second
  @0 project : T.A.TyTerm CtxEmpty (TProj {rn = pair} receiver second) result
  project = T.A.TyProj {rn = pair} {recordTerm = receiver} {rsort = levelSort} {projFunc = second} {instPars = TSNil} (sing (recFieldScope pair)) refl constructed

  @0 moved-indexed : T.B.TyTerm CtxEmpty (E.term indexedTerm) (E.ty (sortType levelSort))
  moved-indexed = T.move-typing stable indexed ((refl , refl , refl) , tt , ((refl , refl , refl) , tt) , tt)
  @0 moved-formed : T.B.TyTerm CtxEmpty (E.term (unType recty)) (E.ty (sortType levelSort))
  moved-formed = T.move-typing stable formed ((refl , refl) , tt)
  @0 moved-project : T.B.TyTerm CtxEmpty (E.term (TProj {rn = pair} receiver second)) (E.ty result)
  moved-project = T.move-typing stable project
    (refl , (refl , refl) , ((refl , refl , refl) , tt) , ((refl , refl , refl) , tt) , tt)

  @0 falseC trueC : NameDataCon bit
  falseC = ⟨ "no" ⟩ (Zero ⟨ IsZeroR refl ⟩)
  trueC = ⟨ "yes" ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)
  @0 choose : Term mempty
  choose = TCase {x = "z"} bit (sing []) no
    (BsCons (BBranch (sing falseC) (sing []) TLZero)
      (BsCons (BBranch (sing trueC) (sing []) (TLSuc TLZero)) BsNil)) levelType
  @0 chosen : T.A.TyTerm CtxEmpty choose levelType
  chosen = T.A.TyCase {d = bit} {pars = TSNil} {ixs = TSNil} {return = levelType} refl T.A.TyLevel
    (T.A.TyBsCons (T.A.TyBBranch falseC TLZero T.A.TyLZero)
      (T.A.TyBsCons (T.A.TyBBranch trueC (TLSuc TLZero) (T.A.TyLSuc T.A.TyLZero)) T.A.TyBsNil))
    (T.A.TyDataCon {d = bit} {pars = TSNil} T.A.TyNil)

  @0 moved-case : T.B.TyTerm CtxEmpty (E.term choose) (E.ty levelType)
  moved-case = T.move-typing stable chosen
    ((refl , refl , refl) , tt ,
     (((refl , refl , refl) , tt) , ((refl , refl , refl) , tt) , tt) ,
     ((refl , refl , refl) , tt))

  -- The second derivation uses the reduction trace to select the first
  -- constructor and rule out the other one, with no index unification.
  @0 reduced-choice : Term mempty
  reduced-choice = TCase {x = "z"} bit (sing []) no
    (BsCons (BBranch (sing falseC) (sing []) TLZero)
      (BsCons (BAbsurd (sing trueC) (sing [])) BsNil)) levelType
  @0 trace : T.C.M.A.ReducesTo CtxEmpty no no
  trace = ⟨ sing old ⟩ (More {{More {{None}}}} ⟨ refl ⟩)
  @0 reduced-typing : T.A.TyTerm CtxEmpty reduced-choice levelType
  reduced-typing = T.A.TyCase {d = bit} {pars = TSNil} {ixs = TSNil} {return = levelType}
    refl T.A.TyLevel
    (T.A.TyBsCons (T.A.TyBBranchRed falseC TLZero {args₀ = TSNil} trace T.A.TyLZero)
      (T.A.TyBsCons (T.A.TyBAbsurdRed trueC falseC {args₀ = TSNil} trace (λ ())) T.A.TyBsNil))
    (T.A.TyDataCon {d = bit} {pars = TSNil} T.A.TyNil)

  @0 moved-reduced : T.B.TyTerm CtxEmpty (E.term reduced-choice) (E.ty levelType)
  moved-reduced = T.move-typing stable reduced-typing
    ((refl , refl , refl) , tt , (tt , tt , tt) , ((refl , refl , refl) , tt))

  @0 onlyC : NameDataCon family
  onlyC = ⟨ "only" ⟩ (Zero ⟨ IsZeroR refl ⟩)
  @0 yes : Term mempty
  yes = TDataCon {d = bit} trueC TSNil
  @0 matching : Term mempty
  matching = TCase {x = "z"} family (sing (dataIxScope family)) only
    (BsCons (BBranch (sing onlyC) (sing []) TLZero) BsNil) levelType
  @0 matching-typing : T.A.TyTerm CtxEmpty matching levelType
  matching-typing = T.A.TyCase {d = family} {pars = TSNil} {ixs = TSCons no TSNil} {return = levelType}
    refl T.A.TyLevel
    (T.A.TyBsCons (T.A.TyBBranchUnify onlyC TLZero
      (T.U.A.UStepsCons (T.U.A.URedL trace)
        (T.U.A.UStepsCons (T.U.A.UDeletion T.C.A.CRefl) T.U.A.UStepsNil)) T.A.TyLZero) T.A.TyBsNil)
    (T.A.TyDataCon {d = family} {pars = TSNil} T.A.TyNil)

  @0 moved-matching : T.B.TyTerm CtxEmpty (E.term matching) (E.ty levelType)
  moved-matching = T.move-typing stable matching-typing
    ((refl , refl , refl) , tt ,
      (((refl , refl , refl) , (refl , refl , refl) , (refl , tt) , tt) , tt) ,
      ((refl , refl , refl) , tt))

  -- Test the impossible branch independently of any inhabitant of D yes.
  @0 emptyPars : TermS mempty (dataParScope family)
  emptyPars = TSNil
  @0 yesIndices : TermS mempty (dataIxScope family)
  yesIndices = TSCons yes TSNil
  @0 conflict : T.A.TyBranch {x = "z"} CtxEmpty {d = family} (sigData old family)
    emptyPars yesIndices only levelType (BAbsurd (sing onlyC) (sing (dataFieldScope onlyC)))
  conflict = T.A.TyBAbsurd onlyC (T.U.A.UStop T.U.A.UStepsNil
    (T.U.A.UConflictCon bit falseC trueC refl (λ ())))

  @0 moved-conflict : T.B.TyBranch {x = "z"} CtxEmpty {d = family}
    (sigData {{SC.buildGlobals dst}} new family) (E.args emptyPars) (E.args yesIndices)
    (E.term only) (E.ty levelType) (BAbsurd (sing onlyC) (sing (dataFieldScope onlyC)))
  moved-conflict = T.move-arm stable conflict ((refl , refl , refl) , (refl , refl , refl) , tt)

-- The source scope witness is computed. No body stability, telescope,
-- declaration field or global lookup evidence is passed to reuse.
module @0 Automatic where
  private
    ok′ : ∀ {A : Set} → Maybe A → Set
    ok′ Nothing = ⊥
    ok′ (Just _) = ⊤
    require : ∀ {A : Set} (m : Maybe A) → ok′ m → A
    require (Just x) _ = x
    sc : RawSignatureScoped src
    sc = require (recognizeRawSignatureScoped src) tt
    addition : New (RawDefEntryScoped dst) p
    addition = suffix (allCons (rawDefEntryScoped (rtyScoped (rssTyp rtLZero) rtLevel)
      (rsdFun rtLZero)) allNil)
    module R = RawLift p ds rs sc addition
    module X = Auto p ds rs sc addition
  opaque
    unfolding ScopedProofs.scopeCheckSignature-complete ScopeThings RScope SC.Scoped.ScopeCheckThings
      SC.listToScope SC.lookupList SC.singListScope SC.singListRScope SC.listToRScope SC.lookupListR
      etaProjTermS lookupNameRinTel Map.term bit family pair no only second extScope subToSubst
      Globals.AllNameCon termSrepeat receiver recty result
    prior : R.A.TyTerm CtxEmpty (TProj {rn = pair} receiver second) result
    prior = R.A.TyProj {rn = pair} {recordTerm = receiver} {rsort = levelSort}
      {projFunc = second} {instPars = TSNil} (sing (recFieldScope pair)) refl
      (R.A.TyRecCon {rn = pair} {pars = TSNil}
        (R.A.TyCons (R.A.TyDataCon {d = bit} {pars = TSNil} R.A.TyNil)
          (R.A.TyCons (R.A.TyDataCon {d = family} {pars = TSNil} R.A.TyNil) R.A.TyNil)))
    moved : R.B.TyTerm CtxEmpty (E.term (TProj {rn = pair} receiver second)) (E.ty result)
    moved = X.reuse prior (tt , tt , tt)
