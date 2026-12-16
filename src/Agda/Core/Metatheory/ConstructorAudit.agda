{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Reduce
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Unification
import Agda.Core.Metatheory.GuardSpine as GS
import Agda.Core.Metatheory.GuardedCase as GC
import Agda.Core.Metatheory.UnificationReplay as UR
open import Agda.Core.Rules.Conversion
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.TCM.TCM using (runTCM; MkTCEnv)
open import Agda.Core.Metatheory.AuditSupport
open import Agda.Core.Metatheory.CoreTypingMetatheory using (ReducesTo-det)
open import Agda.Core.Metatheory.CoreSubjectReduction using (ReducesTo-refl-DataCon)
open import Agda.Core.Metatheory.StableConversion using (TermEq; proofs; terms; common; same)
open import Agda.Core.Metatheory.ComputedIndexAudit
import Agda.Core.Metatheory.DependentTransport as DT
import Agda.Core.Metatheory.ConstructorEquality as CE
import Agda.Core.Metatheory.ReachableIndices as RI
import Agda.Core.Metatheory.DependentIndices as DI

module Agda.Core.Metatheory.ConstructorAudit where

private
  instance
    @0 ig : Globals
    ig = audit-globals
  open module @0 G = Globals ig

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings RI.Computational RI.read-index DI.slot-type
    sig B D wrap noC no yes level frame branches motive choose bool boolTy target goal
    wrapped selector argument DT.compare-spine generated actual UR.guards telescopeDrop
  @0 tag val : RI.Slot (dataFieldScope {d = D} wrap)
  tag = RI.first
  val = RI.next RI.first

  @0 args : Term mempty → Term mempty → TermS mempty (dataFieldScope {d = D} wrap)
  args x u = TSCons x (TSCons u TSNil)

  module @0 Inspect = DI.Computed tag val level choose B noC bool at-no

  @0 lift-pair : ∀ {xs ys} ps → CtxEmpty ⊢ˢ xs ⇔ ys ∶ instConIndTel (sigCons sig D wrap) ps
    → Inspect.selected ys → Inspect.selected xs × DI.Layer level val Inspect.family xs ys
  lift-pair {TSCons _ (TSCons _ TSNil)} TSNil cs =
    Inspect.compare-step (RI.computational refl) (DI.payload refl) cs

  -- Both endpoints have the same outer tag. Recover the computational
  -- comparison inside it, using the first field to type the second.
  @0 nil : TermS mempty (dataParScope D)
  nil = TSNil

  @0 spine : ∀ {x u} → CtxEmpty ⊢ x ∶ boolTy → CtxEmpty ⊢ u ∶ El level (choose x)
    → RI.Chain D (wrapped x u) (wrapped no no)
    → DT.Spine CtxEmpty (args x u) (args no no) (instConIndTel (sigCons sig D wrap) nil)
  spine tx tu path =
    let fs = RI.inject path ReducesTo-refl-DataCon ReducesTo-refl-DataCon
        h : RI.Tag.Seen B noC no
        h = RI.Tag.exposes ReducesTo-refl-DataCon
        selection = Inspect.follow-fields (λ xs → xs) lift-pair fs h
        driver = RI.Project.field-chain D B tag (λ where TSNil → RI.computational refl) fs
    in DT.next (RI.chain-equation {b = B} {a = boolTy} {c = noC} {args = TSNil}
         (λ where TSNil → refl) driver ReducesTo-refl-DataCon
         (TyData TyNil TyNil) tx (TyDataCon TyNil))
       (DT.next (Inspect.payload-guard {b = B} {k = noC} {args = TSNil}
         (λ where TSNil → refl) refl h selection ReducesTo-refl-DataCon
         (formed tx) tu (TyDataCon TyNil)) DT.end)

  @0 canonical : CtxEmpty ⊢ wrapped no no ∶ target
  canonical = TyDataCon {pars = nil}
    (TyCons (TyDataCon TyNil)
      (TyCons (TyConv (TyDataCon TyNil)
        (CType CSortRefl (CTRedR (at-no (RI.Tag.exposes ReducesTo-refl-DataCon)) CTRefl))) TyNil))

  @0 certificate : Term mempty → Term mempty → Set
  certificate x u = CE.At.Equal CtxEmpty D wrap level nil goal (args x u) (args no no)

  @0 recover : ∀ {x u} → CtxEmpty ⊢ wrapped x u ∶ target
    → RI.Chain D (wrapped x u) (wrapped no no) → certificate x u
  recover t p with RI.Family.reachable D t
  ... | RI.Family.reached TSNil (TyCons tx (TyCons tu TyNil)) _ =
    CE.At.equal (TyData TyNil (TyCons (TyDataCon TyNil)
      (TyCons (TyConv (TyDataCon TyNil) (CType CSortRefl
        (CTRedR (at-no (RI.Tag.exposes ReducesTo-refl-DataCon)) CTRefl))) TyNil)))
      t canonical (spine tx tu p)

  -- Existing weak-head joins cannot account for this pair.
  @0 no-join : TermEq CtxEmpty target (wrapped argument argument) (wrapped no no) → ⊥
  no-join (proofs _ _ _ ())
  no-join (terms _ _ _ (common p q _)) with ReducesTo-det p ReducesTo-refl-DataCon
  ... | refl with ReducesTo-det q ReducesTo-refl-DataCon
  ...   | ()

  @0 check : Term mempty → Term mempty → Set
  check x u = ok (runTCM
    (CE.At.compare-fields CtxEmpty D wrap level nil goal (args x u) (args no no))
    (MkTCEnv (sing sig) (fuel 24)))

  @0 accepted-fields : check argument argument
  accepted-fields = tt

  @0 rejected-field : check argument yes → ⊥
  rejected-field ()

  @0 eqs : TelescopicEq (mempty ◂▸ dataFieldScope {d = D} wrap) (dataIxScope D)
  eqs = branchIndexEq CtxEmpty (sigData sig D) (sigCons sig D wrap)
    (sing (dataFieldScope {d = D} wrap)) nil goal

  @0 scope : Singleton (mempty ◂▸ dataFieldScope {d = D} wrap)
  scope = singScope (branchCtx CtxEmpty (sigCons sig D wrap) nil)

  -- The field and index telescopes have distinct binder names.
  -- Rebuild their two cons cells while retaining the typed comparisons.
  @0 index-guards : ∀ {x u} → certificate x u → GC.Satisfied (actual x u) generated
  index-guards {x} {u} (CE.At.equal _ _ _ (DT.next p (DT.next q DT.end))) =
    GS.to-guards scope (actual x u) eqs (DT.next p (DT.next q DT.end))

  @0 from-typing : ∀ {x u} → CtxEmpty ⊢ wrapped x u ∶ target → certificate x u
  from-typing {x} {u} t with GS.from-guards scope (actual x u) eqs (guards t)
  ... | DT.next p (DT.next q DT.end) =
    recover t (RI.more {s = level} {ps = nil} {js = goal} refl
      (CDataCon wrap (DT.forget (DT.next p (DT.next q DT.end)))) RI.stop)

  @0 checked-guards : GC.Satisfied (actual argument argument) generated
  checked-guards = index-guards
    (extract (runTCM
      (CE.At.compare-fields CtxEmpty D wrap level nil goal (args argument argument) (args no no))
      (MkTCEnv (sing sig) (fuel 24))) accepted-fields)

  @0 typed-example : certificate selector argument
  typed-example = from-typing accepted

  -- Rule out even a raw comparison chain between these two terms.
  -- Their outer constructor and first field agree.
  @0 distinct-payload : RI.Chain D (wrapped no yes) (wrapped no no) → ⊥
  distinct-payload p with spine (TyDataCon TyNil)
    (TyConv (TyDataCon TyNil) (CType CSortRefl
      (CTRedR (at-no (RI.Tag.exposes ReducesTo-refl-DataCon)) CTRefl))) p
  ... | DT.next _ (DT.next q DT.end) with ReducesTo-det (to-no q) ReducesTo-refl-DataCon
  ...   | ()
