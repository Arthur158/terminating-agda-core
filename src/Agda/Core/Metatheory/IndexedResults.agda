{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Reduce using (ReducesTo)
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Regular using (_⊢ʳ_∶_)
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Checkers.TypeCheck using (checkRegular; inferRegular)
open import Agda.Core.TCM.Instances
open import Agda.Core.Metatheory.ErasureCorrectness using (EvalC; EvCData)
open import Agda.Core.Metatheory.ConversionSubst using (evalC-reduces)
import Agda.Core.Metatheory.CheckedReduction as SR
import Agda.Core.Metatheory.FamilyShapes as D
import Agda.Core.Metatheory.ReachableIndices as RI
import Agda.Core.Metatheory.ProductionCorrectness as PC
import Agda.Core.Metatheory.ResultTermination as R

module Agda.Core.Metatheory.IndexedResults (rs : RawSignature) where

private
  instance
    @0 ig : Globals
    ig = buildGlobals rs
  open module @0 G = Globals ig

module Checked {{@0 sig : Signature}} (fl : Fuel) (s : SC.Scoped.WfFullSignature rs sig)
    (@0 ok : SC.Scoped.checkRawSignature rs fl ≡ Right (sig , s)) where
  module @0 C = R.Whole rs {{sig}} fl s ok
  module @0 P = PC.WithRawSig rs

  module At (d : NameData) where
    module @0 F = RI.Family {{ig}} {{sig}} d

    -- The constructor and fields are taken from the finite tree. Replay
    -- supplies typing for that very evaluation by determinism.
    data Indexed (t : Term mempty) (A : Type mempty) (ps : F.Pars) (ix : F.Indices) : Set where
      verified : ∀ {c : NameDataCon d} {us n} →
        SR.Preserved t A → EvalC (unType A) (TData d ps ix) →
        EvalC t (TDataCon {d = d} c us) → D.Trees (D.fields c) us n →
        F.Reached c us ps ix → Indexed t A ps ix

    @0 connect : ∀ {t A ps ix} → D.Value (Just d) t → SR.Preserved t A →
      EvalC (unType A) (TData d ps ix) → Indexed t A ps ix
    connect (n , D.node ev kids) kept head =
      verified kept head ev kids
        (F.recover (SR.Preserved.subject-reduction kept ev)
          (F.at-data (evalC-reduces head) F.origin))

    -- Reuse the branch's finite fields. Recover reachability again at
    -- the enclosing type because its indices may differ syntactically.
    @0 through : ∀ {t A ps ix u B qs js} →
      (∀ {v} → EvalC t v → EvalC u v) →
      (SR.Preserved t A → SR.Preserved u B) →
      EvalC (unType B) (TData d qs js) →
      Indexed t A ps ix → Indexed u B qs js
    through run keep head (verified {n = n} kept _ ev kids _) =
      connect (n , D.node (run ev) kids) (keep kept) head

    -- With a transparent finite tree there is no need to evaluate t
    -- again. Replay may still fail on an unsupported typing derivation.
    @0 replay : ∀ {t A ps ix} → D.Value (Just d) t → CtxEmpty ⊢ʳ t ∶ A →
      EvalC (unType A) (TData d ps ix) → TCM (Indexed t A ps ix)
    replay (n , D.node ev kids) (src , wf) head = do
      typed ← SR.Replay.preserve (P.wfFullSig-defs s) ev src
      return (verified (SR.certified wf src _ ev typed) head ev kids
        (F.recover typed (F.at-data (evalC-reduces head) F.origin)))

    -- The bounded interfaces also work with opaque termination proofs.
    -- For a supplied closed target, check the source and replay the
    -- reduction. No premise asks for typing of the resulting constructor.
    @0 check : C.Total → Fuel → (t : Term mempty) (sort : Sort mempty) →
      (ps : F.Pars) (ix : F.Indices) → TCM (Indexed t (El sort (TData d ps ix)) ps ix)
    check all k t sort ps ix with C.closed all k (Just d) t
    ... | Nothing = tcError "Unrecognized finite result"
    ... | Just tree = do
      src ← checkRegular CtxEmpty t (El sort (TData d ps ix))
      kept ← SR.validate (P.wfFullSig-defs s) k src
      return (connect tree kept EvCData)

  @0 Inferred : Term mempty → Set
  Inferred t = Σ[ A ∈ Type mempty ] Σ[ d ∈ NameData ] Σ[ ps ∈ RI.Family.Pars d ]
    Σ[ ix ∈ RI.Family.Indices d ] At.Indexed d t A ps ix

  @0 infer : C.Total → Fuel → (t : Term mempty) → TCM (Inferred t)
  infer all k t = do
    A , src ← inferRegular CtxEmpty t
    case SR.evaluate k (unType A) of λ where
      (Just (TData d ps ix , head)) → do
        case C.closed all k (Just d) t of λ where
          Nothing → tcError "Unrecognized finite result"
          (Just tree) → do
            kept ← SR.validate (P.wfFullSig-defs s) k src
            return (A , d , ps , ix , At.connect d tree kept head)
      _ → tcError "No datatype head within fuel"
