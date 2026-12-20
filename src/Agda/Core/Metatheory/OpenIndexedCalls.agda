{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Raw
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Checkers.TypeCheck using (checkRegular)
open import Agda.Core.TCM.Instances
open import Agda.Core.Metatheory.ErasureCorrectness using (EvCData)
import Agda.Core.Metatheory.CheckedReduction as SR
import Agda.Core.Metatheory.OpenResultCalls as Open
import Agda.Core.Metatheory.IndexedResults as IR

module Agda.Core.Metatheory.OpenIndexedCalls (rs : RawSignature) where

private
  instance
    @0 ig : Globals
    ig = buildGlobals rs
  open module @0 G = Globals ig
  variable
    @0 α : Scope Name

module Whole {{@0 sig : Signature}} (fl : Fuel) (s : SC.Scoped.WfFullSignature rs sig)
    (@0 ok : SC.Scoped.checkRawSignature rs fl ≡ Right (sig , s)) where
  module @0 O = Open.Whole rs {{sig}} fl s ok
  module @0 D = O.D
  module @0 I = IR.Checked rs {{sig}} fl s ok

  module At (d : NameData) where
    module @0 X = I.At d

    -- Synthesize the open proof once. The result family is fixed, but
    -- its parameters and indices may depend on the closing substitution.
    @0 prepare : Fuel → (δ : D.Env α) (e : Term α) → Maybe (D.Expr δ (Just d) e)
    prepare k δ e = do
      total ← O.C.certify
      O.Search.inspect total k δ (Just d) e

    -- A family tag alone cannot justify a requested index. Validate the
    -- closed source and replay preservation before recovering the index.
    @0 check : ∀ {δ : D.Env α} {e} → D.Expr δ (Just d) e →
      (θ : Subst α mempty) → D.Inputs δ θ → Fuel → (sort : Sort mempty) →
      (ps : X.F.Pars) (ix : X.F.Indices) →
      TCM (X.Indexed (substTerm θ e) (El sort (TData d ps ix)) ps ix)
    check {e = e} plan θ inputs k sort ps ix = do
      src ← checkRegular CtxEmpty (substTerm θ e) (El sort (TData d ps ix))
      kept ← SR.validate (I.P.wfFullSig-defs s) k src
      return (X.connect (plan θ inputs) kept EvCData)
