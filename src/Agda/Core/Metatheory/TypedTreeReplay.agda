{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.WellFormed using (WfDef; WfType)
open import Agda.Core.TCM.Instances
open import Agda.Core.Metatheory.ErasureCorrectness using (EvalC; EvCDataCon; EvCAnn)
open import Agda.Core.Metatheory.CoreSubjectReduction using (SR-Ann)
import Agda.Core.Metatheory.FamilyShapes as D
import Agda.Core.Metatheory.CheckedReduction as SR

module Agda.Core.Metatheory.TypedTreeReplay
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private
  open module @0 G = Globals globals
  variable
    @0 γ : Scope Name
    @0 r : RScope Name
    @0 t : Term mempty
    @0 ts : TermS mempty r
    @0 a : Maybe NameData
    @0 n : Nat
    @0 A : Type mempty
    @0 tel : Telescope γ r

-- Retain the constructor's own parameters through conversions. There is
-- no assumption that the outer type displays those same parameters.
@0 constructor-args : ∀ {d : NameData} {c : NameDataCon d} {us : TermS mempty (dataFieldScope c)} →
  CtxEmpty ⊢ TDataCon c us ∶ A →
  Σ[ ps ∈ TermS mempty (dataParScope d) ] (CtxEmpty ⊢ˢ us ∶ instConIndTel (sigCons sig d c) ps)
constructor-args (TyConv p _) = constructor-args p
constructor-args (TyDataCon {pars = ps} args) = ps , args

-- Index the evidence by the supplied tree, so each replay follows
-- precisely the evaluation and the field terms used for termination.
mutual
  @0 Valid : D.Tree a t n → Type mempty → Set
  Valid {t = t} (D.node {d = d} {c = c} {ts = us} ev kids) A =
    (CtxEmpty ⊢ t ∶ A) × ((CtxEmpty ⊢ TDataCon c us ∶ A) ×
    (Σ[ ps ∈ TermS mempty (dataParScope d) ]
      (Σ[ args ∈ (CtxEmpty ⊢ˢ us ∶ instConIndTel (sigCons sig d c) ps) ] Fields kids args)))

  @0 Fields : D.Trees tel ts n → ∀ {Δ} → CtxEmpty ⊢ˢ ts ∶ Δ → Set
  Fields D.nil TyNil = ⊤
  Fields (D.cons h rest) (TyCons {a = b} p ps) = Valid h b × Fields rest ps

@0 kept : (tree : D.Tree a t n) → WfType CtxEmpty A → Valid tree A → SR.Preserved t A
kept (D.node ev kids) wf (src , val , _) = SR.certified wf src _ ev val

module Replay (wf : (f : NameIn defScope) → WfDef f) where
  mutual
    @0 tree : (v : D.Tree a t n) → CtxEmpty ⊢ t ∶ A → TCM (Valid v A)
    tree (D.node ev kids) p = do
      q ← SR.Replay.preserve wf ev p
      let ps , args = constructor-args q
      hs ← fields kids args
      return (p , q , ps , args , hs)

    @0 fields : (vs : D.Trees tel ts n) → ∀ {Δ} (ps : CtxEmpty ⊢ˢ ts ∶ Δ) → TCM (Fields vs ps)
    fields D.nil TyNil = return tt
    fields (D.cons h rest) (TyCons p ps) = do
      v ← tree h p
      vs ← fields rest ps
      return (v , vs)

-- Constructor trees with annotation steps admit total replay. Only the
-- root typing is supplied. At each node inversion supplies the typing
-- derivations for all children, including the dependent telescope tail.
@0 Direct : ∀ {u v} → EvalC u v → Set
Direct EvCDataCon = ⊤
Direct (EvCAnn e) = Direct e
Direct _ = ⊥

@0 strip : ∀ {u v} (e : EvalC u v) → Direct e → CtxEmpty ⊢ u ∶ A → CtxEmpty ⊢ v ∶ A
strip EvCDataCon _ p = p
strip (EvCAnn e) h p = strip e h (SR-Ann p)

mutual
  @0 Plain : D.Tree a t n → Set
  Plain (D.node ev kids) = Direct ev × PlainFields kids

  @0 PlainFields : D.Trees tel ts n → Set
  PlainFields D.nil = ⊤
  PlainFields (D.cons h rest) = Plain h × PlainFields rest

mutual
  @0 derive : (v : D.Tree a t n) → Plain v → CtxEmpty ⊢ t ∶ A → Valid v A
  derive (D.node ev kids) (h , hs) p =
    let q = strip ev h p
        ps , args = constructor-args q
    in p , q , ps , args , derive-fields kids hs args

  @0 derive-fields : (vs : D.Trees tel ts n) → PlainFields vs →
    ∀ {Δ} (ps : CtxEmpty ⊢ˢ ts ∶ Δ) → Fields vs ps
  derive-fields D.nil _ TyNil = tt
  derive-fields (D.cons h rest) (v , vs) (TyCons p ps) =
    derive h v p , derive-fields rest vs ps
