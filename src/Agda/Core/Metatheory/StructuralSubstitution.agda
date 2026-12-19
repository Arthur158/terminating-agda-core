{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.IntrinsicLets using (Stable; Env; annotate)
open import Agda.Core.Metatheory.IntrinsicSpines
open import Agda.Core.Metatheory.IntrinsicConstructors
open import Agda.Core.Metatheory.IntrinsicUniverses using (sort-formed; level-kind; next-kind)
open import Agda.Core.Metatheory.CheckerCoverage using (attach)
open import Agda.Core.Metatheory.CoreSubjectReduction
  using (subst-sortType; subst-instDataSort; subst-instRecSort; subst-instDataParTel;
    subst-instDataIxTel; subst-instRecParTel)
open import Agda.Core.Metatheory.IntrinsicInversion using (Spine)
import Agda.Core.Metatheory.IntrinsicSubstitution as I

module Agda.Core.Metatheory.StructuralSubstitution
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 α : Scope Name
  @0 r : RScope Name
  @0 Γ : Context α
  @0 a : Type α
  @0 u : Term α

-- Depth bounds the proof tree, never reduction. A hidden constructor
-- parameter has to supply its own typing derivation at smaller depth.
@0 Supports : Nat → Γ ⊢ u ∶ a → Set
@0 Arguments : ∀ {Γ : Context α} {us : TermS α r} {tel} → Nat → Γ ⊢ˢ us ∶ tel → Set
Supports zero _ = ⊥
Supports (suc n) TyTVar = ⊤
Supports (suc n) (TyData {d = d} p i) = DataKind d × (Arguments n p × Arguments n i)
Supports (suc n) (TyRec {rn = rn} p) = RecordKind rn × Arguments n p
Supports {Γ = Γ} (suc n) (TyDataCon {d = d} {c} {ps} args) =
  DataKind d × (Indices c × ((Σ[ p ∈ (Γ ⊢ˢ ps ∶ instDataParTel (sigData sig d)) ] Arguments n p) × Arguments n args))
Supports {Γ = Γ} (suc n) (TyRecCon {rn = rn} {pars = ps} args) =
  RecordKind rn × ((Σ[ p ∈ (Γ ⊢ˢ ps ∶ instRecParTel (sigRecs sig rn)) ] Arguments n p) × Arguments n args)
Supports (suc n) (TyAnn w d) = Supports n w × Supports n d
Supports (suc n) (TyConv d CTypeRefl) = Supports n d
Supports (suc n) (TyType l) = Supports n l
Supports (suc n) (TyProp l) = Supports n l
Supports (suc n) (TySSet l) = Supports n l
Supports (suc n) TyInf = ⊤
Supports (suc n) TyPropInf = ⊤
Supports (suc n) TySSetInf = ⊤
Supports (suc n) TyLevel = ⊤
Supports (suc n) TyLZero = ⊤
Supports (suc n) (TyLSuc l) = Supports n l
Supports (suc n) (TyLMax l m) = Supports n l × Supports n m
Supports (suc n) (TyPrimTy _) = ⊤
Supports (suc n) (TyLit _) = ⊤
Supports (suc n) _ = ⊥
Arguments n TyNil = ⊤
Arguments n (TyCons t ts) = Supports n t × Arguments n ts

private
  @0 prim : ∀ {Γ : Context α} (pt : PrimType) → Γ ⊢ⁱ TPrimTy pt ∶ sortType levelSort
  prim pt = TyPrimTy pt , attach (TyPrimTy pt) (sort-formed {s = levelSort} level-kind) 0 tt

@0 derive : (n : Nat) (d : Γ ⊢ u ∶ a) → Supports n d → Stable Γ u a
@0 derive-args : ∀ {Γ : Context α} {us : TermS α r} {tel}
  (n : Nat) (ds : Γ ⊢ˢ us ∶ tel) → Arguments n ds → Each ds

derive zero d ()
derive (suc n) (TyTVar {x = ⟨ w ⟩ k}) _ e = fst e k
derive {Γ = Γ} (suc n) (TyData {d = d} {ps} {is} p i) (k , hp , hi) {σ = σ} {Δ} e =
  let dt = sigData sig d
      pars = transport (Spine Δ (substTermS σ ps)) (subst-instDataParTel σ dt)
        (transport-spine {Γ = Γ} {Δ} {σ} e (p , derive-args n p hp))
      idx = transport (Spine Δ (substTermS σ is)) (subst-instDataIxTel σ dt ps)
        (transport-spine {Γ = Γ} {Δ} {σ} e (i , derive-args n i hi))
  in transport (λ b → Δ ⊢ⁱ TData d (substTermS σ ps) (substTermS σ is) ∶ b)
       (sym (trans (subst-sortType σ (instDataSort dt ps)) (cong sortType (subst-instDataSort σ dt ps))))
       (datatype {Γ = Δ} {d} {substTermS σ ps} {substTermS σ is} k pars idx)
derive {Γ = Γ} (suc n) (TyRec {rn = rn} {ps} p) (k , hp) {σ = σ} {Δ} e =
  let rt = sigRecs sig rn
      pars = transport (Spine Δ (substTermS σ ps)) (subst-instRecParTel σ rt)
        (transport-spine {Γ = Γ} {Δ} {σ} e (p , derive-args n p hp))
  in transport (λ b → Δ ⊢ⁱ TRec rn (substTermS σ ps) ∶ b)
       (sym (trans (subst-sortType σ (instRecSort rt ps)) (cong sortType (subst-instRecSort σ rt ps))))
       (record-type {Γ = Δ} {rn} {substTermS σ ps} k pars)
derive {Γ = Γ} {u = TDataCon c us} (suc n) (TyDataCon {d = d} {pars = ps} args)
  (k , ix , (p , hp) , h) = stable-data {Γ = Γ} {d} {c} {ps} {us} k ix
    (p , derive-args n p hp) (args , derive-args n args h)
derive {Γ = Γ} {u = TRecCon rn us} (suc n) (TyRecCon {pars = ps} args)
  (k , (p , hp) , h) = stable-record {Γ = Γ} {rn} {ps} {us} k
    (p , derive-args n p hp) (args , derive-args n args h)
derive {Γ = Γ} {u = TAnn u _} {a = a} (suc n) (TyAnn w d) (p , q) =
  annotate {Γ = Γ} {u = u} {a = a} (derive n w p) (derive n d q)
derive (suc n) (TyConv d CTypeRefl) h = derive n d h
derive (suc n) (TyType l) h e = I.set-at (derive n l h e)
derive (suc n) (TyProp l) h e with derive n l h e
... | d , j , p = TyProp d , attach (TyProp d) (I.formed (I.set-at (d , j , p))) j p
derive (suc n) (TySSet {l} t) h {σ = σ} e with derive n t h e
... | d , j , p = TySSet d , attach (TySSet d)
  (sort-formed {s = SSSet (TLSuc (substTerm σ l))} (next-kind {s = SSSet (substTerm σ l)} (j , d , p))) j p
derive (suc n) (TyInf {n = i}) _ _ = TyInf , attach TyInf (sort-formed {s = SInf (1 + i)} (0 , tt)) 0 tt
derive (suc n) (TyPropInf {n = i}) _ _ = TyPropInf , attach TyPropInf (sort-formed {s = SInf (1 + i)} (0 , tt)) 0 tt
derive (suc n) (TySSetInf {n = i}) _ _ = TySSetInf , attach TySSetInf (sort-formed {s = SSSetInf (1 + i)} (0 , tt)) 0 tt
derive (suc n) TyLevel _ _ = TyLevel , attach TyLevel (sort-formed {s = levelSort} level-kind) 0 tt
derive (suc n) TyLZero _ _ = I.zero-level
derive (suc n) (TyLSuc l) h e = I.successor (derive n l h e)
derive (suc n) (TyLMax l m) (p , q) e = I.maximum-level (derive n l p e) (derive n m q e)
derive (suc n) (TyPrimTy pt) _ _ = prim pt
derive (suc n) (TyLit l) _ {Δ = Δ} _ with prim {Γ = Δ} (litType l)
... | d , j , p = TyLit l , suc j , (d , p) , tt
derive (suc n) TyDef ()
derive (suc n) (TyLam _) ()
derive (suc n) (TyApp _ _) ()
derive (suc n) (TyLet _ _) ()
derive (suc n) (TyCase _ _ _ _) ()
derive (suc n) (TyProj _ _ _) ()
derive (suc n) (TyPi _ _) ()
derive (suc n) (TyConv _ (CType _ _)) ()

derive-args n TyNil _ = tt
derive-args n (TyCons t ts) (p , q) = derive n t p , derive-args n ts q

@0 prepare : ∀ {Γ : Context α} {us : TermS α r} {tel}
  (n : Nat) (ds : Γ ⊢ˢ us ∶ tel) → Arguments n ds → Ready Γ us tel
prepare n ds h = ds , derive-args n ds h
