{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.IntrinsicLets using (Stable; Env; annotate)
open import Agda.Core.Metatheory.IntrinsicSpines
open import Agda.Core.Metatheory.IntrinsicApplication using (Family; Ordinary; ordinary-family; application)
open import Agda.Core.Metatheory.ReductionSubst using (equations)
import Agda.Core.Metatheory.EquationConversion as C
open import Agda.Core.Metatheory.IntrinsicConstructors
open import Agda.Core.Metatheory.IntrinsicUniverses using (sort-formed; level-kind; next-kind; level-type)
open import Agda.Core.Metatheory.CheckerCoverage using (attach)
open import Agda.Core.Metatheory.CoreSubjectReduction
  using (SpineHeadSafe; subst-sortType; subst-getType; subst-instDataSort; subst-instRecSort; subst-instDataParTel;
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
@0 Formation : Nat → Context α → Type α → Set
@0 ByHead : Nat → (Γ : Context α) → {a : Type α} → Head a → Set

Formation n Γ a = ByHead n Γ (classify a)
ByHead n Γ level-head = ⊤
ByHead n Γ (sort-head s k) = (s ≡ sucSort k) × StableKind Γ k
ByHead n Γ {El s t} other-head = Ordinary t × (Σ[ d ∈ (Γ ⊢ t ∶ sortType s) ] Supports n d)

Supports zero _ = ⊥
Supports (suc n) TyTVar = ⊤
Supports {Γ = Γ} {a = a} (suc n) TyDef = Formation n Γ a
Supports {Γ = Γ} (suc n) (TyApp {x = x} {c = c} {b = b} f v) =
  Supports n f × (Supports n v × Formation n (Γ , x ∶ b) c)
Supports (suc n) (TyData {d = d} p i) = DataKind d × (Arguments n p × Arguments n i)
Supports (suc n) (TyRec {rn = rn} p) = RecordKind rn × Arguments n p
Supports {Γ = Γ} (suc n) (TyDataCon {d = d} {c} {ps} args) =
  DataKind d × (Indices c × ((Σ[ p ∈ (Γ ⊢ˢ ps ∶ instDataParTel (sigData sig d)) ] Arguments n p) × Arguments n args))
Supports {Γ = Γ} (suc n) (TyRecCon {rn = rn} {pars = ps} args) =
  RecordKind rn × ((Σ[ p ∈ (Γ ⊢ˢ ps ∶ instRecParTel (sigRecs sig rn)) ] Arguments n p) × Arguments n args)
Supports (suc n) (TyAnn l w d) = Supports n l × (Supports n w × Supports n d)
Supports (suc n) (TyConv d CTypeRefl) = Supports n d
Supports {Γ = Γ} {a = a} (suc n) (TyConv d cv@(CType _ _)) =
  Supports n d × (C.TypesOK cv × Formation n Γ a)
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

@0 form : ∀ {Γ : Context α} {a : Type α} (n : Nat) → Formation n Γ a → Family Γ a
@0 by-head : ∀ {Γ : Context α} {a : Type α} (n : Nat) (c : Head a) → ByHead n Γ c → Family Γ a

form {Γ = Γ} {a} n = by-head {Γ = Γ} n (classify a)
by-head n level-head _ _ = level-type
by-head {Γ = Γ} n (sort-head _ k) (refl , h) {σ = σ} {Δ} e =
  transport (I.Formed Δ) (sym (subst-sortType σ k))
    (sort-formed {Γ = Δ} {s = substSort σ k} (h {Δ = Δ} {σ} e))
by-head {Γ = Γ} {El s t} n other-head (ord , d , h) =
  ordinary-family {Γ = Γ} {s} {t} ord (derive n d h)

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
derive {Γ = Γ} {u = TAnn u _} {a = a} (suc n) (TyAnn l w d) (z , p , q) =
  annotate {Γ = Γ} {u = u} {a = a} (derive n l z) (derive n w p) (derive n d q)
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
derive {Γ = Γ} {u = TDef f} {a} (suc n) TyDef h {σ = σ} {Δ} e =
  let eq = subst-getType σ f
      wf = transport (I.Formed Δ) eq (form {Γ = Γ} {a} n h e)
  in transport (λ b → Δ ⊢ⁱ TDef f ∶ b) (sym eq) (TyDef , attach TyDef wf 0 tt)
derive (suc n) (TyLam _) ()
derive {Γ = Γ} {u = TApp f v} (suc n) (TyApp {x = x} {c = c} {q = q} {b = b} d t)
  (p , r , h) = application {x = x} {Γ} {_} {q} {b} {f} {v} {c}
    (derive n d p) (derive n t r) (form {Γ = Γ , x ∶ b} {c} n h)
derive (suc n) (TyLet _ _) ()
derive (suc n) (TyCase _ _ _ _) ()
derive (suc n) (TyProj _ _ _) ()
derive (suc n) (TyPi _ _ _ _) ()
derive {Γ = Γ} {a = a} (suc n) (TyConv d cv@(CType _ _)) (p , r , h) {σ = σ} {Δ} e =
  I.cast (derive n d p e) (C.types {σ = σ} {Γ} {Δ} (equations (snd e)) cv r)
    (form {Γ = Γ} {a} n h e)

derive-args n TyNil _ = tt
derive-args n (TyCons t ts) (p , q) = derive n t p , derive-args n ts q

@0 prepare : ∀ {Γ : Context α} {us : TermS α r} {tel}
  (n : Nat) (ds : Γ ⊢ˢ us ∶ tel) → Arguments n ds → Ready Γ us tel
prepare n ds h = ds , derive-args n ds h

-- Supply canonical-form lemmas directly from the structural certificate.
@0 spine-safe : (n : Nat) (d : Γ ⊢ u ∶ a) → Supports n d → SpineHeadSafe d
spine-safe zero _ ()
spine-safe (suc n) (TyConv d CTypeRefl) h = spine-safe n d h
spine-safe (suc n) (TyConv d (CType _ ct)) (h , (_ , k) , _) =
  spine-safe n d h , C.head-safe ct k
spine-safe (suc _) TyTVar _ = tt
spine-safe (suc _) TyDef _ = tt
spine-safe (suc _) (TyData _ _) _ = tt
spine-safe (suc _) (TyRec _) _ = tt
spine-safe (suc _) (TyDataCon _) _ = tt
spine-safe (suc _) (TyRecCon _) _ = tt
spine-safe (suc _) (TyLam _) _ = tt
spine-safe (suc _) (TyApp _ _) _ = tt
spine-safe (suc _) (TyCase _ _ _ _) _ = tt
spine-safe (suc _) (TyProj _ _ _) _ = tt
spine-safe (suc _) (TyPi _ _ _ _) _ = tt
spine-safe (suc _) (TyType _) _ = tt
spine-safe (suc _) (TyProp _) _ = tt
spine-safe (suc _) (TySSet _) _ = tt
spine-safe (suc _) TyInf _ = tt
spine-safe (suc _) TyPropInf _ = tt
spine-safe (suc _) TySSetInf _ = tt
spine-safe (suc _) TyLevel _ = tt
spine-safe (suc _) TyLZero _ = tt
spine-safe (suc _) (TyLSuc _) _ = tt
spine-safe (suc _) (TyLMax _ _) _ = tt
spine-safe (suc _) (TyPrimTy _) _ = tt
spine-safe (suc _) (TyLit _) _ = tt
spine-safe (suc _) (TyLet _ _) _ = tt
spine-safe (suc _) (TyAnn _ _ _) _ = tt
