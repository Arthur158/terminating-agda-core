{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.TCM.Instances
open import Agda.Core.Metatheory.IntrinsicSubstitution using (Formed)
open import Agda.Core.Metatheory.IntrinsicFormation using (formation)
open import Agda.Core.Metatheory.SimpleWeakening using (StableType)
open import Agda.Core.Metatheory.TypedCheckerCompleteness using (Valid)
open import Agda.Core.Metatheory.CoreTypingMetatheory using
  (ctxWk-refl; ctxWk-extend; ctxWk-let; weaken-getType)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (weakenType-id)
open import Agda.Core.Metatheory.PublicRunValidity using (module Runs)
import Agda.Core.Metatheory.MobileContext as E
import Agda.Core.Metatheory.CheckerCoverage as C

module Agda.Core.Metatheory.LookupRunValidity
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u : Term α
  @0 a : Type α

-- Only closed declaration types must be stable. There is no assumption
-- about the body or opacity of a global, or about a particular lookup.
@0 GlobalsOK : Set
GlobalsOK = (f : NameIn defScope) → StableType CtxEmpty (getType sig f)

@0 global : GlobalsOK → (Γ : Context α) → (f : NameIn defScope) →
  StableType Γ (getType sig f)
global h CtxEmpty f = h f
global h (CtxExtend Γ x a) f = transport (StableType (CtxExtend Γ x a))
  (weaken-getType (subBindDrop {y = x} subRefl) f)
  (E.push (ctxWk-extend Γ a) (global h Γ f))
global h (CtxLet Γ x u a) f = transport (StableType (CtxLet Γ x u a))
  (weaken-getType (subBindDrop {y = x} subRefl) f)
  (E.push (ctxWk-let Γ u a) (global h Γ f))

@0 now : StableType Γ a → Formed Γ a
now {Γ = Γ} {a} h = transport (Formed Γ) (weakenType-id a)
  (StableType.at-type h (ctxWk-refl Γ))

data Environment : ∀ {@0 α} → Context α → Set where
  empty : Environment CtxEmpty
  extend-env : ∀ {Γ : Context α} {x a} → Environment Γ → StableType Γ a →
    Environment (CtxExtend Γ x a)
  define : ∀ {Γ : Context α} {x u a} → Environment Γ → StableType Γ a → Γ ⊢ⁱ u ∶ a →
    Environment (CtxLet Γ x u a)

@0 valid : Environment Γ → Valid Γ
valid empty = Valid.empty
valid (extend-env {a = a} g h) = Valid.extend (valid g) (fst (snd (now h))) (formation {a = a} (now h))
valid (define {a = a} g h t) = Valid.let-valid (valid g) (fst (snd (now h))) (formation {a = a} (now h)) t

@0 entries : Environment Γ → E.Entries Γ
entries empty = E.empty
entries (extend-env g h) = E.extend (entries g) h
entries (define g h _) = E.declare-let (entries g) h

data LookupTerm : ∀ {@0 α} → Term α → Set where
  local : ∀ {i : NameIn α} → LookupTerm (TVar i)
  reference : ∀ {f} → LookupTerm {α} (TDef f)
  level : LookupTerm {α} TLevel
  base : LookupTerm {α} TLZero
  rise : ∀ {t : Term α} → LookupTerm t → LookupTerm (TLSuc t)
  join : ∀ {t v : Term α} → LookupTerm t → LookupTerm v → LookupTerm (TLMax t v)
  prim-code : ∀ {pt} → LookupTerm {α} (TPrimTy pt)
  literal : ∀ {l} → LookupTerm {α} (TLit l)

module With {@0 α : Scope Name} {Γ : Context α} (@0 globals-ok : GlobalsOK) (@0 env : Environment Γ) where
  @0 cover : ∀ {u} → LookupTerm u → C.Covered Γ u
  cover (local {i = i}) = C.var i (E.current (entries env) i)
  cover (reference {f = f}) = C.def f (now (global globals-ok _ f))
  cover level = C.level
  cover base = C.lzero
  cover (rise t) = C.lsuc (cover t)
  cover (join t v) = C.lmax (cover t) (cover v)
  cover (prim-code {pt = pt}) = C.prim-term pt
  cover (literal {l = l}) = C.literal l

  @0 inferred : ∀ {u a} → LookupTerm u → (ρ : TCEnv) (d : Γ ⊢ u ∶ a) →
    Runs.Infer ρ d → Certified d
  inferred l ρ d = C.public-infer (cover l) ρ {r = _ , d}

  @0 checked : ∀ {u a} → LookupTerm u → C.TypeCovered Γ a → (ρ : TCEnv) (d : Γ ⊢ u ∶ a) →
    Runs.Check ρ d → Certified d
  checked l w ρ d = C.public-covered (cover l) w ρ {d = d}
