{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.BranchAudit using (branch-globals; sig)
open import Agda.Core.Metatheory.SimpleWeakening using (Mobile; StableType)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (CtxWk)
import Agda.Core.Metatheory.MobileImagesAudit as A
import Agda.Core.Metatheory.MobileFormationAudit as P
import Agda.Core.Metatheory.MobileImages as B
import Agda.Core.Metatheory.MobileFormation as M
import Agda.Core.Metatheory.MobileInstantiation as R
import Agda.Core.Metatheory.DerivationMobility as D

module Agda.Core.Metatheory.MobileInstantiationAudit where

private
  instance
    @0 ig : Globals
    ig = branch-globals

  @0 present : ∀ {P : Set} → Maybe P → Set
  present (Just _) = ⊤
  present Nothing = ⊥

  @0 require-present : ∀ {P : Set} (r : Maybe P) → present r → P
  require-present (Just p) _ = p

opaque
  unfolding ScopeThings RScope extScope subExtScope subToSubst B.single B.lift
    A.application A.binding A.out A.family A.as-type A.code P.id-proof P.arrow

  -- A.family uses the outer i below j and another i. A proof for an
  -- arbitrary mobile argument survives both binders and every later weakening.
  @0 all-levels : (v : Term mempty) → Mobile CtxEmpty v levelType →
    StableType CtxEmpty (substTop (singScope CtxEmpty) v A.family)
  all-levels v m = require-present (R.instantiate
    (idSubst (singScope CtxEmpty) ▹ "i" ↦ v) CtxEmpty
    (B.single {x = "i"} {a = levelType} m) A.family) tt

  @0 previously-missing : present (M.recognize CtxEmpty A.out) → ⊥
  previously-missing ()

  @0 app-later : ∀ {@0 β} {Δ : Context β} {p : mempty ⊆ β} →
    CtxWk p CtxEmpty Δ →
    Δ ⊢ⁱ weakenTerm p (TApp (TLam "i" A.body) A.v) ∶ weakenType p A.out
  app-later = D.Witness.later (require-present (D.infer A.application) tt)

  @0 let-later : ∀ {@0 β} {Δ : Context β} {p : mempty ⊆ β} →
    CtxWk p CtxEmpty Δ →
    Δ ⊢ⁱ weakenTerm p (TLet "i" A.v A.body) ∶ weakenType p A.out
  let-later = D.Witness.later (require-present (D.infer A.binding) tt)

  @0 code-mobile : Mobile CtxEmpty A.ty (sortType levelSort)
  code-mobile = D.Witness.later (require-present (D.infer A.code) tt)

  @0 code-result : StableType CtxEmpty (substTop (singScope CtxEmpty) A.ty A.as-type)
  code-result = require-present (R.instantiate (idSubst (singScope CtxEmpty) ▹ "i" ↦ A.ty)
    CtxEmpty (B.single {x = "i"} {a = sortType levelSort}
      code-mobile) A.as-type) tt

  @0 wrong-use : present (R.instantiate (idSubst (singScope CtxEmpty) ▹ "i" ↦ A.ty)
    CtxEmpty (B.single {x = "i"} {a = sortType levelSort}
      code-mobile) A.family) → ⊥
  wrong-use ()

  -- Instantiate polymorphic identity at a type computed by a let.
  -- Both the domain and codomain of the result mention that computation.
  @0 computed : Term mempty
  computed = TLet "k" TLZero TLevel

  @0 input : CtxEmpty ⊢ computed ∶ sortType levelSort
  input = TyLet {a = levelType} {b = sortType levelSort} TyLZero TyLevel

  @0 instantiated : Type mempty
  instantiated = substTop (singScope CtxEmpty) computed P.arrow

  @0 no-shape : present (M.recognize CtxEmpty instantiated) → ⊥
  no-shape ()

  @0 applied : CtxEmpty ⊢ TApp P.identity computed ∶ instantiated
  applied = TyApp {x = "A"} {c = P.arrow} {q = QOmega} {b = sortType levelSort}
    P.id-proof input

  @0 defined : CtxEmpty ⊢ TLet "A" computed
    (TLam "x" (TVar (⟨ "x" ⟩ inHere))) ∶ instantiated
  defined = TyLet {a = sortType levelSort} {b = P.arrow} input
    (TyLam {a = P.ref} {b = P.result} TyTVar)

  @0 applied-ok : present (D.infer applied)
  applied-ok = tt

  @0 defined-ok : present (D.infer defined)
  defined-ok = tt
