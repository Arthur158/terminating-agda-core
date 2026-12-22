{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.BranchAudit using (branch-globals; sig)

import Agda.Core.Metatheory.IntrinsicApplication as A
import Agda.Core.Metatheory.ResultFormation as R

import Agda.Core.Metatheory.IntrinsicSubstitution as S
open import Agda.Core.Metatheory.TypeSchemes using (pi)

import Agda.Core.Metatheory.MobileImages as B
import Agda.Core.Metatheory.LevelFamilies as L
import Agda.Core.Metatheory.MobileFormation as M
import Agda.Core.Metatheory.DerivationMobility as D
import Agda.Core.Metatheory.SimpleRecognition as Old

module Agda.Core.Metatheory.MobileFormationAudit where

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
  unfolding ScopeThings RScope extScope subExtScope subToSubst R.premise B.lift B.single L.lower

  @0 ref : Type (mempty ▸ "A")
  ref = El levelSort (TVar (⟨ "A" ⟩ inHere))

  @0 result : Type (mempty ▸ "A" ▸ "x")
  result = El levelSort (TVar (⟨ "A" ⟩ inThere inHere))

  @0 arrow : Type (mempty ▸ "A")
  arrow = pi {x = "x"} QOmega ref result

  @0 scheme : Type mempty
  scheme = pi {x = "A"} QOmega (sortType levelSort) arrow

  @0 outside : present (Old.shape scheme) → ⊥
  outside ()

  @0 identity : Term mempty
  identity = TLam "A" (TLam "x" (TVar (⟨ "x" ⟩ inHere)))

  @0 id-proof : CtxEmpty ⊢ identity ∶ scheme
  id-proof = TyLam {a = sortType levelSort} {b = arrow}
    (TyLam {a = ref} {b = result} TyTVar)

  @0 general : D.Witness CtxEmpty identity scheme
  general = require-present (D.infer id-proof) tt

  @0 use-id : Term mempty
  use-id = TApp (TApp identity TLevel) TLZero

  @0 use-proof : CtxEmpty ⊢ use-id ∶ levelType
  use-proof = TyApp {x = "x"} {c = levelType} {q = QOmega} {b = levelType}
    (TyApp {x = "A"} {c = arrow} {q = QOmega} {b = sortType levelSort} id-proof TyLevel) TyLZero

  @0 nested : Type (mempty ▸ "i")
  nested = pi {x = "j"} QOmega levelType (sortType (SSSet (TLMax
    (TVar (⟨ "i" ⟩ inThere inHere)) (TVar (⟨ "j" ⟩ inHere)))))

  @0 needs-derivation : present (R.recognize {Γ = CtxEmpty} {x = "i"}
    {a = levelType} {v = use-id} A.argument nested) → ⊥
  needs-derivation ()

  @0 recovered : R.Result CtxEmpty levelType use-id nested
  recovered = require-present (R.from-typing {x = "i"} A.argument use-proof nested) tt

  @0 actual : S.Formed CtxEmpty (substTop (singScope CtxEmpty) use-id nested)
  actual = recovered (B.now (D.Witness.later (require-present (D.infer use-proof) tt)))

  @0 dep : Type mempty
  dep = pi {x = "i"} QOmega levelType (sortType (SProp (TVar (⟨ "i" ⟩ inHere))))

  @0 product-proof : CtxEmpty ⊢ unType dep ∶ sortType (typeSort dep)
  product-proof = TyPi {x = "i"} {q = QOmega} TyLZero (TyLSuc TyTVar) TyLevel (TyProp TyTVar)

  @0 pi-ok : D.Witness CtxEmpty (unType dep) (sortType (typeSort dep))
  pi-ok = require-present (D.infer product-proof) tt

  @0 wrong-slot : present (M.recognize (CtxEmpty , "A" ∶ sortType (SProp TLZero)) ref) → ⊥
  wrong-slot ()

  @0 wrong-sort : present (M.recognize CtxEmpty (El levelSort (unType dep))) → ⊥
  wrong-sort ()

  -- The body computes a universe level with a let. Its codomain is
  -- recovered from the premise, without comparing the let to itself.
  @0 computed : Term (mempty ▸ "z")
  computed = TLet "k" TLZero (TVar (⟨ "k" ⟩ inHere))

  @0 computed-type : Type (mempty ▸ "z")
  computed-type = sortType (STyp (TLSuc computed))

  @0 computed-outside : present (Old.shape computed-type) → ⊥
  computed-outside ()

  @0 abstraction : CtxEmpty ⊢ TLam "z" (TSort (STyp computed)) ∶
    pi {x = "z"} QOmega levelType computed-type
  abstraction = TyLam {a = levelType} {b = computed-type}
    (TyType (TyLet {a = levelType} {b = levelType} TyLZero TyTVar))

  @0 computation-ok : present (D.infer abstraction)
  computation-ok = tt
