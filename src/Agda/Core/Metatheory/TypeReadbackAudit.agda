{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Checkers.TypeCheck
open import Agda.Core.TCM.Instances
open import Agda.Core.Metatheory.AuditSupport
open import Agda.Core.Metatheory.BranchAudit using (branch-globals; sig)
import Agda.Core.Metatheory.FormationObligations as F
import Agda.Core.Metatheory.IntrinsicChecker as I

import Agda.Core.Metatheory.IntrinsicApplication as A
import Agda.Core.Metatheory.ResultFormation as R

import Agda.Core.Metatheory.TypeReadback as T
import Agda.Core.Metatheory.IntrinsicSubstitution as S
import Agda.Core.Metatheory.PolyRecognition as P
import Agda.Core.Metatheory.PolyImages as M

module Agda.Core.Metatheory.TypeReadbackAudit where

private
  instance
    @0 ig : Globals
    ig = branch-globals
  @0 ρ : TCEnv
  ρ = MkTCEnv (sing sig) (fuel 24)

  @0 present : ∀ {P : Set} → Maybe P → Set
  present (Just _) = ⊤
  present Nothing = ⊥

  @0 require-present : ∀ {P : Set} (r : Maybe P) → present r → P
  require-present (Just p) _ = p

opaque
  unfolding ScopeThings RScope extScope subExtScope subToSubst R.bound R.premise

  @0 code : ∀ {@0 α} → Term α
  code = TLet "k" TLZero TLevel

  @0 typed : ∀ {@0 α} {Γ : Context α} → Γ ⊢ⁱ code ∶ sortType levelSort
  typed {Γ = Γ} =
    let d = TyLet {Γ = Γ} {a = levelType} {x = "k"} {b = sortType levelSort} TyLZero TyLevel
    in d , extract (runTCM (F.validate 0 d) ρ) tt

  @0 ref : Type (mempty ▸ "A")
  ref = El levelSort (TVar (⟨ "A" ⟩ inHere))

  @0 actual : S.Formed CtxEmpty (El levelSort code)
  actual = require-present (R.recognize {Γ = CtxEmpty} {x = "A"}
    {a = sortType levelSort} {v = code} A.argument ref) tt typed

  @0 local-result : S.Formed CtxEmpty (El levelSort code)
  local-result = require-present (R.recognize {Γ = CtxEmpty} {x = "A"}
    {a = sortType levelSort} {v = code} A.binding ref) tt typed

  @0 direct-fails : ok (runTCM (I.formed 0 CtxEmpty (El levelSort code)) ρ) → ⊥
  direct-fails ()

  @0 mobile : M.Image CtxEmpty code (sortType levelSort)
  mobile = T.mobile-image {l = TLZero} {u = code} tt (λ cw → typed)

  @0 arrow : Type (mempty ▸ "A")
  arrow = El (piSort {x = "x"} levelSort levelSort) (TPi QOmega "x" ref
    (weakenType (subBindDrop subRefl) ref))

  @0 nested : R.Result CtxEmpty (sortType levelSort) code arrow
  nested = R.via-image {x = "A"} {c = arrow} A.argument
    (snd (require-present (P.family (CtxEmpty , "A" ∶ sortType levelSort) arrow) tt)) mobile

  @0 mismatch : present (R.recognize {Γ = CtxEmpty} {x = "A"}
    {a = levelType} {v = code} A.argument ref) → ⊥
  mismatch ()

  @0 wrong-sort : present (T.align {α = mempty} (boundary (El levelSort (TSort levelSort)))) → ⊥
  wrong-sort ()

  @0 casts : Nat → CtxEmpty ⊢ⁱ TSort levelSort ∶ sortType (sucSort levelSort)
  casts zero = TyType TyLZero , extract (runTCM (F.validate 0 (TyType TyLZero)) ρ) tt
  casts (suc n) = S.cast (casts n) CTypeRefl (S.formed (casts n))

  @0 unbounded : Nat → S.Formed CtxEmpty (sortType levelSort)
  unbounded n = T.readback {s = sucSort levelSort} {u = TSort levelSort} refl (casts n)

  @0 automatic-nested : R.Result CtxEmpty (sortType levelSort) code arrow
  automatic-nested = require-present (R.recognize {Γ = CtxEmpty} {x = "A"}
    {a = sortType levelSort} {v = code} A.binding arrow) tt
