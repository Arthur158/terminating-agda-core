{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.TCM.Instances
open import Agda.Core.Metatheory.AuditSupport
open import Agda.Core.Metatheory.BranchAudit using (branch-globals; sig)
import Agda.Core.Metatheory.MobileFormationAudit as P
import Agda.Core.Metatheory.MobileFormation as M
import Agda.Core.Metatheory.DerivationMobility as D
import Agda.Core.Metatheory.ConversionFormation as C
import Agda.Core.Metatheory.FormationObligations as F

open import Agda.Core.Metatheory.TypeSchemes using (pi)
open import Agda.Core.Checkers.Converter using (convertType)
module Agda.Core.Metatheory.UniverseLookupAudit where

private
  instance
    @0 ig : Globals
    ig = branch-globals

  @0 ρ : TCEnv
  ρ = MkTCEnv (sing sig) (fuel 24)

  @0 present : ∀ {P : Set} → Maybe P → Set
  present (Just _) = ⊤
  present Nothing = ⊥

opaque
  unfolding ScopeThings RScope extScope subExtScope subToSubst P.id-proof P.scheme P.arrow P.ref P.result

  @0 declared : Term mempty → Type mempty
  declared u = El (sucSort levelSort) (TLet "k" u (TSort levelSort))

  @0 ctx : Term mempty → Context (mempty ▸ "A")
  ctx u = CtxEmpty , "A" ∶ declared u

  @0 exact-miss : present (M.search 0 (fuel 24) (ctx TLZero) P.ref) → ⊥
  exact-miss ()

  @0 exhausted : present (M.search 1 None (ctx TLZero) P.ref) → ⊥
  exhausted ()

  @0 recovered : present (M.extended (ctx TLZero) P.ref)
  recovered = tt

  @0 target : Term mempty → Type mempty
  target u = pi {x = "A"} QOmega (declared u) P.arrow

  @0 cv : ∀ u → CtxEmpty ⊢ P.scheme ≅ᵀ target u
  cv u = CType CSortRefl (CTPi
    (CType CSortRefl (CTRedR (⟨ sing sig ⟩ (fuel 4 ⟨ refl ⟩)) CTRefl)) CTypeRefl)

  @0 converted : CtxEmpty ⊢ P.identity ∶ target TLZero
  converted = TyConv P.id-proof (cv TLZero)

  @0 transferred : present (C.plan (cv TLZero))
  transferred = tt

  @0 mobile : present (D.infer converted)
  mobile = tt

  @0 checked : Certified converted
  checked = extract (runTCM (F.validate 6 converted) ρ) tt

  @0 bad : Term mempty
  bad = TApp TLZero TLZero

  @0 raw-converts : ok (runTCM (convertType (ctx bad)
    (lookupVar (ctx bad) (⟨ "A" ⟩ inHere)) (sortType levelSort)) ρ)
  raw-converts = tt

  @0 unsafe-lookup : present (M.extended (ctx bad) P.ref) → ⊥
  unsafe-lookup ()

  @0 unsafe-cast : present (C.plan (cv bad)) → ⊥
  unsafe-cast ()

  @0 wrong-universe : present (M.extended (ctx TLZero)
    (El (sucSort levelSort) (TVar (⟨ "A" ⟩ inHere)))) → ⊥
  wrong-universe ()

  @0 levels : Term mempty → Context (mempty ▸ "i")
  levels u = CtxEmpty , "i" ∶ El levelSort (TLet "k" u TLevel)

  @0 open-sort : Type (mempty ▸ "i")
  open-sort = sortType (STyp (TLSuc (TVar (⟨ "i" ⟩ inHere))))

  @0 via-level : present (M.extended (levels TLZero) open-sort)
  via-level = tt

  @0 bad-level : present (M.extended (levels bad) open-sort) → ⊥
  bad-level ()

  @0 level-exhausted : present (M.search 1 None (levels TLZero) open-sort) → ⊥
  level-exhausted ()

  @0 exact-without-fuel : present
    (M.search 0 None (CtxEmpty , "A" ∶ sortType levelSort) P.ref)
  exact-without-fuel = tt
