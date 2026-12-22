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
open import Agda.Core.Metatheory.CoreSubjectReduction using (ReducesTo-refl-Pi)
import Agda.Core.Metatheory.MobileInstantiationAudit as A
import Agda.Core.Metatheory.MobileFormationAudit as P
import Agda.Core.Metatheory.MobileFormation as M
import Agda.Core.Metatheory.DerivationMobility as D
import Agda.Core.Metatheory.ConversionFormation as C
import Agda.Core.Metatheory.ComputedSyntax as E
import Agda.Core.Metatheory.DependentTransport as Old
import Agda.Core.Metatheory.FormationObligations as F
import Agda.Core.Metatheory.IntrinsicChecker as I

module Agda.Core.Metatheory.ConversionFormationAudit where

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
  unfolding ScopeThings RScope extScope subExtScope subToSubst A.applied A.instantiated

  -- A computed type occurs on both sides of the arrow.
  @0 old-miss : present (Old.same-type A.instantiated A.instantiated) → ⊥
  old-miss ()

  @0 exact : present (E.same-type A.instantiated A.instantiated)
  exact = tt

  @0 target : Type mempty
  target = El levelSort (unType A.instantiated)

  @0 different : present (E.same-type A.instantiated target) → ⊥
  different ()

  @0 no-shape : present (M.recognize CtxEmpty target) → ⊥
  no-shape ()

  -- The product was stored at max zero zero. Change it to zero.
  @0 cv : CtxEmpty ⊢ A.instantiated ≅ᵀ target
  cv = CType (CSortTyp (LLMaxL LLZero LLZero) LLZero)
    (CTRedR ReducesTo-refl-Pi CTRefl)

  @0 converted : CtxEmpty ⊢ TApp P.identity A.computed ∶ target
  converted = TyConv A.applied cv

  @0 mobile : present (D.infer converted)
  mobile = tt

  @0 checked : Certified converted
  checked = extract (runTCM (F.validate 6 converted) ρ) tt

  @0 direct-fails : ok (runTCM (I.formed 6 CtxEmpty target) ρ) → ⊥
  direct-fails ()

  -- Reduction can discard an ill-typed argument. The level comparison
  -- succeeds but cannot supply typing evidence for the target.
  @0 malformed : Term mempty
  malformed = TLet "bad" (TApp TLZero TLZero) TLZero

  @0 bad : CtxEmpty ⊢ A.instantiated ≅ᵀ El (STyp malformed) (unType A.instantiated)
  bad = CType (CSortTyp (LLMaxL LLZero LLZero)
    (LLRedL (⟨ sing sig ⟩ (fuel 4 ⟨ refl ⟩)) LLZero)) CTRefl

  @0 no-transfer : present (C.plan bad) → ⊥
  no-transfer ()

  @0 no-mobility : present (D.infer (TyConv A.applied bad)) → ⊥
  no-mobility ()

  @0 reject : ok (runTCM (F.validate 6 (TyConv A.applied bad)) ρ) → ⊥
  reject ()

  -- Distinct expressions with a common reduct. Only the well-typed
  -- computation gets a certificate, even at depth zero.
  @0 good-head : CtxEmpty ⊢ levelType ≅ᵀ El levelSort A.computed
  good-head = CType CSortRefl (CTRedR (⟨ sing sig ⟩ (fuel 4 ⟨ refl ⟩)) CTRefl)

  @0 good-cast : CtxEmpty ⊢ TLZero ∶ El levelSort A.computed
  good-cast = TyConv TyLZero good-head

  @0 good-mobile : present (D.infer good-cast)
  good-mobile = tt

  @0 good-zero : Certified good-cast
  good-zero = extract (runTCM (F.validate 0 good-cast) ρ) tt

  @0 old-zero : ok (runTCM (I.formed 0 CtxEmpty (El levelSort A.computed)) ρ) → ⊥
  old-zero ()

  @0 broken : Term mempty
  broken = TLet "k" (TApp TLZero TLZero) TLevel

  @0 bad-head : CtxEmpty ⊢ levelType ≅ᵀ El levelSort broken
  bad-head = CType CSortRefl (CTRedR (⟨ sing sig ⟩ (fuel 4 ⟨ refl ⟩)) CTRefl)

  @0 bad-recovery : present (C.plan bad-head) → ⊥
  bad-recovery ()

  @0 bad-validation : ok (runTCM (F.validate 6 (TyConv TyLZero bad-head)) ρ) → ⊥
  bad-validation ()

  @0 distinct-binders : present (E.same-term A.computed (TLet "other" TLZero TLevel)) → ⊥
  distinct-binders ()

  @0 compare-redex : present (E.same-term
    (TApp (TLam "i" (TVar (⟨ "i" ⟩ inHere))) (A.computed))
    (TApp (TLam "i" (TVar (⟨ "i" ⟩ inHere))) (A.computed)))
  compare-redex = tt

  -- Equality inside a sort annotation must descend through its let.
  @0 computed-level : Term mempty
  computed-level = TLet "j" TLZero (TVar (⟨ "j" ⟩ inHere))

  @0 computed-universe : Type mempty
  computed-universe = sortType (SSSet computed-level)

  @0 skipped-by-fast-test : present (Old.same-type computed-universe computed-universe) → ⊥
  skipped-by-fast-test ()

  @0 formed-under-weakening : present (M.recognize CtxEmpty computed-universe)
  formed-under-weakening = tt
