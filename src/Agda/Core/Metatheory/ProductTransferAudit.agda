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
import Agda.Core.Metatheory.IntrinsicChecker as I

open import Agda.Core.Metatheory.TypeSchemes using (pi)
module Agda.Core.Metatheory.ProductTransferAudit where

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

  -- Both computations return the outer A, at different binder depths.
  @0 target : Term (mempty ▸ "A") → Type mempty
  target u = pi {x = "A"} QOmega (sortType levelSort)
    (pi {x = "x"} QOmega
      (El levelSort (TLet "d" u (TVar (⟨ "A" ⟩ inThere inHere))))
      (El levelSort (TLet "c" TLZero (TVar (⟨ "A" ⟩ inThere (inThere inHere))))))

  @0 cv : ∀ u → CtxEmpty ⊢ P.scheme ≅ᵀ target u
  cv u = CType CSortRefl (CTPi CTypeRefl (CType CSortRefl (CTPi
    (CType CSortRefl (CTRedR (⟨ sing sig ⟩ (fuel 4 ⟨ refl ⟩)) CTRefl))
    (CType CSortRefl (CTRedR (⟨ sing sig ⟩ (fuel 4 ⟨ refl ⟩)) CTRefl)))))

  @0 old : present (M.recognize CtxEmpty (target TLZero)) → ⊥
  old ()

  @0 recovered : present (C.plan (cv TLZero))
  recovered = tt

  @0 converted : CtxEmpty ⊢ P.identity ∶ target TLZero
  converted = TyConv P.id-proof (cv TLZero)

  @0 mobile : present (D.infer converted)
  mobile = tt

  @0 checked : Certified converted
  checked = extract (runTCM (F.validate 6 converted) ρ) tt

  @0 direct-fails : ok (runTCM (I.formed 6 CtxEmpty (target TLZero)) ρ) → ⊥
  direct-fails ()

  @0 bad : Term (mempty ▸ "A")
  bad = TApp TLZero TLZero

  @0 blocked : present (C.plan (cv bad)) → ⊥
  blocked ()

  @0 rejected : ok (runTCM (F.validate 6 (TyConv P.id-proof (cv bad))) ρ) → ⊥
  rejected ()

  -- Bind the entire converted type and use it as an application result.
  -- This exercises variable lookup, lambda formation and substitution.
  @0 body-type : Type (mempty ▸ "f")
  body-type = weakenType (subBindDrop subRefl) (target TLZero)

  @0 applied : CtxEmpty ⊢
    TApp (TLam "f" (TVar (⟨ "f" ⟩ inHere))) P.identity ∶ target TLZero
  applied = TyApp {x = "f"} {c = body-type} {q = QOmega} {b = target TLZero}
    (TyLam {a = target TLZero} {b = body-type} TyTVar) converted

  @0 application-mobile : present (D.infer applied)
  application-mobile = tt

  -- Selecting x in place of A would make a value serve as a type.
  @0 wrong-slot : Type mempty
  wrong-slot = pi {x = "A"} QOmega (sortType levelSort)
    (pi {x = "x"} QOmega P.ref
      (El levelSort (TLet "c" TLZero (TVar (⟨ "x" ⟩ inThere inHere)))))

  @0 wrong-slot-rejected : present (M.extended CtxEmpty wrong-slot) → ⊥
  wrong-slot-rejected ()
