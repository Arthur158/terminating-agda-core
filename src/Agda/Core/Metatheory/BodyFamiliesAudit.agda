{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.AuditSupport
open import Agda.Core.Metatheory.BranchAudit using (branch-globals; sig)
import Agda.Core.Metatheory.DerivationMobility as D

import Agda.Core.Metatheory.MobileContext as E
import Agda.Core.Metatheory.MobileContextAudit as C
import Agda.Core.Metatheory.MobileInstantiation as R
import Agda.Core.Metatheory.MobileImages as B
import Agda.Core.Metatheory.IntrinsicSubstitution as I
import Agda.Core.Metatheory.BodyFamilies as F
import Agda.Core.Metatheory.FormationObligations as V
import Agda.Core.Metatheory.IntrinsicApplication as A
import Agda.Core.Metatheory.ResultFormation as R0
import Agda.Core.Metatheory.MobileFormation as M
open import Agda.Core.TCM.Instances
module Agda.Core.Metatheory.BodyFamiliesAudit where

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
  unfolding ScopeThings RScope extScope subExtScope subToSubst B.single B.lift R0.premise
    C.Γ C.domain C.code

  -- A is declared at a beta-redex. Lookup gives its typing under
  -- substitution even though the type itself fails automatic recognition.
  @0 out : Type (mempty ▸ "A")
  out = lookupVar C.Γ (⟨ "A" ⟩ inHere)

  @0 cod : Type (mempty ▸ "A" ▸ "i")
  cod = weakenType (subBindDrop subRefl) out

  @0 older : Term (mempty ▸ "A" ▸ "i")
  older = TVar (⟨ "A" ⟩ inThere inHere)

  @0 app : C.Γ ⊢ TApp (TLam "i" older) TLZero ∶ out
  app = TyApp {x = "i"} {c = cod} {q = QOmega} {b = levelType}
    (TyLam {a = levelType} {b = cod} TyTVar) TyLZero

  @0 binding : C.Γ ⊢ TLet "i" TLZero older ∶ out
  binding = TyLet {a = levelType} {b = cod} TyLZero TyTVar

  @0 no-image : present (R.result-in {x = "i"} {Γ = C.Γ} {v = TLZero} {a = levelType}
    (E.supplied C.table) (λ _ → I.zero-level) cod) → ⊥
  no-image ()

  @0 app-ok : present (D.infer-in C.table app)
  app-ok = tt

  @0 binding-ok : present (D.infer-in C.table binding)
  binding-ok = tt

  @0 app-family : present (F.body app)
  app-family = tt

  @0 binding-family : present (F.body binding)
  binding-family = tt

  @0 nested : C.Γ ⊢ TLet "i" TLZero
    (TApp (TLam "i" (TVar (⟨ "A" ⟩ inThere (inThere inHere)))) (TLSuc TLZero)) ∶ out
  nested = TyLet {a = levelType} {b = cod} TyLZero
    (TyApp {x = "i"} {c = weakenType (subBindDrop subRefl) cod} {q = QOmega} {b = levelType}
      (TyLam {a = levelType} {b = weakenType (subBindDrop subRefl) cod} TyTVar)
      (TyLSuc TyLZero))

  @0 nested-family : present (F.body nested)
  nested-family = tt

  @0 nested-ok : present (D.infer-in C.table nested)
  nested-ok = tt

  -- A family discharges the parent's local obligation. The cast and
  -- variable still need their own certificates.
  @0 input : CtxEmpty ⊢ TLevel ∶ C.domain
  input = TyConv TyLevel (CType CSortRefl
    (CTRedR (⟨ sing sig ⟩ (fuel 8 ⟨ refl ⟩)) CTRefl))

  @0 closed : CtxEmpty ⊢ TLet "A" TLevel (TVar (⟨ "A" ⟩ inHere)) ∶ C.domain
  closed = TyLet {a = C.domain} {b = out} input TyTVar

  @0 direct-miss : present (R0.from-typing {x = "A"} A.binding input out) → ⊥
  direct-miss ()

  @0 parent : V.Required closed
  parent = tt

  @0 closed-app : CtxEmpty ⊢ TApp (TLam "A" (TVar (⟨ "A" ⟩ inHere))) TLevel ∶ C.domain
  closed-app = TyApp {x = "A"} {c = out} {q = QOmega} {b = C.domain}
    (TyLam {a = C.domain} {b = out} TyTVar) input

  @0 app-parent : V.Required closed-app
  app-parent = tt

  @0 bad : Type mempty
  bad = El levelSort (TLet "k" (TApp TLZero TLZero) TLevel)

  @0 unsafe : CtxEmpty ⊢ TLZero ∶ bad
  unsafe = TyConv TyLZero (CType CSortRefl
    (CTRedR (⟨ sing sig ⟩ (fuel 4 ⟨ refl ⟩)) CTRefl))

  @0 refused : present (F.body unsafe) → ⊥
  refused ()

  @0 malformed : CtxEmpty ⊢ TLet "A" TLZero (TVar (⟨ "A" ⟩ inHere)) ∶ bad
  malformed = TyLet {a = bad} {b = weakenType (subBindDrop subRefl) bad} unsafe TyTVar

  @0 no-family : present (F.body malformed) → ⊥
  no-family ()

  @0 no-certificate : ok (runTCM (V.validate 6 malformed) (MkTCEnv (sing sig) (fuel 24))) → ⊥
  no-certificate ()

  @0 bad-context : present (M.entries (CtxEmpty , "A" ∶ bad)) → ⊥
  bad-context ()

  -- No restriction on the syntax of a variable's declared type.
  @0 lookup-family : ∀ {@0 α} (Γ : Context α) (i : NameIn α) →
    A.Family Γ (lookupVar Γ i)
  lookup-family Γ i = F.Evidence.family (require-present
    (F.body {Γ = Γ} (TyTVar {x = i})) tt)

  @0 annotated : CtxEmpty ⊢ TAnn (TLMax TLZero (TLSuc TLZero)) levelType ∶ levelType
  annotated = TyAnn TyLZero TyLevel (TyLMax TyLZero (TyLSuc TyLZero))

  @0 depth-too-small : present (F.support 2 annotated) → ⊥
  depth-too-small ()

  @0 computed-depth : present (F.derive annotated)
  computed-depth = tt

  @0 wrapped : present (F.codomain (TyConv
    (TyLam {Γ = C.Γ} {x = "i"} {a = levelType} {q = QOmega}
      (TyTVar {x = ⟨ "A" ⟩ inThere inHere})) CTypeRefl))
  wrapped = tt
