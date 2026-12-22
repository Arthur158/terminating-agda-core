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

open import Agda.Core.Metatheory.TypeSchemes using (pi)
import Agda.Core.Metatheory.MobileContext as E
import Agda.Core.Metatheory.SimpleWeakening as W
import Agda.Core.Metatheory.MobileContextAudit as C
import Agda.Core.Metatheory.MobileInstantiation as R
import Agda.Core.Metatheory.MobileImages as B
import Agda.Core.Metatheory.IntrinsicSubstitution as I
import Agda.Core.Metatheory.MobileFamilies as F
open import Agda.Core.Metatheory.IntrinsicUniverses using (sort-formed)
import Agda.Core.Metatheory.IntrinsicApplication as A
module Agda.Core.Metatheory.ContextInstantiationAudit where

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
    C.levels C.level-code C.Γ C.domain C.code

  -- i will be substituted. l remains in the context, where its declared
  -- type computes to Level. A nested binder shadows the name l.
  @0 mix : Term (mempty ▸ "l" ▸ "i" ▸ "l")
  mix = TLMax (TVar (⟨ "i" ⟩ inThere inHere))
    (TVar (⟨ "l" ⟩ inThere (inThere inHere)))

  @0 end-type : Type (mempty ▸ "l" ▸ "i" ▸ "l")
  end-type = sortType (STyp (TLSuc mix))

  @0 family : Type (mempty ▸ "l" ▸ "i")
  family = pi {x = "l"} QOmega levelType end-type

  @0 arbitrary : (v : Term (mempty ▸ "l")) → W.Mobile C.levels v levelType →
    W.StableType C.levels (substTop (singScope C.levels) v family)
  arbitrary v m = require-present (R.instantiate-in
    (idSubst (singScope C.levels) ▹ "i" ↦ v) C.levels (E.supplied C.level-table)
    (B.single {x = "i"} {a = levelType} m) family) tt

  @0 arg : Term (mempty ▸ "l")
  arg = TAnn TLZero levelType

  @0 typed : C.levels ⊢ arg ∶ levelType
  typed = TyAnn TyLZero TyLevel TyLZero

  @0 body : Term (mempty ▸ "l" ▸ "i")
  body = TLam "l" (TSort (STyp mix))

  @0 out : Type (mempty ▸ "l")
  out = substTop (singScope C.levels) arg family

  @0 app : C.levels ⊢ TApp (TLam "i" body) arg ∶ out
  app = TyApp {x = "i"} {c = family} {q = QOmega} {b = levelType}
    (TyLam {a = levelType} {b = family}
      (TyLam {a = levelType} {b = end-type} (TyType (TyLMax TyTVar
        (TyConv TyTVar (CType CSortRefl
          (CTRedL (⟨ sing sig ⟩ (fuel 8 ⟨ refl ⟩)) CTRefl))))))) typed

  @0 binding : C.levels ⊢ TLet "i" arg body ∶ out
  binding = TyLet {a = levelType} {b = family} typed
    (TyLam {a = levelType} {b = end-type} (TyType (TyLMax TyTVar
      (TyConv TyTVar (CType CSortRefl
        (CTRedL (⟨ sing sig ⟩ (fuel 8 ⟨ refl ⟩)) CTRefl))))))

  @0 mobile : W.Mobile C.levels arg levelType
  mobile = D.Witness.later (require-present (D.infer-in C.level-table typed) tt)

  @0 missing : present (R.result {x = "i"} {Γ = C.levels} {v = arg} {a = levelType}
    mobile family) → ⊥
  missing ()

  @0 app-ok : present (D.infer-in C.level-table app)
  app-ok = tt

  @0 binding-ok : present (D.infer-in C.level-table binding)
  binding-ok = tt

  -- The outer A survives substitution under another binder named A.
  @0 arrow : Type (mempty ▸ "A" ▸ "i")
  arrow = pi {x = "A"} QOmega (El levelSort (TVar (⟨ "A" ⟩ inThere inHere)))
    (El levelSort (TVar (⟨ "A" ⟩ inThere (inThere inHere))))

  @0 wrong-slot : Type (mempty ▸ "A" ▸ "i")
  wrong-slot = pi {x = "A"} QOmega (El levelSort (TVar (⟨ "A" ⟩ inThere inHere)))
    (El levelSort (TVar (⟨ "A" ⟩ inHere)))

  @0 check : (c : Type (mempty ▸ "A" ▸ "i")) →
    Maybe (W.StableType C.Γ (substTop (singScope C.Γ) TLZero c))
  check = R.result-in {x = "i"} {Γ = C.Γ} {v = TLZero} {a = levelType}
    (E.supplied C.table) (λ _ → I.zero-level)

  @0 retained : present (check arrow)
  retained = tt

  @0 rejected : present (check wrong-slot) → ⊥
  rejected ()

  -- No analysis of the substituted argument is needed on the family route.
  @0 any-site : ∀ {@0 α} {Γ : Context α} {Ξ : Context (α ▸ "i")} (v : Term α) → E.Entries Γ →
    A.Site Γ "i" levelType v Ξ → W.Mobile Γ v levelType →
    W.StableType Γ (substTop {t = Type} {x = "i"} (singScope Γ) v
      (sortType (STyp (TVar (⟨ "i" ⟩ inHere)))))
  any-site v e A.argument m = F.result {x = "i"} {a = levelType} {v = v}
    {c = sortType (STyp (TVar (⟨ "i" ⟩ inHere)))} e A.argument
    (λ env → let d , n , p = fst env {w = "i"} inHere in sort-formed {s = STyp _} (n , d , p)) m
  any-site v e A.binding m = F.result {x = "i"} {a = levelType} {v = v}
    {c = sortType (STyp (TVar (⟨ "i" ⟩ inHere)))} e A.binding
    (λ env → let d , n , p = fst env {w = "i"} inHere in sort-formed {s = STyp _} (n , d , p)) m
