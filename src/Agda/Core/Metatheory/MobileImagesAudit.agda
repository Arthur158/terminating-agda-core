{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.TCM.Instances
open import Agda.Core.Metatheory.AuditSupport
open import Agda.Core.Metatheory.BranchAudit using (branch-globals; sig)
import Agda.Core.Metatheory.FormationObligations as F
import Agda.Core.Metatheory.IntrinsicChecker as I

import Agda.Core.Metatheory.IntrinsicApplication as A
import Agda.Core.Metatheory.ResultFormation as R

import Agda.Core.Metatheory.IntrinsicSubstitution as S
open import Agda.Core.Metatheory.TypeSchemes using (pi)

import Agda.Core.Metatheory.MobileImages as B
import Agda.Core.Metatheory.LevelFamilies as L
open import Agda.Core.Metatheory.SimpleWeakening using (Mobile)
module Agda.Core.Metatheory.MobileImagesAudit where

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
  unfolding ScopeThings RScope extScope subExtScope subToSubst R.premise B.lift B.single L.lower

  -- Reuse the name i at the inner binder. The oldest and newest
  -- occurrences have different de Bruijn indices.
  @0 l : Term (mempty ▸ "i" ▸ "j" ▸ "i")
  l = TLMax (TVar (⟨ "i" ⟩ inThere (inThere inHere)))
    (TLMax (TVar (⟨ "j" ⟩ inThere inHere)) (TVar (⟨ "i" ⟩ inHere)))

  @0 end-ty : Type (mempty ▸ "i" ▸ "j" ▸ "i")
  end-ty = sortType (SSSet (TLSuc l))

  @0 inner : Type (mempty ▸ "i" ▸ "j")
  inner = pi {x = "i"} QOmega levelType end-ty

  @0 family : Type (mempty ▸ "i")
  family = pi {x = "j"} QOmega levelType inner

  @0 arbitrary : (v : Term mempty) → Mobile CtxEmpty v levelType →
    R.Result CtxEmpty levelType v family
  arbitrary v m = require-present (R.carried {Γ = CtxEmpty} {x = "i"}
    {a = levelType} {v = v} A.argument m family) tt

  @0 v : Term mempty
  v = TAnn (TLSuc TLZero) levelType

  @0 arg : CtxEmpty ⊢ v ∶ levelType
  arg = TyAnn TyLZero TyLevel (TyLSuc TyLZero)

  @0 old-search : present (R.recognize {Γ = CtxEmpty} {x = "i"}
    {a = levelType} {v = v} A.binding family) → ⊥
  old-search ()

  @0 body : Term (mempty ▸ "i")
  body = TLam "j" (TLam "i" (TSort (SSSet l)))

  @0 typed : ∀ {Γ} → A.Site CtxEmpty "i" levelType v Γ → Γ ⊢ body ∶ family
  typed A.argument = TyLam {a = levelType} {b = inner}
    (TyLam {a = levelType} {b = end-ty}
      (TySSet (TyLMax TyTVar (TyLMax TyTVar TyTVar))))
  typed A.binding = TyLam {a = levelType} {b = inner}
    (TyLam {a = levelType} {b = end-ty}
      (TySSet (TyLMax TyTVar (TyLMax TyTVar TyTVar))))

  @0 out : Type mempty
  out = substTop (singScope CtxEmpty) v family

  @0 binding : CtxEmpty ⊢ TLet "i" v body ∶ out
  binding = TyLet {a = levelType} {b = family} arg (typed A.binding)

  @0 application : CtxEmpty ⊢ TApp (TLam "i" body) v ∶ out
  application = TyApp {x = "i"} {c = family} {q = QOmega} {b = levelType}
    (TyLam {a = levelType} {b = family} (typed A.argument)) arg

  @0 let-ok : Certified binding
  let-ok = extract (runTCM (F.validate 0 binding) ρ) tt

  @0 app-ok : Certified application
  app-ok = extract (runTCM (F.validate 0 application) ρ) tt

  @0 direct-fails : ok (runTCM (I.formed 0 CtxEmpty out) ρ) → ⊥
  direct-fails ()

  -- A beta redex is a separate source of mobile evidence.
  @0 redex : Term mempty
  redex = TApp (TLam "n" (TLSuc (TVar (⟨ "n" ⟩ inHere)))) TLZero

  @0 beta-proof : CtxEmpty ⊢ redex ∶ levelType
  beta-proof = TyApp {x = "n"} {c = levelType} {q = QOmega} {b = levelType}
    (TyLam {a = levelType} {b = levelType} (TyLSuc TyTVar)) TyLZero

  @0 beta-result : R.Result CtxEmpty levelType redex family
  beta-result = require-present (R.from-typing {x = "i"} A.argument beta-proof family) tt

  -- A type image must pass readback as well as the assigned-type test.
  @0 ty : Term mempty
  ty = TPrimTy PTChar

  @0 code : CtxEmpty ⊢ ty ∶ sortType levelSort
  code = TyPrimTy PTChar

  @0 as-type : Type (mempty ▸ "i")
  as-type = pi {x = "j"} QOmega levelType
    (El levelSort (TVar (⟨ "i" ⟩ inThere inHere)))

  @0 type-result : R.Result CtxEmpty (sortType levelSort) ty as-type
  type-result = require-present (R.from-typing {x = "i"} A.binding code as-type) tt

  @0 type-as-level : present (R.from-typing {x = "i"} A.binding code family) → ⊥
  type-as-level ()

  @0 level-as-type : present (R.from-typing {x = "i"} A.argument arg as-type) → ⊥
  level-as-type ()
