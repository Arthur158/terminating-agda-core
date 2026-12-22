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
import Agda.Core.Metatheory.PolyRecognition as P
open import Agda.Core.Metatheory.TypeSchemes using (pi)

import Agda.Core.Metatheory.OpenFormation
module Agda.Core.Metatheory.OpenFormationAudit where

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
  unfolding ScopeThings RScope extScope subExtScope subToSubst R.premise

  -- The type of the domain and the outer product sort both use i.
  @0 prop-domain : Type (mempty ▸ "i")
  prop-domain = pi {x = "p"} QOmega
    (sortType (SProp (TVar (⟨ "i" ⟩ inHere)))) levelType

  @0 outside : present (P.family (CtxEmpty , "i" ∶ levelType) prop-domain) → ⊥
  outside ()

  @0 any-level : (l : Term mempty) → R.Result CtxEmpty levelType l prop-domain
  any-level l = require-present (R.recognize {Γ = CtxEmpty} {x = "i"}
    {a = levelType} {v = l} A.argument prop-domain) tt

  @0 any-let : (l : Term mempty) → R.Result CtxEmpty levelType l prop-domain
  any-let l = require-present (R.recognize {Γ = CtxEmpty} {x = "i"}
    {a = levelType} {v = l} A.binding prop-domain) tt

  @0 strict : ∀ {@0 α} → Type α
  strict = pi {x = "j"} QOmega levelType
    (sortType (SSSet (TLSuc (TVar (⟨ "j" ⟩ inHere)))))

  @0 example : CtxEmpty ⊢ TLet "A" (TPrimTy PTChar)
    (TLam "j" (TSort (SSSet (TVar (⟨ "j" ⟩ inHere))))) ∶ strict
  example = TyLet {a = sortType levelSort} {b = strict} (TyPrimTy PTChar)
    (TyLam {a = levelType} {b = sortType (SSSet (TLSuc (TVar (⟨ "j" ⟩ inHere))))}
      (TySSet TyTVar))

  @0 strict-outside : present (P.family CtxEmpty strict) → ⊥
  strict-outside ()

  @0 checked : Certified example
  checked = extract (runTCM (F.validate 0 example) ρ) tt

  @0 direct-fails : ok (runTCM (I.formed 0 CtxEmpty strict) ρ) → ⊥
  direct-fails ()

  @0 wrong : Type (mempty ▸ "i")
  wrong = El (SInf 0) (unType prop-domain)

  @0 bad-sort : present (R.recognize {Γ = CtxEmpty} {x = "i"}
    {a = levelType} {v = TLZero} A.binding wrong) → ⊥
  bad-sort ()

  @0 bad-domain : present (R.recognize {Γ = CtxEmpty} {x = "i"}
    {a = sortType levelSort} {v = TLevel} A.binding prop-domain) → ⊥
  bad-domain ()

  -- No leaf provider is needed for a fresh variable at a known universe.
  module Empty = Agda.Core.Metatheory.OpenFormation.Build (λ _ _ _ → Nothing)

  @0 binder : Sort mempty → Type mempty
  binder s = pi {x = "X"} QOmega (sortType s)
    (El (weakenSort (subBindDrop subRefl) s) (TVar (⟨ "X" ⟩ inHere)))

  @0 alone : (s : Sort mempty) → Set
  alone s = present (Empty.derive {H = ⊤} (idSubst (singScope CtxEmpty))
    CtxEmpty (λ _ _ → Nothing) (binder s))

  @0 all-six : alone (STyp TLZero) × (alone (SProp TLZero) × (alone (SSSet TLZero) ×
    (alone (SInf 0) × (alone (SPropInf 0) × alone (SSSetInf 0)))))
  all-six = tt , tt , tt , tt , tt , tt

  -- The sort of X refers to i, which crosses the second binder.
  @0 tower : Type mempty
  tower = pi {x = "i"} QOmega levelType
    (pi {x = "X"} QOmega (sortType (SProp (TVar (⟨ "i" ⟩ inHere))))
      (El (SProp (TVar (⟨ "i" ⟩ inThere inHere))) (TVar (⟨ "X" ⟩ inHere))))

  @0 no-provider : S.Formed CtxEmpty (substType (idSubst (singScope CtxEmpty)) tower)
  no-provider = require-present (Empty.derive {H = ⊤} (idSubst (singScope CtxEmpty))
    CtxEmpty (λ _ _ → Nothing) tower) tt tt

  @0 mismatch : Type mempty
  mismatch = pi {x = "X"} QOmega (sortType (SProp TLZero))
    (El levelSort (TVar (⟨ "X" ⟩ inHere)))

  @0 wrong-lookup : present (Empty.derive {H = ⊤} (idSubst (singScope CtxEmpty))
    CtxEmpty (λ _ _ → Nothing) mismatch) → ⊥
  wrong-lookup ()
