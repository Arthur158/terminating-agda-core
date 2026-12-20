{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.TypeCheck
open import Agda.Core.Metatheory.AuditSupport
open import Agda.Core.Metatheory.DependentApplication
open import Agda.Core.Metatheory.TypeSchemes using (pi)
open import Agda.Core.Metatheory.PolyChecking
open import Agda.Core.Metatheory.PolyApply
open import Agda.Core.Metatheory.PolyCompose
open import Agda.Core.Metatheory.PolyHigherRank
open import Agda.Core.Metatheory.PolyFamilies using (Poly; lev; ref; arr; set-at)
open import Agda.Core.Metatheory.LevelFamilies using (var; skip; top; z)
import Agda.Core.Metatheory.SimpleFormation as S
import Agda.Core.Metatheory.CheckerCoverage as C
import Agda.Core.Metatheory.RecursiveValidity as R

module Agda.Core.Metatheory.PolyApplyAudit
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

open import Agda.Core.Metatheory.PolyAuditSupport

opaque
  unfolding ScopeThings RScope extScope subExtScope subToSubst poly-apply apply-type compose-type compose-term rank-type rank-term

  @0 arg : Term mempty
  arg = TLet "x" TLZero (TLSuc (TVar (⟨ "x" ⟩ inHere)))

  @0 ident : Term mempty
  ident = TLam "y" (TVar (⟨ "y" ⟩ inHere))

  @0 closed : Term mempty
  closed = run TLZero TLevel TLevel ident arg

  @0 closed-chain : Chain CtxEmpty closed levelType 0
  closed-chain = call (level-arg S.empty S.base) (type-arg lev) (type-arg lev)
    (intro (lam lev (use lev))) (level-arg S.empty (S.let-in S.base (S.rise S.var)))

  @0 checked : Σ[ d ∈ CtxEmpty ⊢ closed ∶ levelType ] Certified d
  checked = check-run (check closed-chain) tt

  -- B : Set 0, f : Level → B. Returning the input type would fail here.
  @0 Γ : Context ((mempty ▸ "B") ▸ "f")
  Γ = CtxExtend (CtxExtend CtxEmpty "B" (sortType levelSort)) "f"
    (arrow "y" levelType (El levelSort (TVar (⟨ "B" ⟩ inHere))))

  @0 B : Term ((mempty ▸ "B") ▸ "f")
  B = TVar (⟨ "B" ⟩ inThere inHere)

  @0 open-call : Term ((mempty ▸ "B") ▸ "f")
  open-call = run TLZero TLevel B (TVar (⟨ "f" ⟩ inHere)) TLZero

  @0 open-chain : Chain Γ open-call (El levelSort B) 0
  open-chain = call zero-arg
    (type-arg lev) (type-arg (ref z refl)) (intro (use (arr lev (ref z refl))))
    zero-arg

  @0 inferred : Σ[ d ∈ Γ ⊢ open-call ∶ El levelSort B ]
    (runTCM (inferType Γ open-call) ρ ≡ Right (El levelSort B , d) × R.Every R.Local d)
  inferred = accepted (exact open-chain) tt

  @0 bad-function : ok (runTCM (inferType CtxEmpty (run TLZero TLevel TLevel TLZero arg)) ρ) → ⊥
  bad-function ()

  @0 bad-value : ok (runTCM (inferType CtxEmpty (run TLZero TLevel TLevel ident TLevel)) ρ) → ⊥
  bad-value ()

  @0 composed : Term mempty
  composed = TApp (TApp (TApp
    (TApp (TApp (TApp (TApp compose-term TLZero) TLevel) TLevel) TLevel)
    (TLam "z" (TVar (⟨ "z" ⟩ inHere)))) ident) arg

  @0 compose-chain : Chain CtxEmpty composed levelType 0
  compose-chain = next (pass-function (pass-function
    (next (next (next (next composition (level-arg S.empty S.base))
      (type-arg lev)) (type-arg lev)) (type-arg lev))
    (intro (lam lev (use lev)))) (intro (lam lev (use lev))))
    (level-arg S.empty (S.let-in S.base (S.rise S.var)))

  @0 composed-result : Σ[ d ∈ CtxEmpty ⊢ composed ∶ levelType ]
    (runTCM (inferType CtxEmpty composed) ρ ≡ Right (levelType , d) × R.Every R.Local d)
  composed-result = accepted (exact compose-chain) tt

  @0 polymorphic : Term mempty
  polymorphic = TLam "A" (TLam "x" (TVar (⟨ "x" ⟩ inHere)))

  @0 higher : Term mempty
  higher = TApp (TApp (TApp (TApp rank-term TLZero) TLevel) polymorphic) arg

  @0 higher-chain : Chain CtxEmpty higher levelType 0
  higher-chain = next (pass-function (next (next rank-chain zero-arg) (type-arg lev))
    (intro (lam (set-at z) (lam (ref z refl) (use (ref z refl))))))
    (level-arg S.empty (S.let-in S.base (S.rise S.var)))

  @0 higher-result : Σ[ d ∈ CtxEmpty ⊢ higher ∶ levelType ]
    (runTCM (inferType CtxEmpty higher) ρ ≡ Right (levelType , d) × R.Every R.Local d)
  higher-result = accepted (exact higher-chain) tt

  @0 monomorphic : ok (runTCM (inferType CtxEmpty
    (TApp (TApp (TApp (TApp rank-term TLZero) TLevel) ident) arg)) ρ) → ⊥
  monomorphic ()
