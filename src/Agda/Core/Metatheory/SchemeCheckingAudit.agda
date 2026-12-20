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
open import Agda.Core.Metatheory.TypeSchemes
open import Agda.Core.Metatheory.SchemeChecking
import Agda.Core.Metatheory.SimpleFormation as S
import Agda.Core.Metatheory.CheckerCoverage as C
import Agda.Core.Metatheory.RecursiveValidity as R

module Agda.Core.Metatheory.SchemeCheckingAudit
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private
  @0 ρ : TCEnv
  ρ = MkTCEnv (sing sig) (fuel 48)

  @0 witness : ∀ {A B : Set} (e : Either A B) → ok e → Σ[ b ∈ B ] e ≡ Right b
  witness (Right b) _ = b , refl

  @0 accepted : ∀ {@0 α} {Γ : Context α} {u a} → Exact Γ u a →
    ok (runTCM (inferType Γ u) ρ) →
    Σ[ d ∈ Γ ⊢ u ∶ a ] (runTCM (inferType Γ u) ρ ≡ Right (a , d) × R.Every R.Local d)
  accepted {Γ = Γ} {u} h pass with witness (runTCM (inferType Γ u) ρ) pass
  ... | (b , d) , eq with public-result h ρ eq
  ...   | refl , c = d , eq , R.necessary d c

opaque
  unfolding ScopeThings RScope extScope subExtScope subToSubst

  @0 id-type : ∀ {@0 α} → Type α
  id-type = pi {x = "A"} QOmega set₀ (pi {x = "x"} QOmega
    (El levelSort (TVar (⟨ "A" ⟩ inHere)))
    (El levelSort (TVar (⟨ "A" ⟩ inThere inHere))))

  @0 poly-id : ∀ {@0 α} → Term α
  poly-id = TAnn (TLam "A" (TLam "x" (TVar (⟨ "x" ⟩ inHere)))) id-type

  @0 identity : ∀ {@0 α} {Γ : Context α} → Ready Γ poly-id id-type
  identity = start (lam (atom (S.sort S.z)) (lam (ref refl) (use (ref refl))))

  @0 endo : Type mempty
  endo = pi {x = "x"} QOmega levelType levelType

  @0 level-id : Ready CtxEmpty (TApp poly-id TLevel) endo
  level-id = at-type identity (atom S.lev)

  @0 input : Term mempty
  input = TLet "x" TLZero (TLSuc (TVar (⟨ "x" ⟩ inHere)))

  @0 program : Term mempty
  program = TApp (TApp poly-id TLevel) input

  @0 result-proof : Ready CtxEmpty program levelType
  result-proof = level-arg level-id S.empty (S.let-in S.base (S.rise S.var))

  @0 inferred : Σ[ d ∈ CtxEmpty ⊢ program ∶ levelType ]
    (runTCM (inferType CtxEmpty program) ρ ≡ Right (levelType , d) × R.Every R.Local d)
  inferred = accepted (snd result-proof) tt

  @0 checked : Σ[ d ∈ CtxEmpty ⊢ program ∶ levelType ] Certified d
  checked with witness (runTCM (checkType CtxEmpty program levelType) ρ) tt
  ... | d , e = d , C.public-check (check-exact (snd result-proof)) ρ e

  -- A : Set 0, x : A. Both binders are shadowed in poly-id.
  @0 Γ : Context ((mempty ▸ "A") ▸ "x")
  Γ = CtxExtend (CtxExtend CtxEmpty "A" set₀) "x" (El levelSort (TVar (⟨ "A" ⟩ inHere)))

  @0 A : Term ((mempty ▸ "A") ▸ "x")
  A = TVar (⟨ "A" ⟩ inThere inHere)

  @0 x : Term ((mempty ▸ "A") ▸ "x")
  x = TVar (⟨ "x" ⟩ inHere)

  @0 open-call : Ready Γ (TApp (TApp poly-id A) x) (El levelSort A)
  open-call = variable-arg (at-type identity (ref refl)) (ref refl)

  @0 open-result : Σ[ d ∈ Γ ⊢ TApp (TApp poly-id A) x ∶ El levelSort A ]
    (runTCM (inferType Γ (TApp (TApp poly-id A) x)) ρ ≡ Right (El levelSort A , d) × R.Every R.Local d)
  open-result = accepted (snd open-call) tt

  @0 bad-type : ok (runTCM (inferType CtxEmpty (TApp poly-id TLZero)) ρ) → ⊥
  bad-type ()

  @0 bad-value : ok (runTCM (inferType CtxEmpty (TApp (TApp poly-id TLevel) TLevel)) ρ) → ⊥
  bad-value ()

  -- The first type passes under a second type binder and two value
  -- binders. The result selects the earlier of two distinct types.
  @0 const-type : Type mempty
  const-type = pi {x = "A"} QOmega set₀ (pi {x = "B"} QOmega set₀
    (pi {x = "x"} QOmega (El levelSort (TVar (⟨ "A" ⟩ inThere inHere)))
      (pi {x = "y"} QOmega (El levelSort (TVar (⟨ "B" ⟩ inThere inHere)))
        (El levelSort (TVar (⟨ "A" ⟩ inThere (inThere (inThere inHere))))))))

  @0 const-term : Term mempty
  const-term = TAnn (TLam "A" (TLam "B" (TLam "x" (TLam "y"
    (TVar (⟨ "x" ⟩ inThere inHere)))))) const-type

  @0 const-ready : Ready CtxEmpty const-term const-type
  const-ready = start (lam (atom (S.sort S.z)) (lam (atom (S.sort S.z))
    (lam (ref refl) (lam (ref refl) (use (ref refl))))))

  @0 specialized : Term mempty
  specialized = TApp (TApp const-term TLevel) (TPrimTy PTString)

  @0 specialized-type : Type mempty
  specialized-type = pi {x = "x"} QOmega levelType
    (pi {x = "y"} QOmega (El levelSort (TPrimTy PTString)) levelType)

  @0 specialized-ready : Ready CtxEmpty specialized specialized-type
  specialized-ready = at-type (at-type const-ready (atom S.lev)) (atom S.prim)

  @0 specialized-result : Σ[ d ∈ CtxEmpty ⊢ specialized ∶ specialized-type ]
    (runTCM (inferType CtxEmpty specialized) ρ ≡ Right (specialized-type , d) × R.Every R.Local d)
  specialized-result = accepted (snd specialized-ready) tt

  @0 full : Term mempty
  full = TApp (TApp specialized input) (TLit (LString []))

  @0 full-proof : Ready CtxEmpty full levelType
  full-proof = apply (level-arg specialized-ready S.empty (S.let-in S.base (S.rise S.var)))
    (C.check-at (C.literal (LString [])) (C.primitive-type PTString)) (λ ())

  @0 full-result : Σ[ d ∈ CtxEmpty ⊢ full ∶ levelType ]
    (runTCM (inferType CtxEmpty full) ρ ≡ Right (levelType , d) × R.Every R.Local d)
  full-result = accepted (snd full-proof) tt
