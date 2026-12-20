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
open import Agda.Core.Metatheory.PolyIdentity
open import Agda.Core.Metatheory.PolyFamilies using (Poly; lev; ref; arr; set-at)
open import Agda.Core.Metatheory.LevelFamilies using (var; skip; top; z)
import Agda.Core.Metatheory.SimpleFormation as S
import Agda.Core.Metatheory.CheckerCoverage as C
import Agda.Core.Metatheory.RecursiveValidity as R

module Agda.Core.Metatheory.PolyCheckingAudit
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private
  @0 ρ : TCEnv
  ρ = MkTCEnv (sing sig) (fuel 20)

  @0 witness : ∀ {A B : Set} (e : Either A B) → ok e → Σ[ b ∈ B ] e ≡ Right b
  witness (Right b) _ = b , refl

  @0 accepted : ∀ {@0 α} {Γ : Context α} {u a} → Exact Γ u a →
    ok (runTCM (inferType Γ u) ρ) →
    Σ[ d ∈ Γ ⊢ u ∶ a ] (runTCM (inferType Γ u) ρ ≡ Right (a , d) × R.Every R.Local d)
  accepted {Γ = Γ} {u} h pass with witness (runTCM (inferType Γ u) ρ) pass
  ... | (b , d) , eq with public-result h ρ eq
  ...   | refl , c = d , eq , R.necessary d c

  @0 check-run : ∀ {@0 α} {Γ : Context α} {u a} → C.Checks Γ u a →
    ok (runTCM (checkType Γ u a) ρ) → Σ[ d ∈ Γ ⊢ u ∶ a ] Certified d
  check-run {Γ = Γ} {u} {a} h pass with witness (runTCM (checkType Γ u a) ρ) pass
  ... | d , e = d , C.public-check h ρ e

opaque
  unfolding ScopeThings RScope extScope subExtScope subToSubst poly-id id-type

  @0 closed : Chain CtxEmpty (run TLZero TLevel TLZero) levelType 0
  closed = next (next (next identity (level-arg S.empty S.base)) (type-arg lev))
    (level-arg S.empty S.base)

  @0 closed-ok : ok (runTCM (inferType CtxEmpty (run TLZero TLevel TLZero)) ρ)
  closed-ok = tt

  -- Reuse the same names at the call site and in the lambda.
  @0 Γ : Context (((mempty ▸ "l") ▸ "A") ▸ "x")
  Γ = CtxExtend (CtxExtend (CtxExtend CtxEmpty "l" levelType) "A"
    (sortType (STyp (TVar (⟨ "l" ⟩ inHere))))) "x"
    (El (STyp (TVar (⟨ "l" ⟩ inThere inHere))) (TVar (⟨ "A" ⟩ inHere)))

  @0 l A x : Term (((mempty ▸ "l") ▸ "A") ▸ "x")
  l = TVar (⟨ "l" ⟩ inThere (inThere inHere))
  A = TVar (⟨ "A" ⟩ inThere inHere)
  x = TVar (⟨ "x" ⟩ inHere)

  @0 ambient : Chain Γ (run l A x) (El (STyp l) A) 0
  ambient = next (next (next identity (variable-arg lev))
    (type-arg (ref (var (skip (skip top))) refl)))
    (variable-arg (ref (var (skip (skip top))) refl))

  @0 open-result : Σ[ d ∈ Γ ⊢ run l A x ∶ El (STyp l) A ]
    (runTCM (inferType Γ (run l A x)) ρ ≡ Right (El (STyp l) A , d) × R.Every R.Local d)
  open-result = accepted (exact ambient) tt

  @0 checked : Σ[ d ∈ Γ ⊢ run l A x ∶ El (STyp l) A ] Certified d
  checked = check-run (check ambient) tt

  @0 wrong-level : ok (runTCM (inferType CtxEmpty (TApp (TApp poly-id TLZero) (TSort levelSort))) ρ) → ⊥
  wrong-level ()

  -- The level calculation remains inside the inferred type. Conversion
  -- is required to accept Level as a value of Set (let k = 0 in k).
  @0 calc : Term mempty
  calc = TLet "k" TLZero (TVar (⟨ "k" ⟩ inHere))

  @0 fragment : S.Fragment calc
  fragment = S.let-in S.base S.var

  @0 computed : Term mempty
  computed = TApp (TApp poly-id (TLSuc calc)) (TSort (STyp calc))

  @0 target : Type mempty
  target = sortType (STyp calc)

  @0 residual : Type mempty
  residual = pi {x = "x"} QOmega target (weakenType (subBindDrop subRefl) target)

  @0 computed-chain : Chain CtxEmpty computed residual 1
  computed-chain = specialize-type (level-arg S.empty (S.rise fragment))
    (universe-arg S.empty fragment)

  @0 computed-ok : ok (runTCM (inferType CtxEmpty computed) ρ)
  computed-ok = tt

  @0 computed-full : Chain CtxEmpty (TApp computed TLevel) target 0
  computed-full = finish-id computed-chain (C.check-at C.level)

  @0 computed-result : Σ[ d ∈ CtxEmpty ⊢ TApp computed TLevel ∶ target ]
    (runTCM (inferType CtxEmpty (TApp computed TLevel)) ρ ≡ Right (target , d) × R.Every R.Local d)
  computed-result = accepted (exact computed-full) tt

  -- Substitution adds a function arrow inside A. It must not be
  -- counted as a fourth binder of the original declaration.
  @0 higher : Term mempty
  higher = run (TLMax TLZero TLZero) (unType (endo levelType)) (TLam "x" (TVar (⟨ "x" ⟩ inHere)))

  @0 higher-chain : Chain CtxEmpty higher (endo levelType) 0
  higher-chain = call (level-arg S.empty (S.join S.base S.base))
    (type-arg (arr lev lev)) (intro (lam lev (use lev)))

  @0 higher-result : Σ[ d ∈ CtxEmpty ⊢ higher ∶ endo levelType ]
    (runTCM (inferType CtxEmpty higher) ρ ≡ Right (endo levelType , d) × R.Every R.Local d)
  higher-result = accepted (exact higher-chain) tt
