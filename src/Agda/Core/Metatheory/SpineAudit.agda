{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Checkers.Termination using (checkTermCallsF)
open import Agda.Core.TCM.TCM using (runTCM; MkTCEnv)
open import Agda.Core.Metatheory.AuditSupport using (fuel; extract)
open import Agda.Core.Metatheory.BranchingRankAudit using
  (audit-globals; sig; N; z; s; numeral; depth; fields-depth)
open import Agda.Core.Metatheory.ArgumentAudit using (local; n; y; env; θ)
open import Agda.Core.Metatheory.SizeDomain using (natural)
open import Agda.Core.Metatheory.OptimizePassesCorrectness using (≤ℕ-refl)
open import Agda.Core.Metatheory.ErasureCorrectness using
  (EvalC; EvCDataCon; EvCAnn; EvCAppBeta; EvCLam; EvalC-det)
open import Agda.Core.Metatheory.SpineReplay using (backward)
import Agda.Core.Metatheory.SpineFrames as Frames
import Agda.Core.Metatheory.SpineRoutes as Routes

module Agda.Core.Metatheory.SpineAudit where

private
  instance
    @0 ig : Globals
    ig = audit-globals

  @0 one : Index
  one = Suc Zero

  @0 rank : Term mempty → List (Term mempty) → Nat → Set
  rank t [] b = depth t ≡ b
  rank _ (_ ∷ _) _ = ⊥

module @0 R = Routes natural rank (λ _ → 2) [] 0 one
module @0 F = Frames natural rank (λ _ → 2) [] 0 one

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings sig N z s numeral depth fields-depth
    local n y env θ extendSizeEnvR extScope lookupSizeEnv

  @0 valid : F.O.Env (λ _ → 2) env θ
  valid = F.O.extend
    (F.O.extend (F.O.extend F.O.empty (F.O.input Zero one (λ b p → sym p)))
      (F.O.subterm {a = 2} (unitRow Zero one) (≤ℕ-refl , tt)
        λ where [] _ refl → ≤ℕ-refl))
    (F.O.subterm {a = 1} (descRow (unitRow Zero one)) (≤ℕ-refl , tt)
      λ where [] _ refl → ≤ℕ-refl)

  @0 nat : ∀ {α} → Type α
  nat = El (STyp TLZero) (TData N TSNil TSNil)

  @0 first : ∀ {α} → Term α
  first = TLam "a" (TLam "b" (TVar (⟨ "a" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩))))

  @0 example : Term local → Term local
  example scr = TApp (TApp
    (TCase {x = "m"} N (sing []) scr
      (BsCons (BBranch (sing z) (sing []) first)
        (BsCons (BBranch (sing s) (sing (Erased "f" ∷ [])) first) BsNil))
      (El (STyp TLZero) (TPi QOmega "a" nat (El (STyp TLZero) (TPi QOmega "b" nat nat)))))
    (TVar n)) (TVar y)

  @0 check : (t : Term local) → Either String (TermCallsCovered [] 0 one OLe env [] t)
  check t = runTCM (checkTermCallsF {{fl = fuel 24}} [] 0 one OLe env [] t)
    (MkTCEnv (sing sig) (fuel 24))

  @0 plain : Term local
  plain = example (TVar n)

  @0 replay : F.Exit (substTerm θ plain) OLe
  replay = R.replay (extract (check plain) tt) θ valid
    ((tt , tt , tt) , (R.seen s (TSCons (numeral 1) TSNil) 2 EvCDataCon refl
        ((λ where [] _ refl → ≤ℕ-refl) , tt) , tt))

  @0 result : EvalC (substTerm θ plain) (numeral 2)
  result = backward (F.Exit.equivalent replay) EvCDataCon

  @0 annotated : Term local
  annotated = example (TAnn (TVar n) nat)

  @0 computed : F.Exit (substTerm θ annotated) OLe
  computed = R.replay (extract (check annotated) tt) θ valid
    ((tt , tt , tt) , ((tt , λ where [] _ p → p) ,
        R.seen s (TSCons (numeral 1) TSNil) 2 (EvCAnn EvCDataCon) refl
          ((λ where [] _ refl → ≤ℕ-refl) , tt) , tt))

  @0 computed-result : EvalC (substTerm θ annotated) (numeral 2)
  computed-result = backward (F.Exit.equivalent computed) EvCDataCon

  @0 wrong-order : EvalC (substTerm θ plain) (numeral 1) → ⊥
  wrong-order e with EvalC-det result e
  ... | ()

  @0 identity : ∀ {α} → Term α
  identity = TLam "a" (TVar (⟨ "a" ⟩ inHere))

  -- After the first beta step the head is a variable. The checker
  -- resets the guard, but the second argument still has to be applied.
  @0 indirect : Term local
  indirect = TApp (TApp identity identity) (TVar y)

  @0 dropped : F.Exit (substTerm θ indirect) OLe
  dropped = R.replay (extract (check indirect) tt) θ valid
    ((tt , tt , tt) , tt)

  @0 reset : F.Exit.guard dropped ≡ OUn
  reset = refl

  @0 remaining : F.Exit.args dropped ≡ numeral 1 ∷ []
  remaining = refl

  @0 resumed : EvalC (substTerm θ indirect) (numeral 1)
  resumed = backward (F.Exit.equivalent dropped) (EvCAppBeta EvCLam EvCDataCon)
