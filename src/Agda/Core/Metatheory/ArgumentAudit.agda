{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.BranchingRankAudit using
  (audit-globals; sig; N; z; s; numeral; depth; fields-depth)
open import Agda.Core.Metatheory.CoreMetatheory using (SatMat; VecVal)
open import Agda.Core.Metatheory.SizeDomain using (natural)
open import Agda.Core.Metatheory.OptimizePassesCorrectness using (z≤n; s≤s; ≤ℕ-refl)
import Agda.Core.Metatheory.MeasuredArguments as MA

module Agda.Core.Metatheory.ArgumentAudit where

private
  instance
    @0 ig : Globals
    ig = audit-globals

  @0 ε : Scope Name
  ε = mempty

  @0 εr : RScope Name
  εr = mempty

  @0 one : Index
  one = Suc Zero

  @0 caller : VecVal
  caller _ = 2

  @0 callee : VecVal
  callee Zero = 2
  callee (Suc Zero) = 0
  callee (Suc (Suc Zero)) = 1
  callee (Suc (Suc (Suc Zero))) = 2
  callee (Suc (Suc (Suc (Suc Zero)))) = 3
  callee _ = 42

  @0 Rank : Term mempty → List (Term mempty) → Nat → Set
  Rank t [] b = depth t ≡ b
  Rank _ (_ ∷ _) _ = ⊥

module A = MA natural
module @0 O = A.Observe Rank

-- Split 2 as s y, y as s x, then x as z. Check reconstruction all
-- the way back to 2, and ensure s 2 gets no comparison at all.
opaque
  unfolding ScopeThings RScope extendSizeEnvR extScope SC.Scoped.ScopeCheckThings sig N z s numeral depth fields-depth lookupSizeEnv
  @0 local : Scope Name
  local = ε ▸ "n" ▸ "y" ▸ "x"

  @0 n y x : NameIn local
  n = ⟨ "n" ⟩ (Suc (Suc Zero) ⟨ IsSuc (IsSuc (IsZero refl)) ⟩)
  y = ⟨ "y" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)
  x = ⟨ "x" ⟩ (Zero ⟨ IsZero refl ⟩)

  @0 env : SizeEnv local
  env = SEExtend {x = "x"} (descRow (descRow (unitRow Zero one)))
    (SEExtend {x = "y"} (descRow (unitRow Zero one))
      (SEExtend {x = "n"} (unitRow Zero one) SEEmpty))

  @0 θ : Subst local mempty
  θ = ((SNil ▹ "n" ↦ numeral 2) ▹ "y" ↦ numeral 1) ▹ "x" ↦ numeral 0

  @0 eqs : List (PatEq local)
  eqs = MkPatEq N z [] x ∷ MkPatEq N s (x ∷ []) y ∷ MkPatEq N s (y ∷ []) n ∷ []

  @0 valid : O.Env caller env θ
  valid = O.extend
    (O.extend (O.extend O.empty (O.input Zero one (λ b p → sym p)))
      (O.subterm {a = 2} (unitRow Zero one) (A.parameter-row one Zero one caller)
        λ where [] _ refl → ≤ℕ-refl))
    (O.subterm {a = 1} (descRow (unitRow Zero one)) (≤ℕ-refl , tt)
      λ where [] _ refl → ≤ℕ-refl)

  @0 z′ : Term local
  z′ = TDataCon {d = N} z TSNil

  @0 s′ : Term local → Term local
  s′ t = TDataCon {d = N} s (TSCons t TSNil)

  module @0 S = O.InScope one env eqs θ caller
  module @0 Plain = O.InScope one env [] θ caller

  @0 least : S.Least z′
  least [] _ refl = O.add {a = 0} z≤n (s≤s z≤n , tt)
    (O.add {a = 1} z≤n (≤ℕ-refl , tt) (O.add {a = 2} z≤n (≤ℕ-refl , tt) O.nil))

  @0 plain-zero : Plain.Supported z′
  plain-zero = Plain.base least

  @0 args : List (Term local)
  args = z′ ∷ s′ z′ ∷ s′ (s′ z′) ∷ s′ (TVar n) ∷ []

  @0 five : Index
  five = Suc (Suc (Suc (Suc one)))

  @0 evidence : S.Arguments callee one five args
  evidence = S.arg (S.base-match x least (λ _ _ p → p)) refl
    (S.arg (S.matched y (λ _ _ p → p)) refl
      (S.arg (S.matched n (λ _ _ p → p)) refl
        (S.arg S.unmatched refl S.missing)))

  @0 row : Order → SizeRow
  row o = OUn ∷ o ∷ []

  @0 expected : CallMat
  expected = (OLe ∷ OUn ∷ []) ∷ row OLt ∷ row OLt ∷ row OLe ∷ row OUn ∷ row OUn ∷ []

  @0 extracted : buildCallMat OLe one five env eqs args ≡ expected
  extracted = refl

  -- An annotated reconstruction keeps its strict comparison when let-bound.
  @0 alias : Term local
  alias = TAnn (s′ z′) (El (STyp TLZero) (TData N TSNil TSNil))

  @0 alias-env : O.Env caller (SEExtend (OLt ∷ []) env)
    (θ ▹ "alias" ↦ substTerm θ alias)
  alias-env = S.let-body alias valid
    (S.matched y (λ _ _ p → p) , λ where [] _ p → p)

  -- Exercise the simultaneous branch extension with two distinct fields.
  -- Both compare to 2, even though 1 is larger than the preceding field 0.
  @0 pair : TermS mempty ("left" ◂ "right" ◂ εr)
  pair = TSCons (numeral 0) (TSCons (numeral 1) TSNil)

  @0 pair-env : O.Env caller
    (SEExtend {x = "right"} (OLt ∷ []) (SEExtend {x = "left"} (OLt ∷ []) env))
    ((θ ▹ "left" ↦ numeral 0) ▹ "right" ↦ numeral 1)
  pair-env = S.branch {a = 2} {β = "left" ◂ "right" ◂ εr} (TVar n) (sing (Erased "left" ∷ Erased "right" ∷ [])) pair
    valid tt refl ((λ where [] _ refl → s≤s z≤n) , (λ where [] _ refl → ≤ℕ-refl) , tt)

  @0 satisfied : SatMat expected callee caller
  satisfied = S.matrix-sound {w = callee} OLe valid ≤ℕ-refl evidence
