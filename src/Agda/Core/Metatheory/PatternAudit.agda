{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
open import Agda.Core.Rules.DeclarativeConversion
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.BranchingRankAudit using
  (audit-globals; sig; N; z; s; numeral; depth; count)
open import Agda.Core.Metatheory.CoreMetatheory using (SatMat; VecVal)
open import Agda.Core.Metatheory.SizeDomain using (natural)
open import Agda.Core.Metatheory.OptimizePassesCorrectness using (_≤ℕ_; z≤n; s≤s; ≤ℕ-refl)
open import Agda.Core.Metatheory.CoreSubjectReduction using (ReducesTo-refl-DataCon)
open import Agda.Core.Metatheory.PatternReduction
open import Agda.Core.Metatheory.NormalPatterns

module Agda.Core.Metatheory.PatternAudit where

private
  instance
    @0 ig : Globals
    ig = audit-globals
  open module @0 G = Globals ig

  @0 ε : Scope Name
  ε = mempty

  @0 one : Index
  one = Suc Zero

  @0 vec : Nat → VecVal
  vec n _ = n

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings sig N z s numeral
  @0 fixed : ∀ n {t} → numeral n ⇒ᵖ t → t ≡ numeral n
  fixed zero (PRDataCon PRSNil) = refl
  fixed (suc n) (PRDataCon (PRSCons h PRSNil)) rewrite fixed n h = refl

  @0 normal : ∀ n {t} → numeral n ⇒ᵖ* t → t ≡ numeral n
  normal n PR*Refl = refl
  normal n (PR*Step p q) rewrite fixed n p = normal n q

module @0 R = Normal natural numeral normal
module @0 O = R.M.O

-- A constructor with an extra argument cannot reduce to a numeral.
data Head : Bool → Term mempty → Set where
  con : ∀ {d} {c : NameDataCon d} {ts} → Head False (TDataCon {d = d} c ts)
  applied-con : ∀ {k t u} → Head k t → Head True (TApp t u)

@0 keep : ∀ {k t u} → Head k t → t ⇒ᵖ u → Head k u
keep con (PRDataCon _) = con
keep (applied-con h) (PRApp p _) = applied-con (keep h p)
keep (applied-con ()) (PRBeta _ _)

@0 keep* : ∀ {k t u} → Head k t → t ⇒ᵖ* u → Head k u
keep* h PR*Refl = h
keep* h (PR*Step p q) = keep* (keep h p) q

@0 extra : ∀ xs {t} → Head True t → Head True (applys t xs)
extra [] h = h
extra (_ ∷ xs) h = extra xs (applied-con h)

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings sig N z s numeral
  @0 initial : ∀ n → Head False (numeral n)
  initial zero = con
  initial (suc _) = con

  @0 impossible : ∀ b → Head True (numeral b) → ⊥
  impossible zero ()
  impossible (suc _) ()

  @0 unique : ∀ n xs b → R.Rank (numeral n) xs b → b ≡ n
  unique n [] b p = trans (sym (count b)) (trans (cong depth (normal n p)) (count n))
  unique n (u ∷ xs) b p = case impossible b (keep* (extra xs (applied-con (initial n))) p) of λ ()

-- Execute two nested successor matches on s (s n). The first equation
-- must survive weakening when the second field comes into scope.
opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings sig N z s numeral
    lookupSizeEnv extendSizeEnvR rScopeVars extScope subExtScope
  @0 α₀ α₁ α₂ : Scope Name
  α₀ = ε ▸ "input"
  α₁ = α₀ ▸ "f"
  α₂ = α₁ ▸ "f"

  @0 θ₀ : Nat → Subst α₀ mempty
  θ₀ n = SNil ▹ "input" ↦ numeral (suc (suc n))

  @0 θ₁ : Nat → Subst α₁ mempty
  θ₁ n = θ₀ n ▹ "f" ↦ numeral (suc n)

  @0 θ₂ : Nat → Subst α₂ mempty
  θ₂ n = θ₁ n ▹ "f" ↦ numeral n

  @0 first-var : NameIn α₀
  first-var = ⟨ "input" ⟩ inHere

  @0 second-var : NameIn α₁
  second-var = ⟨ "f" ⟩ inHere

  @0 last-var : NameIn α₂
  last-var = ⟨ "f" ⟩ inHere

  @0 field-scope : Singleton (dataFieldScope {d = N} s)
  field-scope = sing (Erased "f" ∷ [])

  @0 eq₁ : List (PatEq α₁)
  eq₁ = branchPatEqs N s field-scope (Just first-var) []

  @0 eq₂ : List (PatEq α₂)
  eq₂ = branchPatEqs N s field-scope (Just second-var) eq₁

  @0 sizes : SizeEnv α₂
  sizes = SEExtend {x = "f"} (OLt ∷ []) (SEExtend {x = "f"} (OLt ∷ [])
    (SEExtend {x = "input"} (unitRow Zero one) SEEmpty))

  @0 bottom : ∀ b → NullHead (numeral b) → b ≡ zero
  bottom zero _ = refl
  bottom (suc _) (bare ())

  @0 below : ∀ n b → NullHead (numeral b) → b ≤ℕ n
  below n b h rewrite bottom b h = z≤n

  @0 child : ∀ n xs b → R.Rank (numeral n) xs b → suc b ≤ℕ suc n
  child n xs b h rewrite unique n xs b h = ≤ℕ-refl

  @0 state : ∀ n → R.Frame sizes eq₂ (θ₂ n) (vec (suc (suc n)))
  state n = B.split N s field-scope (TSCons (numeral n) TSNil) second-var (suc n)
    ReducesTo-refl-DataCon PR*Refl (child n , tt) (λ b h → s≤s (below n b h))
    where
      @0 input : VecVal
      input = vec (suc (suc n))
      module @0 E = R.At one SEEmpty [] SNil input (R.empty input)
      module @0 A = R.At one (SEExtend {x = "input"} (unitRow Zero one) SEEmpty) [] (θ₀ n) input
        (E.parameter Zero (numeral (suc (suc n))) (unique (suc (suc n)) []) (below (suc (suc n))))
      module @0 B = R.At one
        (SEExtend {x = "f"} (OLt ∷ []) (SEExtend {x = "input"} (unitRow Zero one) SEEmpty))
        eq₁ (θ₁ n) input
        (A.split N s field-scope (TSCons (numeral (suc n)) TSNil) first-var (suc (suc n))
          ReducesTo-refl-DataCon PR*Refl (child (suc n) , tt) (λ b h → s≤s (below (suc n) b h)))

  @0 smaller rebuilt : Term α₂
  smaller = TDataCon {d = N} s (TSCons (TVar last-var) TSNil)
  rebuilt = TDataCon {d = N} s (TSCons
    (TAnn smaller (El (STyp TLZero) (TData N TSNil TSNil))) TSNil)

  @0 original : NameIn α₂
  original = ⟨ "input" ⟩ (Suc (Suc Zero) ⟨ IsSuc (IsSuc (IsZero refl)) ⟩)

  @0 nested : evalTermVar eq₂ rebuilt ≡ Just original
  nested = refl

  @0 recovered : ∀ n → Common (substTerm (θ₂ n) rebuilt) (numeral (suc (suc n)))
  recovered n = replay (θ₂ n) eq₂ (R.Frame.valid (state n)) rebuilt nested

  @0 different : ∀ n → substTerm (θ₂ n) rebuilt ≡ numeral (suc (suc n)) → ⊥
  different n ()

  @0 args : List (Term α₂)
  args = rebuilt ∷ smaller ∷ TDataCon {d = N} z TSNil ∷ []

  @0 target : Nat → VecVal
  target n Zero = suc (suc n)
  target n (Suc Zero) = suc (suc n)
  target n (Suc (Suc Zero)) = suc n
  target n _ = zero

  @0 expected : CallMat
  expected = (OLe ∷ OUn ∷ []) ∷ (OUn ∷ OLe ∷ []) ∷
    (OUn ∷ OLt ∷ []) ∷ (OUn ∷ OLt ∷ []) ∷ []

  @0 reverse-common : ∀ {t u} → Common t u → Common u t
  reverse-common (v , p , q) = v , q , p

  @0 observed : ∀ n → R.Rank (substTerm (θ₂ n) rebuilt) [] (suc (suc n))
  observed n = R.respect _ _ (reverse-common (recovered n)) [] (suc (suc n)) PR*Refl

  @0 result : ∀ n → SatMat expected (target n) (vec (suc (suc n)))
  result n = B.matrix (target n) OLe (Suc (Suc one)) args
    ≤ℕ-refl (observed n , PR*Refl , PR*Refl , tt)
    where
      module @0 B = R.At one sizes eq₂ (θ₂ n) (vec (suc (suc n))) (state n)

  -- Bind the reconstructed argument, then check that the extended context
  -- still resolves the nested pattern to the original input.
  @0 alias : ∀ n → R.Frame (SEExtend (OLe ∷ []) sizes)
    (weakenPatEqs (subBindDrop subRefl) eq₂) (θ₂ n ▹ "alias" ↦ substTerm (θ₂ n) rebuilt)
    (vec (suc (suc n)))
  alias n = B.let-body rebuilt (suc (suc n)) (observed n) (below _)
    where module @0 B = R.At one sizes eq₂ (θ₂ n) (vec (suc (suc n))) (state n)

  @0 shifted : ∀ n → Common (substTerm (θ₂ n ▹ "alias" ↦ substTerm (θ₂ n) rebuilt)
      (weakenTerm (subBindDrop subRefl) rebuilt)) (numeral (suc (suc n)))
  shifted n = replay _ _ (R.Frame.valid (alias n)) (weakenTerm (subBindDrop subRefl) rebuilt)
    {i = weakenNameIn (subBindDrop subRefl) original} refl

  -- WHNF leaves the annotation on the field. Keep that exact field
  -- in the substitution and use confluence to compare its observations.
  @0 annotated : Nat → Term mempty
  annotated n = TAnn (numeral (suc n)) (El (STyp TLZero) (TData N TSNil TSNil))

  @0 annotated-child : ∀ n xs b → R.Rank (annotated n) xs b → suc b ≤ℕ suc (suc n)
  annotated-child n xs b p = child (suc n) xs b
    (R.respect _ _ (strip _ _ _ (same (numeral (suc n)))) xs b p)

  @0 computed : ∀ n → R.Frame (SEExtend (OLt ∷ []) sizes)
    (weakenPatEqs (subBindDrop subRefl) eq₂) (θ₂ n ▹ "f" ↦ annotated n)
    (vec (suc (suc n)))
  computed n = B.split-term N s field-scope (TSCons (annotated n) TSNil) rebuilt
    (suc (suc n)) ReducesTo-refl-DataCon (observed n) (annotated-child n , tt) (λ b h → s≤s (below (suc n) b h))
    where module @0 B = R.At one sizes eq₂ (θ₂ n) (vec (suc (suc n))) (state n)

  @0 at-zero : R.Frame sizes (MkPatEq N z [] last-var ∷ eq₂) (θ₂ zero) (vec 2)
  at-zero = B.split N z (sing []) TSNil last-var zero ReducesTo-refl-DataCon PR*Refl tt tt
    where module @0 B = R.At one sizes eq₂ (θ₂ zero) (vec 2) (state zero)
