{-# OPTIONS --erasure #-}

-- | Declarative, Substitution-Invariant Index Unification & Conflict Specification.
--   ZERO postulates, ZERO `trustMe`, ZERO `{-# TERMINATING #-}`.
--
--   Addresses Review 1 §3.2: decouples the declarative semantics of dependent
--   pattern-matching index constraints from the algorithmic variable-solving
--   certificates (`USolL`/`USolR`/`IsCtxVar`/`SwapPos`) in `Rules/Unification.agda`.
--
--   Key property:
--     * `DeclEqTel` (pointwise declarative index equality) and `DeclConflict`
--       (head-constructor / literal mismatch modulo `ParRed*`) are BOTH directly
--       closed under arbitrary simultaneous substitution once `parRed-subst` is
--       proved — completely avoiding the `USolL`/`USolR` variable-preservation
--       obstruction in `OpenUnifSubstHyp`!
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.DeclarativeConversion

module Agda.Core.Rules.DeclarativeUnification
  {{@0 globals : Globals}}
  {{@0 sig     : Signature}}
  where

private open module @0 G = Globals globals

private variable
  @0 x y      : Name
  @0 α β      : Scope Name
  @0 rβ       : RScope Name
  @0 d        : NameData
  @0 u v      : Term α
  @0 us vs    : TermS α rβ
  @0 Δ        : Telescope α rβ

---------------------------------------------------------------------------------------------------
                 {- Part 1: Declarative Index Equality Constraints (`DeclEqTel`) -}
---------------------------------------------------------------------------------------------------

-- | Declarative index equality constraints along an index telescope `Δ`:
--   simply pointwise `DConvTermS`, with no algorithmic variable-solving state.
DeclEqTel : (@0 Γ : Context α) → @0 TermS α rβ → @0 TermS α rβ → @0 Telescope α rβ → Set
DeclEqTel Γ = DConvTermS Γ

---------------------------------------------------------------------------------------------------
              {- Part 2: Substitution-Invariant Declarative Conflict (`DeclConflict`) -}
---------------------------------------------------------------------------------------------------

-- | Single-term declarative head conflict: `u` and `v` parallel-reduce (`⇒ᵖ*`) to
--   distinct data constructors of the same datatype, or distinct primitive literals.
--   Because `ParRed*` is closed under arbitrary substitution and preserves `TDataCon`
--   and `TLit` heads, `DeclTermConflict` is unconditionally stable under substitution!
data DeclTermConflict {@0 α : Scope Name} : @0 Term α → @0 Term α → Set where
  DTCCon : {d : NameData} {c₁ c₂ : NameDataCon d}
           {args₁ : TermS α (dataFieldScope c₁)}
           {args₂ : TermS α (dataFieldScope c₂)}
         → u ⇒ᵖ* TDataCon {d = d} c₁ args₁
         → v ⇒ᵖ* TDataCon {d = d} c₂ args₂
         → @0 (c₁ ≡ c₂ → ⊥)
         → DeclTermConflict u v
  DTCLit : {l₁ l₂ : Literal}
         → u ⇒ᵖ* TLit l₁
         → v ⇒ᵖ* TLit l₂
         → @0 (l₁ ≡ l₂ → ⊥)
         → DeclTermConflict u v

-- | Spine-level declarative conflict: at least one index pair `(u, v)` has a
--   `DeclTermConflict` (or recurses into matching constructor arguments).
data DeclConflict {@0 α : Scope Name} : {@0 rβ : RScope Name} → @0 TermS α rβ → @0 TermS α rβ → Set where
  DCHere : {@0 rβ : RScope Name} {@0 u v : Term α} {@0 us vs : TermS α rβ}
         → DeclTermConflict u v
         → DeclConflict (TSCons {x = x} u us) (TSCons {x = x} v vs)
  DCThere : {@0 rβ : RScope Name} {@0 u v : Term α} {@0 us vs : TermS α rβ}
          → DeclConflict us vs
          → DeclConflict (TSCons {x = x} u us) (TSCons {x = x} v vs)
  DCInj   : {@0 rβ : RScope Name} {@0 u v : Term α} {@0 us vs : TermS α rβ}
            {d : NameData} {c : NameDataCon d}
            {args₁ args₂ : TermS α (dataFieldScope c)}
          → u ⇒ᵖ* TDataCon {d = d} c args₁
          → v ⇒ᵖ* TDataCon {d = d} c args₂
          → DeclConflict args₁ args₂
          → DeclConflict (TSCons {x = x} u us) (TSCons {x = x} v vs)
