{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
open import Agda.Core.Metatheory.SizeDomain
open import Agda.Core.Metatheory.CoreMetatheory using (module Measures)
open import Agda.Core.Metatheory.PatternReplay
import Agda.Core.Metatheory.MeasuredArguments as MA

module Agda.Core.Metatheory.MeasuredPatterns
  {{@0 globals : Globals}} {{@0 sig : Signature}} (D : Domain)
  (Rank : Term mempty → List (Term mempty) → Domain.Carrier D → Set)
  (_≈_ : Term mempty → Term mempty → Set) where

open Domain D
open Measures D
module P = Semantics _≈_
module A = MA D
module O = A.Observe Rank

-- State the local semantic laws once. No hypotheses about table lookup,
-- nested reconstruction or size-row calculations occur in these laws.
record Laws : Set where
  field
    @0 identity : ∀ t → t ≈ t
    @0 annotation : ∀ t B u → t ≈ u → TAnn t B ≈ u
    @0 respect : ∀ t u → t ≈ u → ∀ xs b → Rank t xs b → Rank u xs b
    @0 push : ∀ t u xs b → Rank (TApp t u) xs b → Rank t (u ∷ xs) b

module ScopeProof (laws : Laws) {@0 α : Scope Name} (ar : Index)
  (env : SizeEnv α) (ps : List (PatEq α)) (θ : Subst α mempty) (v : VecVal)
  (@0 valid : P.Valid θ ps) where

  open Laws laws
  module S = O.InScope ar env ps θ v
  module R = P.Replay identity annotation θ ps valid

  -- A nullary value must lie below witnesses for the rows in scope.
  @0 Bases : Set
  Bases = ∀ d c es → evalTermVars ps es ≡ Just [] → S.Least (TDataCon {d = d} c es)

  @0 matched : ∀ d c es vs i → evalTermVars ps es ≡ Just vs → findPatEq d c vs ps ≡ Just i →
    S.Matches (TDataCon {d = d} c es) i
  matched d c es vs i args hit = respect _ _ (valid (found d c vs ps hit) _ (R.terms es args))

  @0 support : Bases → ∀ e → S.Supported e
  support h (TApp t u) = support h t , push _ _
  support h (TAnn t B) = support h t , respect _ _ (annotation _ _ _ (identity _))
  support h (TDataCon {d} c es) with evalTermVars ps es in args
  ... | Nothing = S.unmatched
  ... | Just [] with findPatEq d c [] ps in hit
  ...   | Nothing = S.base (h d c es args)
  ...   | Just i = S.base-match i (h d c es args) (matched d c es [] i args hit)
  support h (TDataCon {d} c es) | Just (j ∷ js) with findPatEq d c (j ∷ js) ps in hit
  ...   | Nothing = S.unmatched
  ...   | Just i = S.matched i (matched d c es (j ∷ js) i args hit)
  support h (TVar _) = tt
  support h (TDef _) = tt
  support h (TData _ _ _) = tt
  support h (TRec _ _) = tt
  support h (TRecCon _ _) = tt
  support h (TLam _ _) = tt
  support h (TProj _ _) = tt
  support h (TCase _ _ _ _ _) = tt
  support h (TPi _ _ _ _) = tt
  support h (TSort _) = tt
  support h TLevel = tt
  support h TLZero = tt
  support h (TLSuc _) = tt
  support h (TLMax _ _) = tt
  support h (TPrimTy _) = tt
  support h (TLit _) = tt
  support h (TLet _ _ _) = tt

  -- Callers provide only observations for supplied arguments up to arity.
  -- All reconstruction, padding and truncation follow from the checker.
  @0 Observations : VecVal → Index → Index → List (Term α) → Set
  Observations w i Zero args = ⊤
  Observations w i (Suc n) [] = ⊤
  Observations w i (Suc n) (e ∷ es) =
    Rank (substTerm θ e) [] (w i) × Observations w (Suc i) n es

  @0 arguments : Bases → ∀ w i n args → Observations w i n args → S.Arguments w i n args
  arguments h w i Zero args _ = S.done
  arguments h w i (Suc n) [] _ = S.missing
  arguments h w i (Suc n) (e ∷ es) (p , rest) =
    S.arg (support h e) p (arguments h w (Suc i) n es rest)

  @0 matrix : Bases → O.Env v env θ → ∀ w gd n args → SatOrd gd (w Zero) (v Zero) →
    Observations w (Suc Zero) n args → SatMat (buildCallMat gd ar n env ps args) w v
  matrix h ρ w gd n args g obs = S.matrix-sound gd ρ g (arguments h w (Suc Zero) n args obs)
