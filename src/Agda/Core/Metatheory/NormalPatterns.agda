{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce using (ReducesTo)
open import Agda.Core.Rules.Termination
open import Agda.Core.Rules.DeclarativeConversion
open import Agda.Core.Metatheory.ConfluenceBridge using (reducesTo-closed-parRed*)
open import Agda.Core.Metatheory.ParallelReduction using (parRed-refl; parRed*-confluence)
open import Agda.Core.Metatheory.PatternReplay
open import Agda.Core.Metatheory.PatternReduction
open import Agda.Core.Metatheory.SizeDomain using (Domain)
open import Agda.Core.Metatheory.CoreMetatheory using (module Measures)
import Agda.Core.Metatheory.MeasuredPatterns as MP

module Agda.Core.Metatheory.NormalPatterns
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals

@0 applied : ∀ (xs : List (Term mempty)) {t u} → t ⇒ᵖ u → applys t xs ⇒ᵖ applys u xs
applied [] p = p
applied (x ∷ xs) p = applied xs (PRApp p (parRed-refl x))

@0 applied* : ∀ (xs : List (Term mempty)) {t u} → t ⇒ᵖ* u → applys t xs ⇒ᵖ* applys u xs
applied* xs PR*Refl = PR*Refl
applied* xs (PR*Step p q) = PR*Step (applied xs p) (applied* xs q)

-- A nullary constructor stays at the head even under further applications.
data NullHead : Term mempty → Set where
  bare : ∀ {d} {c : NameDataCon d} {ts} → flatten ts ≡ [] → NullHead (TDataCon {d = d} c ts)
  app : ∀ {t u} → NullHead t → NullHead (TApp t u)

@0 empty-fields : ∀ {@0 β} {ts us : TermS mempty β} → ParRedS ts us → flatten ts ≡ [] → flatten us ≡ []
empty-fields PRSNil _ = refl
empty-fields (PRSCons _ _) ()

@0 stable : ∀ {t u} → NullHead t → t ⇒ᵖ u → NullHead u
stable (bare e) (PRDataCon p) = bare (empty-fields p e)
stable (app h) (PRApp p _) = app (stable h p)
stable (app ()) (PRBeta _ _)

@0 stable* : ∀ {t u} → NullHead t → t ⇒ᵖ* u → NullHead u
stable* h PR*Refl = h
stable* h (PR*Step p q) = stable* (stable h p) q

@0 spine : ∀ xs {t} → NullHead t → NullHead (applys t xs)
spine [] h = h
spine (x ∷ xs) h = spine xs (app h)

@0 no-fields : ∀ {@0 α β} ps (ts : TermS α β) (θ : Subst α mempty) →
  evalTermVars ps ts ≡ Just [] → flatten (substTermS θ ts) ≡ []
no-fields ps TSNil θ _ = refl
no-fields ps (TSCons t ts) θ h with evalTermVar ps t
... | Nothing = case h of λ ()
... | Just _ with evalTermVars ps ts
...   | Nothing = case h of λ ()
...   | Just _ = case h of λ ()

-- A carrier value is witnessed by reduction to its chosen normal form.
-- Confluence transfers such witnesses across any successfully replayed match.
module Normal (D : Domain) (@0 form : Domain.Carrier D → Term mempty)
  (@0 normal : ∀ b {u} → form b ⇒ᵖ* u → u ≡ form b) where
  open Domain D
  open Measures D

  @0 Rank : Term mempty → List (Term mempty) → Carrier → Set
  Rank t xs b = applys t xs ⇒ᵖ* form b

  module @0 M = MP D Rank Common

  @0 respect : ∀ t u → Common t u → ∀ xs b → Rank t xs b → Rank u xs b
  respect t u (v , p , q) xs b h with parRed*-confluence (singScope CtxEmpty) h (applied* xs p)
  ... | w , f , g rewrite normal b f = parRed*-trans (applied* xs q) g

  @0 laws : M.Laws
  laws = record
    { identity = same
    ; annotation = strip
    ; respect = respect
    ; push = λ _ _ _ _ p → p
    }

  module @0 O = M.O

  record Frame {@0 α : Scope Name} (env : SizeEnv α) (ps : List (PatEq α))
    (θ : Subst α mempty) (v : VecVal) : Set where
    field
      @0 valid : P.Valid θ ps
      @0 sizes : O.Env v env θ
      @0 least : ∀ b → NullHead (form b) → O.Bounds v b env

  @0 empty : ∀ v → Frame SEEmpty [] SNil v
  empty v = record { valid = P.empty _ ; sizes = O.empty ; least = λ _ _ → O.nil }

  -- A nonempty match must also put the smallest constructor values
  -- strictly below the parent, even for a field with no bare observation.
  @0 Positive : ∀ {@0 β} → Carrier → TermS mempty β → Set
  Positive a TSNil = ⊤
  Positive a (TSCons _ _) = ∀ b → NullHead (form b) → b ≺ a

  @0 tail-pos : ∀ {@0 β} {a} (us : TermS mempty β) →
    (∀ b → NullHead (form b) → b ≺ a) → Positive a us
  tail-pos TSNil _ = tt
  tail-pos (TSCons _ _) p = p

  opaque
    unfolding ScopeThings RScope extScope extendSizeEnvR
    @0 lower-fields : ∀ {@0 α β} {env : SizeEnv α} {v a b}
      (scope : Singleton β) (ts : TermS mempty β) r →
      SatRowFrom (Suc Zero) r a v → NullHead (form b) → Positive a ts → O.Bounds v b env →
      O.Bounds v b (extendSizeEnvR scope (descRow r) env)
    lower-fields (sing []) TSNil r sat h pos bounds = bounds
    lower-fields (sing (Erased x ∷ xs)) (TSCons t ts) r sat h pos bounds =
      lower-fields (sing xs) ts r sat h (tail-pos ts pos)
        (O.add reflexive (M.A.field-row (Suc Zero) r (pos _ h) sat) bounds)

  module At {@0 α : Scope Name} (ar : Index) (env : SizeEnv α) (ps : List (PatEq α))
    (θ : Subst α mempty) (v : VecVal) (frame : Frame env ps θ v) where
    open Frame frame
    module @0 S = M.ScopeProof laws ar env ps θ v valid

    @0 bases : S.Bases
    bases d c es h xs b p =
      least b (stable* (spine xs (bare (no-fields ps es θ h))) p)

    @0 parameter : ∀ {@0 x} i t →
      (∀ b → Rank t [] b → b ≡ M.A.atColumn v (Suc Zero) i) →
      (∀ b → NullHead (form b) → b ≼ M.A.atColumn v (Suc Zero) i) →
      Frame (SEExtend (unitRow i ar) env) (weakenPatEqs (subBindDrop subRefl) ps) (θ ▹ x ↦ t) v
    parameter i t same-size low = record
      { valid = P.binder θ t ps valid
      ; sizes = O.extend sizes (O.input i ar same-size)
      ; least = λ b h → O.add (low b h) (M.A.parameter-row (Suc Zero) i ar v) (least b h)
      }

    @0 let-body : ∀ {@0 x} e a → Rank (substTerm θ e) [] a →
      (∀ b → NullHead (form b) → b ≼ a) →
      Frame (SEExtend (termSizeRow ar env ps e) env) (weakenPatEqs (subBindDrop subRefl) ps)
        (θ ▹ x ↦ substTerm θ e) v
    let-body e a p low = record
      { valid = P.binder θ _ ps valid
      ; sizes = S.S.let-body e sizes (S.support bases e)
      ; least = λ b h → O.add (low b h) (S.S.sound e sizes (S.support bases e) [] a p) (least b h)
      }

    @0 split : ∀ d (c : NameDataCon d) r ts i a →
      ReducesTo CtxEmpty (valueOf θ i) (TDataCon {d = d} c ts) →
      Rank (valueOf θ i) [] a → O.Smaller a ts → Positive a ts →
      Frame (extendSizeEnvR r (descRow (lookupSizeEnv env i)) env)
        (branchPatEqs d c r (Just i) ps) (extSubst θ ts) v
    split d c r ts i a red parent small pos = record
      { valid = enter d c r ts θ i ps valid red
      ; sizes = S.S.branch (TVar i) r ts sizes tt parent small
      ; least = λ b h → lower-fields r ts (lookupSizeEnv env i)
          (O.binding sizes i [] a parent) h pos (least b h)
      }

    -- A computed scrutinee adds no equation. Its derived row is still
    -- available for every field, including under nested applications.
    @0 split-term : ∀ d (c : NameDataCon d) r ts e a →
      ReducesTo CtxEmpty (substTerm θ e) (TDataCon {d = d} c ts) →
      Rank (TDataCon {d = d} c ts) [] a → O.Smaller a ts → Positive a ts →
      Frame (extendSizeEnvR r (descRow (termSizeRow ar env ps e)) env)
        (branchPatEqs d c r Nothing ps) (extSubst θ ts) v
    split-term d c r ts e a red observed small pos =
      let parent = parRed*-trans (reducesTo-closed-parRed* red) observed
      in record
      { valid = P.branch d c r ts θ Nothing ps valid tt
      ; sizes = S.S.branch e r ts sizes (S.support bases e) parent small
      ; least = λ b h → lower-fields r ts (termSizeRow ar env ps e)
          (S.S.sound e sizes (S.support bases e) [] a parent) h pos (least b h)
      }

    @0 matrix : ∀ w gd n args → SatOrd gd (w Zero) (v Zero) →
      S.Observations w (Suc Zero) n args → SatMat (buildCallMat gd ar n env ps args) w v
    matrix = S.matrix bases sizes
