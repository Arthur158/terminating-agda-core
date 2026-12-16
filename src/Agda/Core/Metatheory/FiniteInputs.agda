{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
open import Agda.Core.Metatheory.SpineReplay using (Same; backward; beta; local-let; annotation)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (lookupSubst-cons-there-c)
open import Agda.Core.Metatheory.CoreMetatheory using (maxNat; VecVal; SatMat; SatOrd)
open import Agda.Core.Metatheory.ErasureCorrectness using (EvCDataCon)
open import Agda.Core.Metatheory.CheckerCompleteness using (_≤F_)
import Agda.Core.Metatheory.ConstructorRanks as H

module Agda.Core.Metatheory.FiniteInputs
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private
  open module @0 G = Globals globals
  variable
    @0 α : Scope Name
    @0 β : RScope Name
    @0 x : Name
    θ : Subst α mempty
    t u : Term mempty

@0 Data : Term mempty → Set
Data t = Σ[ n ∈ Nat ] H.Finite t n

@0 Inputs : Subst α mempty → Set
Inputs θ = ∀ i → Data (substTerm θ (TVar i))

opaque
  unfolding ScopeThings
  @0 empty : Inputs SNil
  empty (⟨ _ ⟩ (_ ⟨ () ⟩))

  @0 extend : Inputs θ → Data t → Inputs (θ ▹ x ↦ t)
  extend ρ p (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) = p
  extend {θ = θ} {t} {x} ρ p (⟨ y ⟩ (Suc k ⟨ IsSuc q ⟩)) =
    transport Data (sym (lookupSubst-cons-there-c {y = x} θ t y (k ⟨ q ⟩))) (ρ (⟨ y ⟩ (k ⟨ q ⟩)))

opaque
  unfolding ScopeThings RScope extScope
  @0 enter : (r : Singleton β) (ts : TermS mempty β) {n : Nat} →
    Inputs θ → H.Forest ts n → Inputs (extSubst θ ts)
  enter (sing []) TSNil ρ H.nil = ρ
  enter {θ = θ} (sing (Erased x ∷ xs)) (TSCons t ts) ρ (H.cons p ps) =
    enter {θ = θ ▹ x ↦ t} (sing xs) ts (extend {θ = θ} {x = x} ρ (_ , p)) ps

-- No global function calls. A syntactic test, independent of evaluation
-- fuel, determines whether the following structural proof applies.
mutual
  data Fragment {@0 α : Scope Name} : Term α → Set where
    var : ∀ i → Fragment (TVar i)
    con : ∀ {d} {c : NameDataCon d} {ts} → Fields ts → Fragment (TDataCon {d = d} c ts)
    ann : ∀ {e A} → Fragment e → Fragment (TAnn e A)
    local-bind : ∀ {x e b} → Fragment e → Fragment b → Fragment (TLet x e b)
    app : ∀ {x b e} → Fragment e → Fragment b → Fragment (TApp (TLam x b) e)

  data Fields {@0 α : Scope Name} : ∀ {@0 β} → TermS α β → Set where
    nil : Fields TSNil
    cons : ∀ {@0 β x} {e} {es : TermS α β} →
      Fragment e → Fields es → Fields (TSCons {x = x} e es)

mutual
  @0 inspect : (e : Term α) → Maybe (Fragment e)
  inspect (TVar i) = Just (var i)
  inspect (TDataCon c ts) = con <$> inspect-fields ts
  inspect (TAnn e _) = ann <$> inspect e
  inspect (TLet _ e b) = local-bind <$> inspect e <*> inspect b
  inspect (TApp (TLam _ b) e) = app <$> inspect e <*> inspect b
  inspect _ = Nothing

  @0 inspect-fields : (ts : TermS α β) → Maybe (Fields ts)
  inspect-fields TSNil = Just nil
  inspect-fields (TSCons e es) = cons <$> inspect e <*> inspect-fields es

@0 rewind : Same t u → Data u → Data t
rewind eq (n , H.node p ps) = n , H.node (backward eq p) ps

mutual
  @0 close : (θ : Subst α mempty) → Inputs θ → ∀ e → Fragment e → Data (substTerm θ e)
  close θ ρ (TVar i) (var _) = ρ i
  close θ ρ (TDataCon c ts) (con h) with close-fields θ ρ ts h
  ... | n , ps = n , H.node EvCDataCon ps
  close θ ρ (TAnn e A) (ann h) = rewind annotation (close θ ρ e h)
  close θ ρ (TLet x e b) (local-bind p q) = rewind (local-let θ e b)
    (close (θ ▹ x ↦ substTerm θ e) (extend {θ = θ} {x = x} ρ (close θ ρ e p)) b q)
  close θ ρ (TApp (TLam x b) e) (app p q) = rewind (beta θ b (substTerm θ e))
    (close (θ ▹ x ↦ substTerm θ e) (extend {θ = θ} {x = x} ρ (close θ ρ e p)) b q)

  @0 close-fields : (θ : Subst α mempty) → Inputs θ → (es : TermS α β) → Fields es →
    Σ[ n ∈ Nat ] H.Forest (substTermS θ es) n
  close-fields θ ρ TSNil _ = zero , H.nil
  close-fields θ ρ (TSCons e es) (cons p q) with close θ ρ e p | close-fields θ ρ es q
  ... | m , h | n , hs = maxNat (suc m) n , H.cons h hs

@0 Prefix : Index → List (Term α) → Set
Prefix Zero _ = ⊤
Prefix (Suc _) [] = ⊤
Prefix (Suc k) (e ∷ es) = Fragment e × Prefix k es

module Call {@0 α : Scope Name} (ar : Index) (env : SizeEnv α) (ps : List (PatEq α))
  (θ : Subst α mempty) (v : VecVal) (f : H.Frame env ps θ v) (@0 ρ : Inputs θ) where
  module A = H.At ar env ps θ v f

  @0 heights : ∀ k es → Prefix k es → Σ[ ns ∈ List Nat ] A.Samples k es ns
  heights Zero _ _ = [] , A.stop
  heights (Suc k) [] _ = [] , A.missing
  heights (Suc k) (e ∷ es) (p , ps′) with close θ ρ e p | heights k es ps′
  ... | n , q | ns , qs = (n ∷ ns) , A.next q qs

  -- A single vector and bound work at every larger fuel. No evaluation
  -- premise about the destination function or the arguments is required.
  @0 eventual : ∀ k es → Prefix k es → ∀ gd guard (g : SatOrd gd guard (v Zero)) →
    Σ[ bound ∈ Fuel ] Σ[ w ∈ VecVal ] ∀ fl → bound ≤F fl →
      Σ[ p ∈ SatMat (buildCallMat gd ar k env ps es) w v ]
        A.certify fl gd guard g k es ≡ Just (w , p)
  eventual k es ok gd guard g with heights k es ok
  ... | ns , qs = A.sample-cost qs , A.read (guard ∷ ns) ,
    λ fl le → A.certified qs le gd guard g
