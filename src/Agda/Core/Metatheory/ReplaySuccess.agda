{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude hiding (σ)
open import Agda.Core.Name
open import Agda.Core.Metatheory.ReplayExposure using (Opens; expose-ok)
open import Agda.Core.Metatheory.CheckerCompleteness using (_≤F_; FLeNone)
open import Agda.Core.Syntax
open import Agda.Core.Metatheory.CoreTypingMetatheory using (sing-eq)
open import Agda.Core.Metatheory.ConversionConfluence using (convSort-sym)
open import Agda.Core.Checkers.Converter using (neutralLookup)
open import Agda.Core.Rules.Conversion
open import Agda.Core.TCM.Instances
open import Agda.Core.Metatheory.ReductionSubst using (Equations; equations)
import Agda.Core.Metatheory.NeutralImages as N
import Agda.Core.Metatheory.ReverseDomain as R

module Agda.Core.Metatheory.ReplaySuccess
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

open R.Target
private variable
  @0 α β : Scope Name
  @0 Γ : Context α
  @0 l r : Term α

-- A purely structural fragment of level arithmetic. The terms may be
-- open and the recorded weak-head reductions may end in neutrals.
@0 Arithmetic : ∀ {i} → Γ ⊢ l +[ i ]≤ˡ r → Set
Arithmetic LLRefl = ⊤
Arithmetic LLZero = ⊤
Arithmetic (LLSucL p) = Arithmetic p
Arithmetic (LLSucR p) = Arithmetic p
Arithmetic (LLSucBoth p) = Arithmetic p
Arithmetic (LLMaxL p q) = Arithmetic p × Arithmetic q
Arithmetic (LLMaxR1 p) = Arithmetic p
Arithmetic (LLMaxR2 p) = Arithmetic p
Arithmetic (LLRedL _ p) = Arithmetic p
Arithmetic (LLRedR _ p) = Arithmetic p
Arithmetic (LLNeu _) = ⊥

@0 Found : ∀ {A : Set} → Maybe A → Set
Found (Just _) = ⊤
Found Nothing = ⊥

@0 inspected : ∀ {i} (p : Γ ⊢ l +[ i ]≤ˡ r) → Arithmetic p → Found (R.Rename.Check.inspect-levels p)
inspected LLRefl _ = tt
inspected LLZero _ = tt
inspected (LLSucL p) h = inspected p h
inspected (LLSucR p) h = inspected p h
inspected (LLSucBoth p) h = inspected p h
inspected (LLMaxL p q) (h , k)
  with R.Rename.Check.inspect-levels p | inspected p h | R.Rename.Check.inspect-levels q | inspected q k
... | Just _ | _ | Just _ | _ = tt
inspected (LLMaxR1 p) h = inspected p h
inspected (LLMaxR2 p) h = inspected p h
inspected (LLRedL _ p) h with R.Rename.Check.inspect-levels p | inspected p h
... | Just _ | _ = tt
inspected (LLRedR _ p) h with R.Rename.Check.inspect-levels p | inspected p h
... | Just _ | _ = tt
inspected (LLNeu _) ()

@0 SortFit : ∀ {s t} → Γ ⊢ s ≅ˢ t → Set
SortFit (CSortTyp p q) = Arithmetic p × Arithmetic q
SortFit (CSortProp p q) = Arithmetic p × Arithmetic q
SortFit (CSortSSet p q) = Arithmetic p × Arithmetic q
SortFit _ = ⊤

@0 sort-ok : ∀ {s t} (p : Γ ⊢ s ≅ˢ t) → SortFit p → Found (R.Rename.Check.inspect-sorts p)
sort-ok CSortRefl _ = tt
sort-ok (CSortInf _ _ _) _ = tt
sort-ok (CSortPropInf _ _ _) _ = tt
sort-ok (CSortSSetInf _ _ _) _ = tt
sort-ok (CSortTyp p q) (h , k)
  with R.Rename.Check.inspect-levels p | inspected p h | R.Rename.Check.inspect-levels q | inspected q k
... | Just _ | _ | Just _ | _ = tt
sort-ok (CSortProp p q) (h , k)
  with R.Rename.Check.inspect-levels p | inspected p h | R.Rename.Check.inspect-levels q | inspected q k
... | Just _ | _ | Just _ | _ = tt
sort-ok (CSortSSet p q) (h , k)
  with R.Rename.Check.inspect-levels p | inspected p h | R.Rename.Check.inspect-levels q | inspected q k
... | Just _ | _ | Just _ | _ = tt

@0 self : (r : Singleton α) → sing-eq r r ≡ refl
self (sing _) = refl

private variable
  @0 a b : Type α
  @0 Δ : Context β
  @0 σ : α ⇒ β

@0 World : (α ⇒ β) → Context α → Context β → Set
World σ Γ Δ = Equations σ Γ Δ × N.Free σ Γ Δ

module Budget (@0 limit : Fuel) where
  module At {@0 α β : Scope Name} {σ : α ⇒ β} {Γ : Context α} {Δ : Context β}
    (@0 eq : Equations σ Γ Δ) (@0 free : N.Free σ Γ Δ) where

    private variable
      @0 srcTy : Type α
      @0 u v : Term α

    -- This specification uses reductions but never assumes replay succeeds.
    -- Each product is read from the target spine, independently of the
    -- product used by the source comparison.
    @0 Fits : Γ ⊢ u ~ v ∶ srcTy → Type β → Set
    @0 Accepts : Γ ⊢ u ≅ v ∶ srcTy → Type β → Set

    Fits (CNVar {⟨ w ⟩ k} e) b =
      let ⟨ z ⟩ (j , _ , _) = N.image free k e
      in lookupVar Δ (⟨ z ⟩ j) ≡ b
    Fits (CNDef {f} _) b = getType sig f ≡ b
    Fits {v = TApp _ w} (CNApp n _ p) b =
      Σ0[ x ∈ Name ] Σ[ t ∈ Type β ] Σ[ q ∈ Qty ] Σ[ d ∈ Type β ] Σ[ c ∈ Type (β ▸ x) ]
        (Fits n t × (Opens limit Δ (unType t) (TPi q x d c) ×
          (Accepts p d × substTop (singScope Δ) (substTerm σ w) c ≡ b)))
    Fits _ _ = ⊥

    Accepts (CTyRed _ p) b = Accepts p b
    Accepts CRefl _ = ⊤
    Accepts (CRedL _ p) b = Accepts p b
    Accepts (CRedR _ p) b = Accepts p b
    Accepts (CNeu n) _ = Σ[ t ∈ Type β ] Fits n t
    Accepts (CLevel p q) (El _ TLevel) = Arithmetic p × Arithmetic q
    Accepts (CPropIrrel _) (El (SProp _) _) = ⊤
    Accepts (CPropIrrel _) (El (SPropInf _) _) = ⊤
    Accepts _ _ = ⊥

    module Run (@0 env : TCEnv) (@0 enough : limit ≤F tcFuel env) where
      @0 Result : (t : Term β) → Type β → Set
      Result t b = Σ[ p ∈ (Δ ⊢ t ~ t ∶ b) ] runTCM (root Δ t) env ≡ Right (b , p)

      @0 variable-ok : (t : Term β) (x : NameIn β) → t ≡ TVar x → lookupLet Δ (proj₂ x) ≡ Nothing →
        Result t (lookupVar Δ x)
      variable-ok .(TVar x) x refl e = help (lookupLet Δ (proj₂ x)) refl e
        where
        @0 help : (m : Maybe (Term β)) (k : lookupLet Δ (proj₂ x) ≡ m) → m ≡ Nothing →
          Σ[ p ∈ (Δ ⊢ TVar x ~ TVar x ∶ lookupVar Δ x) ]
            runTCM (neutralLookup Δ x m k) env ≡ Right (lookupVar Δ x , p)
        help Nothing k refl = CNVar k , refl

      @0 success : (n : Γ ⊢ u ~ v ∶ srcTy) (b : Type β) → Fits n b →
        Σ[ p ∈ (Δ ⊢ substTerm σ v ~ substTerm σ u ∶ b) ]
          runTCM (rebuild (eq , free) n) env ≡ Right (b , p)
      @0 arg-ok : (p : Γ ⊢ u ≅ v ∶ srcTy) (b : Type β) → Accepts p b →
        Σ[ q ∈ (Δ ⊢ substTerm σ v ≅ substTerm σ u ∶ b) ]
          runTCM (argument (eq , free) p b) env ≡ Right q

      success (CNVar {⟨ w ⟩ k} e) b h with N.image free k e
      ... | ⟨ z ⟩ (j , eqv , stuck) with h
      ... | refl = variable-ok _ (⟨ z ⟩ j) eqv stuck
      success (CNDef e) _ refl = CNDef e , refl
      success (CNApp n _ p) _ (⟨ x ⟩ (t , q , d , c , h , red , k , refl))
        with success n t h | expose-ok env enough red | arg-ok p d k
      ... | prefix , ep | _ , er | arg , ea rewrite ep | er | ea = _ , refl
      success (CNProj _ _ _) _ ()
      success (CNCase _ _ _ _ _ _ _ _ _ _ _) _ ()

      arg-ok (CTyRed _ p) b h with arg-ok p b h
      ... | q , e rewrite e = q , refl
      arg-ok CRefl b _ = CRefl , refl
      arg-ok (CPropIrrel _) (El (SProp _) _) _ = CPropIrrel refl , refl
      arg-ok (CPropIrrel _) (El (SPropInf _) _) _ = CPropIrrel refl , refl
      arg-ok (CRedL r p) b h with arg-ok p b h
      ... | q , e rewrite e = _ , refl
      arg-ok (CRedR r p) b h with arg-ok p b h
      ... | q , e rewrite e = _ , refl
      arg-ok (CNeu n) b (t , h) with success n t h
      ... | q , e rewrite e = CNeu q , refl
      arg-ok (CLevel p q) (El _ TLevel) (h , k)
        with R.Rename.Check.inspect-levels q | inspected q k | R.Rename.Check.inspect-levels p | inspected p h
      ... | Just _ | _ | Just _ | _ = _ , refl


  -- Check the domain in the current world and the codomain after
  -- rebinding. The two comparisons may use different binder names.
  @0 Ready : World σ Γ Δ → Γ ⊢ a ≅ᵀ b → Set
  @0 Head : World σ Γ Δ → Γ ⊢ l ≅ᵀᵐ r → Set
  Ready h CTypeRefl = ⊤
  Ready h (CType s p) = SortFit (convSort-sym s) × Head h p
  Head h CTRefl = ⊤
  Head h CTLevel = ⊤
  Head h (CTSort s) = SortFit (convSort-sym s)
  Head h (CTRedL _ p) = Head h p
  Head h (CTRedR _ p) = Head h p
  Head {σ = σ} {l = TPi _ x d _} {r = TPi _ y d′ _} h (CTPi p q) =
    Ready h p × Ready (across {x = x} {y = y} d (substType σ d′) h) q
  Head (eq , vars) (CTNeu n) = Σ[ t ∈ Type _ ] At.Fits eq vars n t
  Head h _ = ⊥

  @0 Guaranteed : Γ ⊢ a ≅ᵀ b → Set
  Guaranteed {Γ = Γ} = Ready (equations (R.unit-law Γ) , N.unit Γ)

  module Run (@0 env : TCEnv) (@0 enough : limit ≤F tcFuel env) where
    @0 succeeds : (h : World σ Γ Δ) (p : Γ ⊢ a ≅ᵀ b) → Ready h p →
      Σ[ q ∈ (Δ ⊢ substType σ b ≅ᵀ substType σ a) ] runTCM (types h p) env ≡ Right q
    @0 head-ok : (h : World σ Γ Δ) (p : Γ ⊢ l ≅ᵀᵐ r) → Head h p →
      Σ[ q ∈ (Δ ⊢ substTerm σ r ≅ᵀᵐ substTerm σ l) ] runTCM (terms h p) env ≡ Right q

    succeeds h CTypeRefl _ = CTypeRefl , refl
    succeeds h (CType s p) (i , k)
      with R.Rename.Check.inspect-sorts (convSort-sym s) | sort-ok (convSort-sym s) i | head-ok h p k
    ... | Just _ | _ | q , e rewrite e = _ , refl

    head-ok h CTRefl _ = CTRefl , refl
    head-ok h CTLevel _ = CTLevel , refl
    head-ok h (CTSort s) i with R.Rename.Check.inspect-sorts (convSort-sym s) | sort-ok (convSort-sym s) i
    ... | Just _ | _ = _ , refl
    head-ok h (CTRedL _ p) k with head-ok h p k
    ... | q , e rewrite e = _ , refl
    head-ok h (CTRedR _ p) k with head-ok h p k
    ... | q , e rewrite e = _ , refl
    head-ok {σ = σ} {Γ = Γ} {l = TPi _ x d _} {r = TPi _ y d′ _} h (CTPi p q) (i , k)
      with succeeds h p i | succeeds (across {x = x} {y = y} d (substType σ d′) h) q k
    ... | u , ep | v , eq rewrite ep | self (singScope Γ) | eq = _ , refl
    head-ok (eq , vars) (CTNeu n) (t , k) with At.Run.success eq vars env enough n t k
    ... | q , e rewrite e = CTNeu q , refl
    head-ok h (CTPrimTy _ _ _) ()
    head-ok h (CTData _ _ _) ()
    head-ok h (CTRec _ _) ()

    -- The certificate is independent of the particular run. Neither
    -- replay nor a fresh conversion is assumed to succeed.
    @0 backward-ok : (p : Γ ⊢ a ≅ᵀ b) → Guaranteed p →
      Σ[ q ∈ (Γ ⊢ b ≅ᵀ a) ] runTCM (R.backward p) env ≡ Right q
    backward-ok {Γ = Γ} p k with R.replay p
    ... | Just q = q , refl
    ... | Nothing with succeeds (equations (R.unit-law Γ) , N.unit Γ) p k
    ... | q , e rewrite e = _ , refl

-- Existing clients use the zero-bound specialization.
open Budget None public hiding (module Run; module At)
module At {σ : α ⇒ β} {Γ : Context α} {Δ : Context β}
  (@0 eq : Equations σ Γ Δ) (@0 vars : N.Free σ Γ Δ) where
  open Budget.At None eq vars public hiding (module Run)
  module Run (@0 env : TCEnv) = Budget.At.Run None eq vars env FLeNone

module Immediate (@0 env : TCEnv) = Budget.Run None env FLeNone

@0 backward-ok : (env : TCEnv) (p : Γ ⊢ a ≅ᵀ b) → Guaranteed p →
  Σ[ q ∈ (Γ ⊢ b ≅ᵀ a) ] runTCM (R.backward p) env ≡ Right q
backward-ok env = Immediate.backward-ok env

@0 succeeds : (env : TCEnv) (h : World σ Γ Δ) (p : Γ ⊢ a ≅ᵀ b) → Ready h p →
  Σ[ q ∈ (Δ ⊢ substType σ b ≅ᵀ substType σ a) ] runTCM (types h p) env ≡ Right q
succeeds env = Immediate.succeeds env

@0 head-ok : (env : TCEnv) (h : World σ Γ Δ) (p : Γ ⊢ l ≅ᵀᵐ r) → Head h p →
  Σ[ q ∈ (Δ ⊢ substTerm σ r ≅ᵀᵐ substTerm σ l) ] runTCM (terms h p) env ≡ Right q
head-ok env = Immediate.head-ok env
