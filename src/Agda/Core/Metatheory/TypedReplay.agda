{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude hiding (σ)
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Typing
open import Agda.Core.Checkers.Converter using (synEqType; synEqTerm)
open import Agda.Core.Reduce using (ReducesTo)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (ReducesTo-det)
open import Agda.Core.Metatheory.CoreSubjectReduction using (ReducesTo-refl-Pi)
open import Agda.Core.TCM.Instances
open import Agda.Core.Metatheory.CoreSyntaxAlgebra
open import Agda.Core.Metatheory.ConversionConfluence using (convSort-sym)
open import Agda.Core.Metatheory.ReductionSubst using (Equations; equations)
import Agda.Core.Metatheory.NeutralImages as N
import Agda.Core.Metatheory.ReverseDomain as R
import Agda.Core.Metatheory.ReplaySuccess as S

module Agda.Core.Metatheory.TypedReplay
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β : Scope Name
  @0 Γ : Context α
  @0 Δ : Context β
  @0 σ : α ⇒ β
  @0 u v : Term α
  @0 a b : Type α

-- Inspect only the application and product nodes used by replay.
-- A cast at an application prefix can hide the actual lookup type.
private
  -- inferAppF inserts a reduction cast even when the head is already
  -- a product. Determinism proves equality without comparing Pi syntax.
  @0 exact : Γ ⊢ a ≅ᵀ b → Maybe (a ≡ b)
  exact CTypeRefl = Just refl
  exact (CType CSortRefl CTRefl) = Just refl
  exact {a = El s (TPi _ _ _ _)} (CType CSortRefl (CTRedL r CTRefl)) =
    Just (cong (El s) (ReducesTo-det ReducesTo-refl-Pi r))
  exact {a = a} {b} _ with synEqType a b
  ... | Just (Erased e) = Just e
  ... | Nothing = Nothing

  -- Compute the condition and a partial recognizer together so the
  -- remaining typing rules need just one default clause.
  record Test : Set₁ where
    constructor test
    field
      @0 condition : Set
      @0 witness : Maybe condition
  open Test

  @0 both : Test → Test → Test
  both (test A p) (test B q) = test (A × B) (do
    l ← p
    r ← q
    Just (l , r))

  @0 check : Γ ⊢ u ∶ a → Test
  check (TyConv {a = a} {b = b} d p) = both (test (a ≡ b) (exact p)) (check d)
  check (TyApp f p) = both (check f) (check p)
  check (TyPi _ _ d e) = both (check d) (check e)
  check _ = test ⊤ (Just tt)

@0 Direct : Γ ⊢ u ∶ a → Set
Direct d = condition (check d)

@0 inspect : (d : Γ ⊢ u ∶ a) → Maybe (Direct d)
inspect d = witness (check d)

-- The comparison side has no destination types, lookup equations or
-- precomputed instantiations. Level introductions force their own type.
private
  yes-test no-test : Test
  yes-test = test ⊤ (Just tt)
  no-test = test ⊥ Nothing

  @0 intro : Term α → Test
  intro TLZero = yes-test
  intro (TLSuc _) = yes-test
  intro (TLMax _ _) = yes-test
  intro _ = no-test

  @0 arithmetic : ∀ {i} (p : Γ ⊢ u +[ i ]≤ˡ v) → Maybe (S.Arithmetic p)
  arithmetic LLRefl = Just tt
  arithmetic LLZero = Just tt
  arithmetic (LLSucL p) = arithmetic p
  arithmetic (LLSucR p) = arithmetic p
  arithmetic (LLSucBoth p) = arithmetic p
  arithmetic (LLMaxL p q) = witness (both (test _ (arithmetic p)) (test _ (arithmetic q)))
  arithmetic (LLMaxR1 p) = arithmetic p
  arithmetic (LLMaxR2 p) = arithmetic p
  arithmetic (LLRedL _ p) = arithmetic p
  arithmetic (LLRedR _ p) = arithmetic p
  arithmetic (LLNeu _) = Nothing

  @0 pair : ∀ {i j} → Γ ⊢ u +[ i ]≤ˡ v → Γ ⊢ v +[ j ]≤ˡ u → Test
  pair p q = both (test (S.Arithmetic p) (arithmetic p)) (test (S.Arithmetic q) (arithmetic q))

  @0 sorts : ∀ {s t} (p : Γ ⊢ s ≅ˢ t) → Maybe (S.SortFit p)
  sorts (CSortTyp p q) = witness (pair p q)
  sorts (CSortProp p q) = witness (pair p q)
  sorts (CSortSSet p q) = witness (pair p q)
  sorts CSortRefl = Just tt
  sorts (CSortInf _ _ _) = Just tt
  sorts (CSortPropInf _ _ _) = Just tt
  sorts (CSortSSetInf _ _ _) = Just tt

  @0 spine : Γ ⊢ u ~ v ∶ a → Test
  @0 arg : Γ ⊢ u ≅ v ∶ a → Test
  spine (CNVar _) = yes-test
  spine (CNDef _) = yes-test
  spine (CNApp n _ p) = both (spine n) (arg p)
  spine _ = no-test

  arg (CTyRed _ p) = arg p
  arg CRefl = yes-test
  arg (CRedL _ p) = arg p
  arg (CNeu n) = spine n
  arg {v = v} (CLevel p q) = both (intro v) (pair p q)
  arg _ = no-test

@0 LevelIntro : Term α → Set
LevelIntro t = condition (intro t)

@0 Spine : Γ ⊢ u ~ v ∶ a → Set
Spine n = condition (spine n)

@0 Arg : Γ ⊢ u ≅ v ∶ a → Set
Arg p = condition (arg p)

@0 variable-type : ∀ {x : NameIn α} (d : Γ ⊢ u ∶ a) → Direct d → u ≡ TVar x → lookupVar Γ x ≡ a
variable-type TyTVar _ refl = refl
variable-type (TyConv d _) (refl , i) e = variable-type d i e

@0 level-type : (v : Term α) → LevelIntro v → (d : Δ ⊢ substTerm σ v ∶ b) → Direct d → b ≡ levelType
level-type TLZero _ TyLZero _ = refl
level-type {σ = σ} v@TLZero i (TyConv d _) (refl , k) = level-type {σ = σ} v i d k
level-type (TLSuc _) _ (TyLSuc _) _ = refl
level-type {σ = σ} v@(TLSuc _) i (TyConv d _) (refl , k) = level-type {σ = σ} v i d k
level-type (TLMax _ _) _ (TyLMax _ _) _ = refl
level-type {σ = σ} v@(TLMax _ _) i (TyConv d _) (refl , k) = level-type {σ = σ} v i d k

module At {σ : α ⇒ β} {Γ : Context α} {Δ : Context β}
  (@0 eq : Equations σ Γ Δ) (@0 vars : N.Free σ Γ Δ) where
  module Spec = S.At eq vars
  private variable
    @0 l r : Term α
    @0 t : Type α
    @0 out : Type β

  @0 fits : (n : Γ ⊢ l ~ r ∶ t) → Spine n →
    (d : Δ ⊢ substTerm σ r ∶ out) → Direct d → Spec.Fits n out
  @0 accepts : (p : Γ ⊢ l ≅ r ∶ t) → Arg p →
    (d : Δ ⊢ substTerm σ r ∶ out) → Direct d → Spec.Accepts p out

  fits (CNVar {⟨ w ⟩ k} e) _ d h with N.image vars k e
  ... | ⟨ z ⟩ (j , image , _) = variable-type d h image
  fits (CNDef _) _ TyDef _ = refl
  fits n@(CNDef _) i (TyConv d _) (refl , k) = fits n i d k
  fits (CNApp n _ p) (i , j) (TyApp {k = s} {x = x} {c = c} {q = q} {b = b} f w) (h , k) =
    ⟨ x ⟩ (s , q , b , c , fits n i f h , accepts p j w k , refl)
  fits n@(CNApp _ _ _) i (TyConv d _) (refl , k) = fits n i d k
  fits (CNProj _ _ _) ()
  fits (CNCase _ _ _ _ _ _ _ _ _ _ _) ()

  accepts (CTyRed _ p) i d h = accepts p i d h
  accepts CRefl _ d h = tt
  accepts (CRedL _ p) i d h = accepts p i d h
  accepts (CNeu n) i d h = _ , fits n i d h
  accepts {r = r} (CLevel p q) (i , j) d h with level-type {σ = σ} r i d h
  ... | refl = j

-- The outer type of the right endpoint is irrelevant. Strip final
-- conversions before inverting the derivation at its introduction rule.
@0 Typed : (Γ : Context α) → Term α → Set
Typed Γ v = Σ[ t ∈ Type _ ] Σ[ d ∈ (Γ ⊢ v ∶ t) ] Direct d

data Surface {α} {Γ : Context α} {u : Term α} : ∀ {a} → Γ ⊢ u ∶ a → Set where
  direct : ∀ {a} {d : Γ ⊢ u ∶ a} → Direct d → Surface d
  cast : ∀ {a b} {d : Γ ⊢ u ∶ a} {p : Γ ⊢ a ≅ᵀ b} → Surface d → Surface (TyConv d p)

@0 strip : (d : Γ ⊢ u ∶ a) → Surface d → Typed Γ u
strip (TyConv d _) (cast i) = strip d i
strip d (direct i) = _ , d , i

private
  @0 sort-test : ∀ {s t} → Γ ⊢ s ≅ˢ t → Test
  sort-test s = test (S.SortFit (convSort-sym s)) (sorts (convSort-sym s))

  @0 fragment : Γ ⊢ a ≅ᵀ b → Test
  @0 head-test : Γ ⊢ u ≅ᵀᵐ v → Test
  fragment CTypeRefl = yes-test
  fragment (CType s p) = both (sort-test s) (head-test p)
  head-test CTRefl = yes-test
  head-test CTLevel = yes-test
  head-test (CTSort s) = sort-test s
  head-test (CTRedL _ p) = head-test p
  head-test {v = v} (CTRedR {v' = w} r p) =
    both (test (v ≡ w) (same v w r)) (head-test p)
    where
    @0 same : ∀ {α} {Γ : Context α} (v w : Term α) → ReducesTo Γ v w → Maybe (v ≡ w)
    same (TPi _ _ _ _) _ red = Just (ReducesTo-det ReducesTo-refl-Pi red)
    same v w _ with synEqTerm v w
    ... | Just (Erased e) = Just e
    ... | Nothing = Nothing
  head-test (CTPi p q) = both (fragment p) (fragment q)
  head-test (CTNeu n) = spine n
  head-test _ = no-test

@0 Fragment : Γ ⊢ a ≅ᵀ b → Set
Fragment p = condition (fragment p)

@0 Heads : Γ ⊢ u ≅ᵀᵐ v → Set
Heads p = condition (head-test p)

@0 components : ∀ {@0 x q} {c : Type (α ▸ x)} →
  Typed Γ (TPi q x b c) → Typed Γ (unType b) × Typed (Γ , x ∶ b) (unType c)
components (_ , TyConv d _ , refl , k) = components (_ , d , k)
components (_ , TyPi _ _ d e , l , r) = (_ , d , l) , (_ , e , r)

@0 ready : (h : S.World σ Γ Δ) (p : Γ ⊢ a ≅ᵀ b) → Fragment p →
  Typed Δ (unType (substType σ b)) → S.Ready h p
@0 heads : (h : S.World σ Γ Δ) (p : Γ ⊢ u ≅ᵀᵐ v) → Heads p →
  Typed Δ (substTerm σ v) → S.Head h p

ready h CTypeRefl _ _ = tt
ready h (CType s p) (i , j) d = i , heads h p j d
heads h CTRefl _ _ = tt
heads h CTLevel _ _ = tt
heads h (CTSort s) i _ = i
heads h (CTRedL _ p) i d = heads h p i d
heads h (CTRedR _ p) (refl , i) d = heads h p i d
heads (eq , vars) (CTNeu n) i (t , d , k) = t , At.fits eq vars n i d k
heads {σ = σ} {Γ = Γ} {Δ = Δ} {u = TPi _ x a _} {v = TPi _ y b@(El _ _) c@(El _ _)}
  h (CTPi p q) (i , j) typed =
  let s = singScope Γ
      f = liftBindSubst {x = x} {y = y} (idSubst s)
      g = liftBindSubst {x = y} {y = y} σ
      cancel = trans (sym (substType-comp f g (renameTopType s c)))
        (cong (substType g) (R.cancel {x = x} s c))
      dom , cod = components typed
  in ready h p i dom ,
    ready (R.Target.across {x = x} {y = y} a (substType σ b) h) q j
      (transport (λ t → Typed (Δ , y ∶ substType σ b) (unType t)) (sym cancel) cod)

@0 guaranteed : (p : Γ ⊢ a ≅ᵀ b) → Fragment p →
  Typed Γ (unType b) → S.Guaranteed p
guaranteed {Γ = Γ} {b = b} p i d =
  ready (equations (R.unit-law Γ) , N.unit Γ) p i
    (transport (λ t → Typed Γ (unType t)) (sym (substType-id (singScope Γ) b)) d)

@0 backward : ∀ {t} (p : Γ ⊢ a ≅ᵀ b) → Fragment p →
  (d : Γ ⊢ unType b ∶ t) → Surface d → (env : TCEnv) →
  Σ[ q ∈ (Γ ⊢ b ≅ᵀ a) ] runTCM (R.backward p) env ≡ Right q
backward p i d k env = S.backward-ok env p (guaranteed p i (strip d k))

@0 endpoint : Γ ⊢ u ∶ a → Maybe (Typed Γ u)
endpoint (TyConv d _) = endpoint d
endpoint d = do
  h ← inspect d
  Just (_ , d , h)

-- Prepare a reusable guarantee without running reverse conversion.
@0 prepare : ∀ {t} (p : Γ ⊢ a ≅ᵀ b) → Γ ⊢ unType b ∶ t → Maybe (S.Guaranteed p)
prepare p d = do
  i ← witness (fragment p)
  h ← endpoint d
  Just (guaranteed p i h)
