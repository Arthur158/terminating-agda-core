{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Metatheory.LevelTermination
  using (Kind; lvl; arrow; Local; nil; push; Lookup; here; there; Program; Ground; global; constant; LocalTerm; base; up;
         maximum; ann; ref; var; lam; app; let-in; module Model; module Slice)
open import Agda.Core.Metatheory.ErasureCorrectness using (EvalC; EvCLZero; EvCLSuc; EvCLMax)
open import Agda.Core.Metatheory.ConversionSubst using (evalC-reduces)
import Agda.Core.Metatheory.NumericLevels as N
import Agda.Core.Metatheory.FrameCompleteness as FC
import Agda.Core.Metatheory.ComputingApplication as A
open import Agda.Core.Metatheory.ReductionSubst using (Equations)
open import Agda.Core.Metatheory.CheckerCompleteness using (EventuallyOk; EventuallyOkGen)
open import Agda.Core.Checkers.Converter using (convertTermCheck)

module Agda.Core.Metatheory.TypedLevelEvaluation
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 a : Type α
  @0 t : Term α
  @0 u v : Term mempty

-- Restrict the computational part of the proof to local level programs.
-- Only function structure matters here. Check that every cast and
-- dependent instantiation respects that structure.
@0 shape : Type α → Kind
shape (El _ (TPi _ _ a b)) = arrow (shape a) (shape b)
shape _ = lvl

@0 context : Context α → Local α
context CtxEmpty = nil
context (CtxExtend Γ x a) = push (context Γ) (shape a)
context (CtxLet Γ x _ a) = push (context Γ) (shape a)

@0 agree : (A B : Kind) → Maybe (A ≡ B)
agree lvl lvl = Just refl
agree (arrow a b) (arrow c d) = do
  refl ← agree a c
  refl ← agree b d
  Just refl
agree _ _ = Nothing

opaque
  unfolding ScopeThings
  @0 local-kind : (g : Local α) (x : NameIn α) → Σ[ A ∈ Kind ] Lookup g x A
  local-kind nil (⟨ _ ⟩ (_ ⟨ () ⟩))
  local-kind (push _ _) (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) = _ , here
  local-kind (push g _) (⟨ w ⟩ (Suc i ⟨ IsSuc k ⟩)) =
    let A , h = local-kind g (⟨ w ⟩ (i ⟨ k ⟩)) in A , there h

no-global : NameIn defScope → Set
no-global _ = ⊥

-- Keep body recognition independent of the proof carried by a reference.
module Indexed (selected : NameIn defScope → Kind → Set)
  (@0 choose : ∀ f K → Maybe (selected f K)) where
  @0 move : ∀ {g : Local α} {t A} (B : Kind) → Program selected g t A → Maybe (Program selected g t B)
  move {A = A} B p = do
    refl ← agree A B
    Just p

  @0 derive : Γ ⊢ t ∶ a → Maybe (Program selected (context Γ) t (shape a))
  derive {Γ = Γ} {a = a} (TyTVar {x}) =
    let A , h = local-kind (context Γ) x in move (shape a) (var h)
  derive {a = a} (TyDef {f}) = global <$> choose f (shape a)
  derive TyLZero = Just base
  derive (TyLSuc p) = up <$> derive p
  derive (TyLMax p q) = maximum <$> derive p <*> derive q
  derive (TyAnn _ _ p) = ann <$> derive p
  derive (TyLam p) = lam <$> derive p
  derive {a = a} (TyApp p q) = do
    h ← derive p
    j ← derive q
    move (shape a) (app h j)
  derive {a = a} (TyLet p q) = do
    h ← derive p
    j ← derive q
    move (shape a) (let-in h j)
  derive {a = a} (TyConv p _) = derive p >>= move (shape a)
  derive _ = Nothing

module Recognize (selected : NameIn defScope → Set)
  (@0 choose : ∀ f → Maybe (selected f)) where
  private
    @0 ground : ∀ f K → Maybe (Ground selected f K)
    -- Reject an unavailable global even if its type is still abstract.
    ground f K = do
      v ← choose f
      refl ← agree lvl K
      Just (constant v)
  open Indexed (Ground selected) ground public

open Recognize no-global (λ _ → Nothing) public

-- Numeric evidence keeps the entire tree of successors and maxima.
-- EvalC additionally lets the arrow interpretation perform beta steps.
data Canonical : Term mempty → Set where
  zero-answer : Canonical TLZero
  next-answer : N.Numeric CtxEmpty u → Canonical (TLSuc u)
  max-answer : N.Numeric CtxEmpty u → N.Numeric CtxEmpty v → Canonical (TLMax u v)

record Value (u : Term mempty) : Set where
  constructor value-of
  field
    @0 answer : Term mempty
    @0 run : EvalC u answer
    @0 form : Canonical answer

  @0 number : N.Numeric CtxEmpty u
  number with answer | run | form
  ... | _ | p | zero-answer = N.base (evalC-reduces p)
  ... | _ | p | next-answer a = N.rise (evalC-reduces p) a
  ... | _ | p | max-answer a b = N.join (evalC-reduces p) a b

@0 back : (∀ {w} → EvalC u w → EvalC v w) → Value u → Value v
back h (value-of w p c) = value-of w (h p) c

private
  @0 initial : Value TLZero
  initial = value-of _ EvCLZero zero-answer
  @0 rise : Value u → Value (TLSuc u)
  rise p = value-of _ EvCLSuc (next-answer (Value.number p))
  @0 merge : Value u → Value v → Value (TLMax u v)
  merge p q = value-of _ EvCLMax (max-answer (Value.number p) (Value.number q))

module Numeric = Model Value back initial rise merge
private module @0 Run = Numeric.Interpret no-global (λ _ → ⊤) (λ _ ())
private module @0 LocalOnly = Slice no-global (λ _ ())

@0 Accept : {X : Set} → Maybe X → Set
Accept Nothing = ⊥
Accept (Just _) = ⊤

@0 Supported : Γ ⊢ t ∶ a → Set
Supported d = Accept (derive d)

@0 extract : (d : Γ ⊢ t ∶ a) → Supported d → LocalTerm no-global (context Γ) t (shape a)
extract d h with derive d | h
... | Just p | _ = p
... | Nothing | ()

private
  @0 closed : ∀ {A} → LocalTerm no-global nil u A → Numeric.Red A u
  closed p = Run.closed p (LocalOnly.trivial p)

@0 interpret : ∀ {a : Type mempty} (d : CtxEmpty ⊢ u ∶ a) → Supported d → Numeric.Red (shape a) u
interpret d h = closed (extract d h)

@0 numeric : (d : CtxEmpty ⊢ u ∶ levelType) → Supported d → N.Numeric CtxEmpty u
numeric d h = Value.number (interpret d h)

@0 compare-height : (i j : Index) → Either (i ≡ j) (i ≡ j → ⊥)
compare-height Zero Zero = Left refl
compare-height Zero (Suc _) = Right λ ()
compare-height (Suc _) Zero = Right λ ()
compare-height (Suc i) (Suc j) with compare-height i j
... | Left refl = Left refl
... | Right neq = Right λ where refl → neq refl

@0 decide : (rs : Singleton sig) (d : CtxEmpty ⊢ u ∶ levelType) (e : CtxEmpty ⊢ v ∶ levelType) →
  Supported d → Supported e →
  Either (EventuallyOkGen rs (λ i → convertTermCheck {{fl = i}} CtxEmpty u v levelType))
    (CtxEmpty ⊢ u ≅ v ∶ levelType → ⊥)
decide rs d e h k with numeric d h | numeric e k
... | l | r with compare-height (N.height l) (N.height r)
...   | Left eq = Left (N.complete rs l r eq)
...   | Right neq = Right λ cv → neq (N.conversion-sound cv l r)

-- Nothing means the typing derivation is outside this fragment.
-- Only the negative branch of the inner decision refutes conversion.
@0 classify : (rs : Singleton sig) → CtxEmpty ⊢ u ∶ levelType → CtxEmpty ⊢ v ∶ levelType →
  Maybe (Either (EventuallyOkGen rs (λ i → convertTermCheck {{fl = i}} CtxEmpty u v levelType))
    (CtxEmpty ⊢ u ≅ v ∶ levelType → ⊥))
classify rs d e = decide rs d e <$> permit (derive d) <*> permit (derive e)
  where
  @0 permit : ∀ {X : Set} (r : Maybe X) → Maybe (Accept r)
  permit Nothing = Nothing
  permit (Just _) = Just tt

private
  @0 fires : ∀ {f u} → LocalTerm no-global nil (TApp f u) lvl →
    Σ[ s ∈ Term mempty ] FC.Fires CtxEmpty f (FApp u) s
  fires (app p q) with closed p
  ... | ⟨ x ⟩ (b , r , _) = _ , FC.fires (evalC-reduces r) refl

@0 frames : ∀ {f g} (d : CtxEmpty ⊢ TApp f u ∶ levelType) (e : CtxEmpty ⊢ TApp g v ∶ levelType) →
  Supported d → Supported e →
  Either (FC.Computes CtxEmpty f g (FApp u) (FApp v) levelType)
    (CtxEmpty ⊢ TApp f u ≅ TApp g v ∶ levelType → ⊥)
frames d e h k with interpret d h | interpret e k
... | lp | rq′ with Value.number lp | Value.number rq′
...   | l | r with compare-height (N.height l) (N.height r)
...   | Right neq = Right λ cv → neq (N.conversion-sound cv l r)
...   | Left same =
  let rp = evalC-reduces (Value.run lp)
      rq = evalC-reduces (Value.run rq′)
      a , i = N.reduce-height l rp
      b , j = N.reduce-height r rq
  in Left (FC.runs (snd (fires (extract d h))) (snd (fires (extract e k)))
    (FC.whole rp) (FC.whole rq) (N.compare-levels a b (trans (sym i) (trans same j))))

-- A closed image of a neutral application can be handled without
-- assuming either function exposure, either run, or a level inequality.
module At {@0 σ : α ⇒ mempty} {@0 Γ} (@0 eq : Equations σ Γ CtxEmpty) where
  @0 recover : ∀ {f g x y a} (rs : Singleton sig) (n : Γ ⊢ TApp f x ~ TApp g y ∶ a) →
    substType σ a ≡ levelType →
    (d : CtxEmpty ⊢ substTerm σ (TApp f x) ∶ levelType) →
    (e : CtxEmpty ⊢ substTerm σ (TApp g y) ∶ levelType) →
    Supported d → Supported e →
    Either (EventuallyOk rs (λ _ → A.recover eq n))
      (CtxEmpty ⊢ substTerm σ (TApp f x) ≅ substTerm σ (TApp g y) ∶ substType σ a → ⊥)
  recover {f} {g} {x} {y} rs n@(CNApp _ _ _) same d e h k with frames d e h k
  ... | Left p = Left (FC.At.recover-ok eq rs n (transport
    (FC.Computes CtxEmpty (substTerm σ f) (substTerm σ g)
      (FApp (substTerm σ x)) (FApp (substTerm σ y))) (sym same) p))
  ... | Right bad = Right λ cv → bad (transport
    (λ t → CtxEmpty ⊢ substTerm σ (TApp f x) ≅ substTerm σ (TApp g y) ∶ t) same cv)
