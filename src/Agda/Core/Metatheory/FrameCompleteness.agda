{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.Converter using (reduceTo; convertTermCheck; convertTypeTermCheck; synEqTerm)
open import Agda.Core.Metatheory.CheckerCompleteness
  using (FLeMore; fLe-step; fLe-refl; TCMOk; EventuallyOk; EventuallyOkGen; _≤F_; fLe-trans; fLe-maxL; fLe-maxR; maxFuel)
open import Agda.Core.Metatheory.EliminationCompleteness using (module Helpers)
open import Agda.Core.Metatheory.ReductionReplay using (Connected; reverse-edge)
open import Agda.Core.Metatheory.ReductionSubst using (Equations)
open import Agda.Core.Metatheory.CoreSubjectReduction using (substFrame)
open import Agda.Core.Metatheory.ConversionArguments using (Argument; arg-ok)
import Agda.Core.Metatheory.ComputedLevelType as C
import Agda.Core.Metatheory.ConversionFragment as F
import Agda.Core.Metatheory.LambdaTransport as L
import Agda.Core.Metatheory.ComputingApplication as A

module Agda.Core.Metatheory.FrameCompleteness
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β : Scope Name
  @0 Γ : Context α
  @0 u v p q : Term α
  @0 a : Type α
  @0 k l : Frame α

-- The bound is independent of which proof reduceTo returns at larger fuel.
@0 residual-ok : (rs : Singleton sig) → ReducesTo Γ u p → ReducesTo Γ v q →
  EventuallyOkGen rs (λ i → convertTermCheck {{fl = i}} Γ p q a) →
  EventuallyOk rs (λ _ → A.residual Γ u v a)
residual-ok {Γ = Γ} {u} {p} {v} {q} {a} rs h j check =
  let n , runs = Helpers.pair (Helpers.reduce-ok {rs = rs} h)
        (Helpers.pair (Helpers.reduce-ok {rs = rs} j) check)
  in n , λ i e → done i (runs i i e e)
  where
  @0 done : ∀ i → (Σ[ r ∈ ReducesTo Γ u p ]
    runTCM (reduceTo Γ u) (MkTCEnv rs i) ≡ Right (p ⟨ r ⟩)) ×
    ((Σ[ s ∈ ReducesTo Γ v q ]
    runTCM (reduceTo Γ v) (MkTCEnv rs i) ≡ Right (q ⟨ s ⟩)) ×
    TCMOk (MkTCEnv rs i) (convertTermCheck {{fl = i}} Γ p q a)) →
    TCMOk (MkTCEnv rs i) (A.residual Γ u v a)
  done i ((r , e) , (s , f) , d , g) rewrite e | f | g = _ , refl

-- Evidence concerns the evaluator alone. No checker run is required.
data Fires (Γ : Context α) (u : Term α) (k : Frame α) : Term α → Set where
  fires : ∀ {v t} → ReducesTo Γ u v →
    step Γ (sing sig) (MkState EnvNil v (k ∷ [])) ≡ Just t → Fires Γ u k (unState (singScope Γ) t)

@0 Fired : (rs : Singleton sig) → Fuel → (Γ : Context α) → Term α → Frame α → Term α → Set
Fired rs i Γ u k p = Σ[ h ∈ Connected Γ (unFrame k u) p ]
  runTCM (A.fire Γ u k) (MkTCEnv rs i) ≡ Right (p , h)

@0 fire-ok : (rs : Singleton sig) → Fires Γ u k p →
  Σ[ n ∈ Fuel ] (∀ i → n ≤F i → Fired rs i Γ u k p)
fire-ok {Γ = Γ} {u} {k} rs (fires {v} {t} r step-ok) =
  let n , h = Helpers.reduce-ok {rs = rs} r
  in n , λ i e → done i (h i i e e) step-ok
  where
  @0 done : ∀ i → (Σ[ d ∈ ReducesTo Γ u v ]
    runTCM (reduceTo Γ u) (MkTCEnv rs i) ≡ Right (v ⟨ d ⟩)) →
    step Γ (sing sig) (MkState EnvNil v (k ∷ [])) ≡ Just t →
    Fired rs i Γ u k (unState (singScope Γ) t)
  done i (d , e) st rewrite e = selected _ refl st
    where
    @0 selected : ∀ m (s : step Γ (sing sig) (MkState EnvNil v (k ∷ [])) ≡ m) →
      m ≡ Just t → Σ[ h ∈ Connected Γ (unFrame k u) (unState (singScope Γ) t) ]
        runTCM (A.select Γ u k v d m s) (MkTCEnv rs i) ≡ Right (unState (singScope Γ) t , h)
    selected (Just _) s refl = _ , refl

-- Either run suffices. Direct evidence for the remainder also keeps
-- concrete bounds reducible without unfolding the stack simulation.
data Evaluation (Γ : Context α) (u s p : Term α) : Set where
  whole : ReducesTo Γ u p → Evaluation Γ u s p
  remainder : ReducesTo Γ s p → Evaluation Γ u s p

@0 after : ∀ {s} → Connected Γ u s → Evaluation Γ u s p → ReducesTo Γ s p
after h (whole r) = L.finish (reverse-edge h) r
after _ (remainder r) = r

-- Only the result indices of fire-ok are fixed across fuel increases.
@0 frames-ok : ∀ {s t} (rs : Singleton sig) → Fires Γ u k s → Fires Γ v l t →
  Evaluation Γ (unFrame k u) s p → Evaluation Γ (unFrame l v) t q →
  EventuallyOkGen rs (λ i → convertTermCheck {{fl = i}} Γ p q a) →
  EventuallyOk rs (λ _ → A.frames Γ u v k l a)
frames-ok {Γ = Γ} {u} {k} {v} {l} {p} {q} {a} {s} {t} rs f g r w check =
  let n , left = fire-ok rs f
      m , right = fire-ok rs g
      h = fst (left n (fLe-refl n))
      j = fst (right m (fLe-refl m))
      b , rest = residual-ok rs (after h r) (after j w) check
      z = maxFuel n m
  in maxFuel z b , λ i e →
    let both = fLe-trans (fLe-maxL z b) e
    in success i (left i (fLe-trans (fLe-maxL n m) both))
      (right i (fLe-trans (fLe-maxR n m) both)) (rest i (fLe-trans (fLe-maxR z b) e))
  where
  @0 success : ∀ i → Fired rs i Γ u k s → Fired rs i Γ v l t →
    TCMOk (MkTCEnv rs i) (A.residual Γ s t a) →
    TCMOk (MkTCEnv rs i) (A.frames Γ u v k l a)
  success i (h , e) (j , d) (c , b) rewrite e | d | b = _ , refl

-- Lift completeness of type comparison to comparison of types as terms.
-- One outer call inspects the sort, and the inner comparison needs
-- positive recursive fuel even if convertTypeCheck takes its shortcut.
@0 at-sort : (Γ : Context α) (u v : Term α) (s t : Sort α) (fe fr : Fuel) →
  TCMOk (MkTCEnv (sing sig) (More {{fe}}))
    (convertTypeTermCheck {{fl = fr}} Γ u v) →
  TCMOk (MkTCEnv (sing sig) (More {{fe}}))
    (convertTermCheck {{fl = More {{fr}}}} Γ u v (El s (TSort t)))
at-sort Γ u v s t fe fr (d , h) with synEqTerm u v
... | Just (Erased refl) with s
...   | STyp _ = CRefl , refl
...   | SProp _ = CPropIrrel refl , refl
...   | SSSet _ = CRefl , refl
...   | SInf _ = CRefl , refl
...   | SPropInf _ = CPropIrrel refl , refl
...   | SSSetInf _ = CRefl , refl
at-sort Γ u v s t fe fr (d , h) | Nothing with s
... | STyp _ rewrite h = _ , refl
... | SProp _ = CPropIrrel refl , refl
... | SSSet _ rewrite h = _ , refl
... | SInf _ rewrite h = _ , refl
... | SPropInf _ = CPropIrrel refl , refl
... | SSSetInf _ rewrite h = _ , refl

@0 type-ok : ∀ {s} (rs : Singleton sig) → F.Fragment Γ (El s p) (El s q) →
  EventuallyOkGen rs (λ i → convertTermCheck {{fl = i}} Γ p q (sortType s))
type-ok {Γ = Γ} {p} {q} {s} (sing sig) proof =
  let n , h = F.complete (sing sig) proof
  in More {{More {{n}}}} , λ where
    (More {{fe}}) (More {{More {{fr}}}}) le (FLeMore lr@(FLeMore _)) →
      let e = fLe-trans (fLe-step n) (fLe-trans (fLe-step (More {{n}})) le)
          r = fLe-trans (fLe-step n) lr
      in at-sort Γ p q (sucSort s) s fe (More {{fr}})
        (F.term-from-type Γ p q s _ fr (h _ _ e r))

data Computes (Γ : Context α) (u v : Term α) (k l : Frame α) : Type α → Set where
  runs : ∀ {s t p q a} → Fires Γ u k s → Fires Γ v l t →
    Evaluation Γ (unFrame k u) s p → Evaluation Γ (unFrame l v) t q →
    Argument Γ p q a → Computes Γ u v k l a

  level-runs : ∀ {s t p q a} → Fires Γ u k s → Fires Γ v l t →
    Evaluation Γ (unFrame k u) s p → Evaluation Γ (unFrame l v) t q →
    C.LevelAt Γ a → Argument Γ p q levelType → Computes Γ u v k l a

  type-runs : ∀ {s t p q j} → Fires Γ u k s → Fires Γ v l t →
    Evaluation Γ (unFrame k u) s p → Evaluation Γ (unFrame l v) t q →
    F.Fragment Γ (El j p) (El j q) → Computes Γ u v k l (sortType j)

@0 complete : (rs : Singleton sig) → Computes Γ u v k l a →
  EventuallyOk rs (λ _ → A.frames Γ u v k l a)
complete {Γ = Γ} rs (runs f g p q arg) = frames-ok rs f g p q (arg-ok rs Γ arg)

complete rs (level-runs f g p q h arg) = frames-ok rs f g p q (C.complete rs h arg)
complete rs (type-runs f g p q proof) = frames-ok rs f g p q (type-ok rs proof)

@0 fallback : ∀ {B : Set} {rs : Singleton sig} (m : TCM B) {n : TCM B} →
  EventuallyOk rs (λ _ → n) → EventuallyOk rs (λ _ → tryTCM m n)
fallback {rs = rs} m {n} (b , run) = b , λ i e → choose i (run i e)
  where
  @0 choose : ∀ i → TCMOk (MkTCEnv rs i) n → TCMOk (MkTCEnv rs i) (tryTCM m n)
  choose i ok with runTCM m (MkTCEnv rs i)
  ... | Left _ = ok
  ... | Right v = v , refl

-- Match the public search at its original dependent index. No premise
-- asks for successful neutral replay or shared-function recognition.
module At {@0 σ : α ⇒ β} {@0 Γ Δ} (@0 eq : Equations σ Γ Δ) where
  @0 Supported : ∀ {u v a} → Γ ⊢ u ~ v ∶ a → Set
  Supported {TApp f u} {TApp g v} {a} (CNApp _ _ _) =
    Computes Δ (substTerm σ f) (substTerm σ g)
      (FApp (substTerm σ u)) (FApp (substTerm σ v)) (substType σ a)
  Supported {TProj u f} {TProj v _} {a} (CNProj _ _ _) =
    Computes Δ (substTerm σ u) (substTerm σ v) (FProj f) (FProj f) (substType σ a)
  Supported {TCase _ _ u _ _} {TCase _ _ v _ _} {a}
    (CNCase {x = x} {y} d r s bs bp m n _ _ _ _) =
    Computes Δ (substTerm σ u) (substTerm σ v)
      (substFrame σ (FCase {x = x} d r bs m)) (substFrame σ (FCase {x = y} d s bp n)) (substType σ a)
  Supported _ = ⊥

  @0 recover-ok : ∀ {u v a} → (rs : Singleton sig) (n : Γ ⊢ u ~ v ∶ a) → Supported n →
    EventuallyOk rs (λ _ → A.recover eq n)
  recover-ok {TApp f u} {TApp g v} {a} rs n@(CNApp _ _ p) h =
    let shared = A.apply-both {σ = σ} (A.transport-arg eq p) f g (substType σ a)
        last = A.frames Δ (substTerm σ f) (substTerm σ g)
          (FApp (substTerm σ u)) (FApp (substTerm σ v)) (substType σ a)
    in fallback {rs = rs} (A.rigid eq n) {tryTCM shared last}
      (fallback {rs = rs} shared {last} (complete rs h))
  recover-ok {TProj u f} {TProj v _} {a} rs n@(CNProj _ _ _) h =
    fallback {rs = rs} (A.rigid eq n)
      {A.frames Δ (substTerm σ u) (substTerm σ v) (FProj f) (FProj f) (substType σ a)} (complete rs h)
  recover-ok {TCase _ _ u _ _} {TCase _ _ v _ _} {a} rs
    n@(CNCase {x = x} {y} d r s bs bp m b _ _ _ _) h =
    fallback {rs = rs} (A.rigid eq n)
      {A.frames Δ (substTerm σ u) (substTerm σ v)
        (substFrame σ (FCase {x = x} d r bs m)) (substFrame σ (FCase {x = y} d s bp b)) (substType σ a)}
      (complete rs h)
  recover-ok rs (CNVar _) ()
  recover-ok rs (CNDef _) ()
