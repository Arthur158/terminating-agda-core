{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Metatheory.CoreSyntaxAlgebra
open import Agda.Core.Metatheory.ErasedCorrectness using
  (coerce-subRefl; coerce-subBindKeep-id; coerce-subExtScopeKeep-id)
open import Agda.Core.Metatheory.CoreSubjectReduction using
  (substStack; substTerm-unStack; reduceState-unwind; list-append-nil)
open import Agda.Core.Metatheory.ConversionSubst using
  (substStack-weaken-drop-cons; substStack-weaken-drop-gen)
open import Agda.Core.Metatheory.ReductionSubst using (Equations; singIrrel; MkStateSubst; ESRNil)
open import Agda.Core.Metatheory.ResumedConversion using
  (Path; next; done; prepend; suffix; prefix)
open import Agda.Core.Metatheory.ClosureReplay using (restore; flatten)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (sing-eq)
import Agda.Core.Metatheory.ResumedConversion as R

module Agda.Core.Metatheory.StackReplay
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 α β : Scope Name
  @0 rγ : RScope Name
  @0 Γ : Context α
  @0 s t : State α
  @0 r : Singleton sig

-- The extra frames are scoped at the current machine environment.
-- Read them back into the outer context before comparing them.
@0 put : (s : State α) → Stack (fullScope s) → State α
put (MkState e u st) k = MkState e u (st ++ k)

@0 outside : Singleton α → (s : State α) → Stack (fullScope s) → Stack α
outside a s = substStack (envToSubst a (env s))

@0 append-wk : (p : α ⊆ β) (s k : Stack α) →
  weakenStack p (s ++ k) ≡ weakenStack p s ++ weakenStack p k
append-wk p [] k = refl
append-wk p (f ∷ s) k = cong (weakenFrame p f ∷_) (append-wk p s k)

private
 module Fields (a : Singleton α) where
  opaque
   unfolding ScopeThings RScope extScope extendEnvironmentAux
   @0 substStack-weaken-ext-gen :
       ∀ {@0 α₁ α₂} (r : Singleton rγ) (vs : TermS α₂ rγ) (e : Environment α α₂) (p : α₁ ⊆ α₂) (s : Stack α₁)
     → substStack (envToSubst a (extendEnvironmentAux r vs e)) (weakenStack (subExtScope r p) s)
       ≡ substStack (envToSubst a e) (weakenStack p s)
   substStack-weaken-ext-gen ([] ⟨ refl ⟩) TSNil _ _ _ = refl
   substStack-weaken-ext-gen ((Erased y ∷ r') ⟨ refl ⟩) (TSCons v vs) e p s =
     trans (substStack-weaken-ext-gen (r' ⟨ refl ⟩) (weakenTermS (subBindDrop {y = y} subRefl) vs) (e , y ↦ v) (subBindDrop {y = y} p) s)
           (substStack-weaken-drop-gen {y = y} p (envToSubst a e) (substTerm (envToSubst a e) v) s)

   @0 substStack-weaken-ext :
       (r : Singleton rγ) (vs : TermS β rγ) (e : Environment α β) (s : Stack β)
     → substStack (envToSubst a (extendEnvironmentAux r vs e)) (weakenStack (subExtScope r subRefl) s)
       ≡ substStack (envToSubst a e) s
   substStack-weaken-ext r vs e s =
     trans (substStack-weaken-ext-gen r vs e subRefl s) (cong (substStack (envToSubst a e)) (wkId s))
     where
       @0 wkFrameId : ∀ {@0 α'} (f : Frame α') → weakenFrame subRefl f ≡ f
       wkFrameId (FApp u) = cong FApp (weakenTerm-id u)
       wkFrameId (FProj _) = refl
       wkFrameId (FCase {x = x} d r' bs m) =
         cong₂ (FCase d r') (weakenBranches-id-gen coerce-subRefl bs)
           (weakenType-id-gen (coerce-subBindKeep-id (coerce-subExtScopeKeep-id r' coerce-subRefl)) m)
       @0 wkId : ∀ {@0 α'} (st : Stack α') → weakenStack subRefl st ≡ st
       wkId [] = refl
       wkId (f ∷ fs) = cong₂ _∷_ (wkFrameId f) (wkId fs)

opaque
  unfolding extendEnvironment
  @0 fields : (Γ : Context α) (r : Singleton rγ) (vs : TermS β rγ) (e : Environment α β) (k : Stack β) →
    substStack (envToSubst (singScope Γ) (extendEnvironment vs e)) (weakenStack (subExtScope r subRefl) k) ≡
    substStack (envToSubst (singScope Γ) e) k
  fields Γ r vs e k with singIrrel (singTermS vs) r
  ... | refl = Fields.substStack-weaken-ext (singScope Γ) _ vs e k

@0 advance : (Γ : Context α) (s : State α) {t : State α} (k : Stack (fullScope s)) →
  step Γ (sing sig) s ≡ Just t →
  Σ[ l ∈ Stack (fullScope t) ] (step Γ (sing sig) (put s k) ≡ Just (put t l)) ×
    (outside (singScope Γ) t l ≡ outside (singScope Γ) s k)
advance Γ (MkState e (TVar (⟨ x ⟩ p)) s) k h with lookupEnvironment e p
... | Left q with lookupLet Γ q
...   | Nothing with h
...     | ()
advance Γ (MkState e (TVar _) s) k refl | Left q | Just u = k , refl , refl
advance Γ (MkState e (TVar _) s) k refl | Right u = k , refl , refl
advance Γ (MkState e (TApp _ _) s) k refl = k , refl , refl
advance Γ (MkState e (TProj _ _) s) k refl = k , refl , refl
advance Γ (MkState e (TCase _ _ _ _ _) s) k refl = k , refl , refl
advance Γ (MkState e (TAnn _ _) s) k refl = k , refl , refl
advance Γ (MkState e (TLam _ _) []) k ()
advance Γ (MkState e (TLam x v) (FApp w ∷ s)) k refl =
  weakenStack (subBindDrop subRefl) k ,
  cong (λ t → Just (MkState (e , x ↦ w) v t)) (append-wk (subBindDrop subRefl) s k) ,
  substStack-weaken-drop-cons (envToSubst (singScope Γ) e) (substTerm (envToSubst (singScope Γ) e) w) k
advance Γ (MkState e (TLam _ _) (FProj _ ∷ _)) k ()
advance Γ (MkState e (TLam _ _) (FCase _ _ _ _ ∷ _)) k ()
advance Γ (MkState e (TLet x v w) s) k refl =
  weakenStack (subBindDrop subRefl) k ,
  cong (λ t → Just (MkState (e , x ↦ v) w t)) (append-wk (subBindDrop subRefl) s k) ,
  substStack-weaken-drop-cons (envToSubst (singScope Γ) e) (substTerm (envToSubst (singScope Γ) e) v) k
advance Γ (MkState e (TDef f) s) k h with getBody sig f
... | Nothing with h
...   | ()
advance Γ (MkState e (TDef f) s) k refl | Just _ = k , refl , refl
advance Γ (MkState e (TDataCon {d = d} c vs) (FCase d' r bs m ∷ s)) k h
      with decNamesIn d d'
... | False ⟨ _ ⟩ with h
...   | ()
advance Γ (MkState e (TDataCon c vs) (FCase _ r bs m ∷ s)) k h | True ⟨ refl ⟩
      with lookupBranch bs c
... | Nothing with h
...   | ()
advance Γ (MkState e (TDataCon c vs) (FCase _ r bs m ∷ s)) k refl
  | True ⟨ refl ⟩ | Just (rc , v) =
  weakenStack (subExtScope rc subRefl) k ,
  cong (λ t → Just (MkState (extendEnvironment vs e) v t)) (append-wk (subExtScope rc subRefl) s k) ,
  fields Γ rc vs e k
advance Γ (MkState e (TRecCon rn args) (FProj {rn = sn} f ∷ s)) k h with decNamesIn rn sn
... | False ⟨ _ ⟩ with h
...   | ()
advance Γ (MkState e (TRecCon rn args) (FProj f ∷ s)) k refl | True ⟨ refl ⟩ = k , refl , refl
advance Γ (MkState _ (TDataCon _ _) []) k ()
advance Γ (MkState _ (TDataCon _ _) (FApp _ ∷ _)) k ()
advance Γ (MkState _ (TDataCon _ _) (FProj _ ∷ _)) k ()
advance Γ (MkState _ (TRecCon _ _) []) k ()
advance Γ (MkState _ (TRecCon _ _) (FApp _ ∷ _)) k ()
advance Γ (MkState _ (TRecCon _ _) (FCase _ _ _ _ ∷ _)) k ()
advance Γ (MkState _ (TData _ _ _) _) k ()
advance Γ (MkState _ (TRec _ _) _) k ()
advance Γ (MkState _ (TPi _ _ _ _) _) k ()
advance Γ (MkState _ (TSort _) _) k ()
advance Γ (MkState _ (TLevel) _) k ()
advance Γ (MkState _ (TLZero) _) k ()
advance Γ (MkState _ (TLSuc _) _) k ()
advance Γ (MkState _ (TLMax _ _) _) k ()
advance Γ (MkState _ (TPrimTy _) _) k ()
advance Γ (MkState _ (TLit _) _) k ()

@0 extend-path : Path Γ (sing sig) s t → (k : Stack (fullScope s)) →
  Σ[ l ∈ Stack (fullScope t) ] Path Γ (sing sig) (put s k) (put t l) ×
    (outside (singScope Γ) t l ≡ outside (singScope Γ) s k)
extend-path done k = k , done , refl
extend-path {Γ = Γ} {s = s} (next p ps) k =
  let j , q , a = advance Γ s k p
      l , path , b = extend-path ps j
  in l , next q path , trans b a

@0 append-path : ∀ {z} → Path Γ r s t → Path Γ r t z → Path Γ r s z
append-path done q = q
append-path (next p ps) q = next p (append-path ps q)

@0 peel : ∀ (u : Term α) (k rest : Stack α) {Γ : Context α} {r : Singleton sig} →
  Path Γ r (MkState EnvNil (unStack k u) rest) (MkState EnvNil u (k ++ rest))
peel u [] rest = done
peel u (FApp x ∷ k) rest = append-path (peel (TApp u x) k rest) (next refl done)
peel u (FProj f ∷ k) rest = append-path (peel (TProj u f) k rest) (next refl done)
peel u (FCase d a b m ∷ k) rest = append-path (peel (TCase d a u b m) k rest) (next refl done)

@0 enter : ∀ (u : Term α) (k : Stack α) {Γ : Context α} {r : Singleton sig} →
  Path Γ r (makeState (unStack k u)) (MkState EnvNil u k)
enter u k {Γ} {r} = transport (λ l → Path Γ r (makeState (unStack k u)) (MkState EnvNil u l))
  (list-append-nil k) (peel u k [])

@0 append-read : (st k : Stack α) (u : Term α) →
  unStack (st ++ k) u ≡ unStack k (unStack st u)
append-read [] k u = refl
append-read (f ∷ st) k u = append-read st k (unFrame f u)

@0 read : (a : Singleton α) (s : State α) (k : Stack (fullScope s)) →
  unState a (put s k) ≡ unStack (outside a s k) (unState a s)
read a (MkState e u st) k = trans (cong (substTerm (envToSubst a e)) (append-read st k u))
  (substTerm-unStack (envToSubst a e) k (unStack st u))

@0 original : (a : Singleton α) (k : Stack α) (v : Term α) →
  unStack (substStack (idSubst a) k) v ≡ unStack k v
original a k v = trans (cong (unStack (substStack (idSubst a) k)) (sym (substTerm-id a v)))
  (trans (sym (substTerm-unStack (idSubst a) k v)) (substTerm-id a (unStack k v)))

-- No frame has to be present in the source. It may mention arbitrary
-- variables in the destination and contain its own dependent branches.
@0 place : ∀ {Γ : Context α} {u v t} →
  Path Γ (sing sig) (makeState u) t → unState (singScope Γ) t ≡ v →
  (k : Stack α) → Σ[ z ∈ State α ]
    Path Γ (sing sig) (makeState (unStack k u)) z × (unState (singScope Γ) z ≡ unStack k v)
place {Γ = Γ} {u} {v} {t} path a k =
  let l , q , b = extend-path path k
      r = singScope Γ
  in put t l , append-path (enter u k) q ,
    trans (read r t l) (trans (cong₂ unStack b a) (original r k v))

-- Both implications quantify over the result. No normalization
-- assumption is needed to compose them.
record Same (Γ : Context α) (u v : Term α) : Set where
  constructor both
  field
    @0 forward : ∀ {w} → ReducesTo Γ u w → ReducesTo Γ v w
    @0 backward : ∀ {w} → ReducesTo Γ v w → ReducesTo Γ u w
open Same public

private variable
  @0 u v z : Term α

@0 flip-same : Same Γ u v → Same Γ v u
flip-same (both f g) = both g f

@0 compose : Same Γ u v → Same Γ v z → Same Γ u z
compose (both f g) (both h j) = both (λ p → h (f p)) (λ p → g (j p))

@0 via : Path Γ (sing sig) (makeState u) t → Same Γ u (unState (singScope Γ) t)
forward (via {Γ = Γ} {u = u} {t} path) (⟨ r ⟩ q) =
  flatten (suffix (transport (λ i → Path Γ i (makeState u) t) (sing-eq (sing sig) r) path) q)
backward (via {t = t} path) h = ⟨ sing sig ⟩ (prepend path (restore {s = t} h))

@0 replay : ∀ {σ : α ⇒ β} {Γ Δ u v} → Equations σ Γ Δ → ReducesTo Γ u v →
  (k : Stack β) → Same Δ (unStack k (substTerm σ u)) (unStack k (substTerm σ v))
replay {σ = σ} {Δ = Δ} {u} e h k =
  let z , p , b = prefix e h
      t , path , a = place p b k
  in transport (Same Δ (unStack k (substTerm σ u))) a (via path)

-- A finite prefix need not end in a weak head normal form.
@0 partial : ∀ {σ : α ⇒ β} {Γ Δ u t} → Equations σ Γ Δ →
  Path Γ (sing sig) (makeState u) t → (k : Stack β) →
  Same Δ (unStack k (substTerm σ u)) (unStack k (substTerm σ (unState (singScope Γ) t)))
partial {σ = σ} {Γ} {Δ} {u} e p k =
  let z , q , h = R.simulate e p (MkStateSubst ESRNil)
      t , path , a = place q (R.readback Γ Δ h) k
  in transport (Same Δ (unStack k (substTerm σ u))) a (via path)

@0 structural : ∀ (σ : α ⇒ β) {Δ u v} → R.Chain u v →
  (k : Stack β) → Same Δ (unStack k (substTerm σ u)) (unStack k (substTerm σ v))
structural σ {Δ} {u} {v} (R.link h) k =
  let z , l , r = R.meet {Γ = Δ} {r = sing sig} EnvNil k (R.replace σ h)
  in compose (via (append-path (enter (substTerm σ u) k) l))
    (flip-same (via (append-path (enter (substTerm σ v) k) r)))
structural σ (R.flip-link h) k = flip-same (structural σ h k)
structural σ (R.via h j) k = compose (structural σ h k) (structural σ j k)

@0 nest : ∀ (σ : α ⇒ β) {Δ u v} (st : Stack α) (k : Stack β) →
  Same Δ (unStack (substStack σ st ++ k) (substTerm σ u))
         (unStack (substStack σ st ++ k) (substTerm σ v)) →
  Same Δ (unStack k (substTerm σ (unStack st u))) (unStack k (substTerm σ (unStack st v)))
nest σ {Δ} {u} {v} st k p =
  transport (λ x → Same Δ x (unStack k (substTerm σ (unStack st v)))) (shift u)
    (transport (Same Δ _) (shift v) p)
  where
  @0 shift : (t : Term _) → unStack (substStack σ st ++ k) (substTerm σ t) ≡
    unStack k (substTerm σ (unStack st t))
  shift t = trans (append-read (substStack σ st) k (substTerm σ t))
    (cong (unStack k) (sym (substTerm-unStack σ st t)))

-- No substitution or closedness assumption is needed to reuse an
-- existing reduction under additional frames in the same context.
opaque
  @0 direct : ∀ {Γ : Context α} {u v} → ReducesTo Γ u v → (k : Stack α) → Same Γ (unStack k u) (unStack k v)
  direct {Γ = Γ} {u} (⟨ r ⟩ (f ⟨ h ⟩)) k =
    let z , p , _ , b = R.trace f h
        q = transport (λ i → Path Γ i (makeState u) z) (sing-eq r (sing sig)) p
        t , path , a = place q b k
    in transport (Same Γ (unStack k u)) a (via path)
