{-# OPTIONS --erasure #-}

-- Attach a certificate to the exact output of the ordinary checker.
-- The input derivation supplies the premises. Its final conversions may
-- differ from those selected by the algorithm.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.Converter using (convertType)
open import Agda.Core.Checkers.TypeCheck
open import Agda.Core.Metatheory.CheckerCompleteness using (BidirComplete; BidirCompleteS; synthesis)
import Agda.Core.Metatheory.IntrinsicDepth as H

module Agda.Core.Metatheory.CheckerTransfer
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u : Term α
  @0 a b : Type α

-- One inference rule and at most one final coercion per syntax node.
@0 twice : Nat → Nat
twice zero = zero
twice (suc n) = suc (suc (twice n))

private
  @0 up : ∀ {i j} → H.Fits i j → H.Fits i (suc j)
  up H.start = H.start
  up (H.next p) = H.next (up p)

  @0 widen : ∀ n → H.Fits n (twice n)
  widen zero = H.start
  widen (suc n) = H.next (up (widen n))

@0 ann-eq : ∀ {Γ : Context α} {u a} (b : Type α) (env : TCEnv)
  (l : Either TCError (Γ ⊢ annotationLevel (typeSort a) ∶ levelType))
  (w : Either TCError (Γ ⊢ unType a ∶ sortType (typeSort a)))
  (d : Either TCError (Γ ⊢ u ∶ a)) →
  either Left (λ dl → either Left (λ wf → either Left
    (λ t → runTCM (checkCoerce Γ (TAnn u a) (a , t) b) env)
    (TyAnn dl wf <$> d)) w) l ≡
  either Left (λ r → runTCM (checkCoerce Γ (TAnn u a) r b) env)
    (either Left (λ dl → either Left (λ wf → (_,_) a <$> (TyAnn dl wf <$> d)) w) l)
ann-eq _ _ (Left _) _ _ = refl
ann-eq _ _ (Right _) (Left _) _ = refl
ann-eq _ _ (Right _) (Right _) (Left _) = refl
ann-eq _ _ (Right _) (Right _) (Right _) = refl

@0 bind-ok : ∀ {A B P : Set} (x : Either TCError A) {f : A → Either TCError B} {y}
  → either Left f x ≡ Right y → ((a : A) → x ≡ Right a → f a ≡ Right y → P) → P
bind-ok (Right a) eq k = k a refl eq

@0 map-ok : ∀ {A B P : Set} (x : Either TCError A) (f : A → B) {y}
  → (f <$> x) ≡ Right y → ((a : A) → x ≡ Right a → f a ≡ y → P) → P
map-ok (Right a) f refl k = k a refl refl

private
  -- In this fragment checking is synthesis followed by a single cast.
  @0 factor : ∀ {Γ : Context α} {u a} → (fl : Fuel) (env : TCEnv) (d : Γ ⊢ u ∶ a) (b : Type α) → BidirComplete d →
    runTCM (checkTypeF {{fl = More {{fl}}}} Γ u b) env ≡
    runTCM (inferTypeF {{fl = More {{fl}}}} Γ u >>= λ r → checkCoerce Γ u r b) env
  factor fl env (TyConv d _) b p = factor fl env d b p
  factor fl env TyTVar b p = refl
  factor fl env TyDef b p = refl
  factor fl env (TyData _ _) b p = refl
  factor fl env (TyRec _) b p = refl
  factor fl env (TyPi _ _ _ _) b p = refl
  factor fl env TyLevel b p = refl
  factor fl env TyLZero b p = refl
  factor fl env (TyLSuc _) b p = refl
  factor fl env (TyLMax _ _) b p = refl
  factor fl env (TyType _) b p = refl
  factor fl env (TyProp _) b p = refl
  factor fl env (TySSet _) b p = refl
  factor fl env TyInf b p = refl
  factor fl env TyPropInf b p = refl
  factor fl env TySSetInf b p = refl
  factor fl env (TyLit _) b p = refl
  factor fl env (TyPrimTy _) b p = refl
  factor {Γ = Γ} {u = TAnn u a} fl env (TyAnn _ _ _) b p =
    ann-eq {Γ = Γ} {u} {a} b env
      (runTCM (checkTypeF {{fl = fl}} Γ (annotationLevel (typeSort a)) levelType) env)
      (runTCM (checkTypeF {{fl = fl}} Γ (unType a) (sortType (typeSort a))) env)
      (runTCM (checkTypeF {{fl = fl}} Γ u a) env)
  factor fl env (TyDataCon _) b ()
  factor fl env (TyRecCon _) b ()
  factor fl env (TyLam _) b ()
  factor fl env (TyApp _ _) b ()
  factor fl env (TyProj _ _ _) b ()
  factor fl env (TyCase _ _ _ _) b ()
  factor fl env (TyLet _ _) b ()

  @0 result : ∀ {Γ : Context α} {u a n} {r : Σ[ b ∈ Type α ] Γ ⊢ u ∶ b}
    (d : Γ ⊢ u ∶ a) → Right {a = TCError} (a , d) ≡ Right r
    → Form n Γ a → Children (twice n) d → Tree (suc (twice n)) (snd r) × (fst r ≡ a)
  result {Γ = Γ} {a = a} {n} d refl w p = (H.form (widen n) Γ a w , p) , refl

  @0 with-cast : ∀ {Γ : Context α} {u a b n} {e : Γ ⊢ u ∶ b}
    (env : TCEnv) (d : Γ ⊢ u ∶ a)
    → runTCM (checkCoerce Γ u (a , d) b) env ≡ Right e
    → Tree (suc (twice n)) d → Form n Γ b → Tree (twice (suc n)) e
  with-cast {Γ = Γ} {u} {a} {b} {n} env d eq t w =
    map-ok (runTCM (convertType Γ a b) env) (TyConv d) eq λ cv _ h →
      transport (Tree (twice (suc n))) h (H.form (up (widen n)) Γ b w , t)

@0 checked : ∀ {Γ : Context α} {u a} (fl : Fuel) (env : TCEnv)
  (d : Γ ⊢ u ∶ a) → BidirComplete d → (n : Nat) → Tree n d →
  ∀ {e} → runTCM (checkTypeF {{fl = fl}} Γ u a) env ≡ Right e → Tree (twice n) e

@0 inferred : ∀ {Γ : Context α} {u a} (fl : Fuel) (env : TCEnv)
  (d : Γ ⊢ u ∶ a) → BidirComplete d → (n : Nat) → Tree (suc n) d →
  ∀ {r} → runTCM (inferTypeF {{fl = fl}} Γ u) env ≡ Right r → Tree (suc (twice n)) (snd r) × (fst r ≡ synthesis d)

@0 spine : ∀ {@0 r} {Γ : Context α} {us : TermS α r} {tel}
  (fl : Fuel) (env : TCEnv) (ds : Γ ⊢ˢ us ∶ tel) → BidirCompleteS ds → (n : Nat) → Fields n ds →
  ∀ {es} → runTCM (checkTermSF {{fl = fl}} Γ tel us) env ≡ Right es → Fields (twice n) es

checked None env d p n t ()
checked (More {{fl}}) env d p zero ()
checked {Γ = Γ} {u} {a} (More {{fl}}) env d p (suc n) t eq =
  bind-ok (runTCM (inferTypeF {{fl = More {{fl}}}} Γ u) env)
    {f = λ r → runTCM (checkCoerce Γ u r a) env}
    (trans (sym (factor fl env d a p)) eq) λ r syn cv →
    with-cast {n = n} env (snd r) cv (fst (inferred (More {{fl}}) env d p n t syn)) (fst t)

inferred None env d bc n t ()
inferred (More {{fl}}) env (TyConv d _) bc zero (_ , ())
inferred (More {{fl}}) env (TyConv d _) bc (suc n) (_ , t) {r} eq =
  let h , same-type = inferred (More {{fl}}) env d bc n t eq
  in H.inspect (up (up (H.same (suc (twice n))))) (snd r) h , same-type
inferred (More {{fl}}) env TyTVar bc n (w , _) eq = result {n = n} TyTVar eq w tt
inferred (More {{fl}}) (MkTCEnv (sing sig) fuel) TyDef bc n (w , _) eq = result {n = n} TyDef eq w tt
inferred (More {{fl}}) env TyLevel bc n (w , _) eq = result {n = n} TyLevel eq w tt
inferred (More {{fl}}) env TyLZero bc n (w , _) eq = result {n = n} TyLZero eq w tt
inferred (More {{fl}}) env TyInf bc n (w , _) eq = result {n = n} TyInf eq w tt
inferred (More {{fl}}) env TyPropInf bc n (w , _) eq = result {n = n} TyPropInf eq w tt
inferred (More {{fl}}) env TySSetInf bc n (w , _) eq = result {n = n} TySSetInf eq w tt
inferred (More {{fl}}) env (TyPrimTy pt) bc n (w , _) eq = result {n = n} (TyPrimTy pt) eq w tt
inferred (More {{fl}}) env (TyLit lit) bc n (w , _) eq = result {n = n} (TyLit lit) eq w tt
inferred {Γ = Γ} (More {{fl}}) env (TyType d) bc n (w , p) eq =
  bind-ok (runTCM (checkTypeF {{fl = fl}} Γ _ levelType) env)
    {f = λ t → Right (_ , TyType t)} eq λ t et er →
    result {n = n} (TyType t) er w (checked fl env d bc n p et)
inferred {Γ = Γ} (More {{fl}}) env (TyProp d) bc n (w , p) eq =
  bind-ok (runTCM (checkTypeF {{fl = fl}} Γ _ levelType) env)
    {f = λ t → Right (_ , TyProp t)} eq λ t et er →
    result {n = n} (TyProp t) er w (checked fl env d bc n p et)
inferred {Γ = Γ} (More {{fl}}) env (TySSet d) bc n (w , p) eq =
  bind-ok (runTCM (checkTypeF {{fl = fl}} Γ _ levelType) env)
    {f = λ t → Right (_ , TySSet t)} eq λ t et er →
    result {n = n} (TySSet t) er w (checked fl env d bc n p et)
inferred {Γ = Γ} (More {{fl}}) env (TyLSuc d) bc n (w , p) eq =
  bind-ok (runTCM (checkTypeF {{fl = fl}} Γ _ levelType) env)
    {f = λ t → Right (_ , TyLSuc t)} eq λ t et er →
    result {n = n} (TyLSuc t) er w (checked fl env d bc n p et)

inferred {Γ = Γ} {u = TLMax l k} (More {{fl}}) env (TyLMax d e) (b , c) n (w , p , q) eq =
  bind-ok (runTCM (checkTypeF {{fl = fl}} Γ l levelType) env)
    {f = λ t → either Left (λ v → Right (levelType , TyLMax t v))
      (runTCM (checkTypeF {{fl = fl}} Γ k levelType) env)} eq λ t et e₁ →
  bind-ok (runTCM (checkTypeF {{fl = fl}} Γ k levelType) env)
    {f = λ v → Right (levelType , TyLMax t v)} e₁ λ v ev e₂ →
  result {n = n} (TyLMax t v) e₂ w (checked fl env d b n p et , checked fl env e c n q ev)
inferred {Γ = Γ} {u = TPi m x (El s u) (El k v)} (More {{fl}}) env (TyPi l j d e) (a , z , b , c) n (w , i , o , p , q) eq
  with runTCM (checkTypeF {{fl = fl}} Γ (annotationLevel s) levelType) env in el
... | Left _ = case eq of λ ()
... | Right dl with runTCM (checkTypeF {{fl = fl}} (Γ , x ∶ El s u) (annotationLevel k) levelType) env in ej
...   | Left _ = case eq of λ ()
...   | Right dj =
  bind-ok (runTCM (checkTypeF {{fl = fl}} Γ u (sortType s)) env)
    {f = λ t → either Left (λ r → Right (_ , TyPi {q = m} dl dj t r))
      (runTCM (checkTypeF {{fl = fl}} (Γ , x ∶ El s u) v (sortType k)) env)} eq λ t et e₁ →
  bind-ok (runTCM (checkTypeF {{fl = fl}} (Γ , x ∶ El s u) v (sortType k)) env)
    {f = λ r → Right (_ , TyPi {q = m} dl dj t r)} e₁ λ r er e₂ →
  result {n = n} (TyPi dl dj t r) e₂ w (checked fl env l a n i el , checked fl env j z n o ej , checked fl env d b n p et , checked fl env e c n q er)
inferred {Γ = Γ} {u = TAnn u a} (More {{fl}}) env (TyAnn l d e) (a₀ , b , c) n (w , z , p , q) eq
  with runTCM (checkTypeF {{fl = fl}} Γ (annotationLevel (typeSort a)) levelType) env in el
... | Left _ = case eq of λ ()
... | Right dl =
  bind-ok (runTCM (checkTypeF {{fl = fl}} Γ (unType a) (sortType (typeSort a))) env)
    {f = λ t → (_,_) a <$> (TyAnn dl t <$> runTCM (checkTypeF {{fl = fl}} Γ u a) env)} eq λ t et e₁ →
  map-ok (TyAnn dl t <$> runTCM (checkTypeF {{fl = fl}} Γ u a) env) ((_,_) a) e₁ λ r er e₂ →
  map-ok (runTCM (checkTypeF {{fl = fl}} Γ u a) env) (TyAnn dl t) er λ v ev h →
  result {n = n} (TyAnn dl t v) (cong Right (trans (cong ((_,_) a) h) e₂)) w
    (checked fl env l a₀ n z el , checked fl env d b n p et , checked fl env e c n q ev)
inferred {Γ = Γ} {u = TData d ps is} (More {{fl}}) env@(MkTCEnv (sing sig) fuel)
  (TyData tp ti) (b , c) n (w , p , q) eq =
  let dt = sigData sig d
      pars = runTCM (checkTermSF {{fl = fl}} Γ (instDataParTel dt) ps) env
      ixs = runTCM (checkTermSF {{fl = fl}} Γ (instDataIxTel dt ps) is) env
  in bind-ok pars {f = λ t → either Left (λ r → Right (_ , TyData t r)) ixs} eq λ t et e₁ →
     bind-ok ixs {f = λ r → Right (_ , TyData t r)} e₁ λ r er e₂ →
     result {n = n} (TyData t r) e₂ w (spine fl env tp b n p et , spine fl env ti c n q er)
inferred {Γ = Γ} {u = TRec r ps} (More {{fl}}) env@(MkTCEnv (sing sig) fuel)
  (TyRec tp) b n (w , p) eq =
  bind-ok (runTCM (checkTermSF {{fl = fl}} Γ (instRecParTel (sigRecs sig r)) ps) env)
    {f = λ t → Right (_ , TyRec t)} eq λ t et er →
    result {n = n} (TyRec t) er w (spine fl env tp b n p et)
inferred (More {{fl}}) env (TyDataCon _) ()
inferred (More {{fl}}) env (TyRecCon _) ()
inferred (More {{fl}}) env (TyLam _) ()
inferred (More {{fl}}) env (TyApp _ _) ()
inferred (More {{fl}}) env (TyCase _ _ _ _) ()
inferred (More {{fl}}) env (TyProj _ _ _) ()
inferred (More {{fl}}) env (TyLet _ _) ()

spine fl env TyNil _ n p {TyNil} eq = tt
spine {Γ = Γ} {us = TSCons u us} {tel = ExtendTel q x a tel} fl env (TyCons t ts) (b , c) n (p , ps) eq =
  let rest = substTelescope (idSubst (singScope Γ) ▹ x ↦ u) tel
      tail = runTCM (checkTermSF {{fl = fl}} Γ rest us) env
  in bind-ok (runTCM (checkTypeF {{fl = fl}} Γ u a) env)
       {f = λ d → either Left (λ ds → Right (TyCons d ds)) tail}
       (trans (sym (cong (λ m → runTCM m env) (Agda.Core.Metatheory.CheckerCompleteness.caseTermSCons-cons _))) eq)
       λ d ed e₁ → bind-ok tail {f = λ ds → Right (TyCons d ds)} e₁ λ ds es e₂ →
       case e₂ of λ where refl → checked fl env t b n p ed , spine fl env ts c n ps es

-- A successful public call projects a successful worker call at the
-- same fuel. No assumption on the success of conversion is needed.
@0 check-worker : ∀ {Γ : Context α} {u a} (env : TCEnv) {d : Γ ⊢ u ∶ a}
  → runTCM (checkType Γ u a) env ≡ Right d →
    runTCM (checkTypeF {{fl = tcFuel env}} Γ u a) env ≡ Right d
check-worker {Γ = Γ} {u} {a} env eq
  with runTCM (checkFormationF {{fl = tcFuel env}} Γ a) env
... | Left _ = case eq of λ ()
... | Right _ with runTCM (checkTypeF {{fl = tcFuel env}} Γ u a) env
...   | Left _ = case eq of λ ()
...   | Right _ = eq

@0 infer-worker : ∀ {Γ : Context α} {u} (env : TCEnv) {r}
  → runTCM (inferType Γ u) env ≡ Right r →
    runTCM (inferTypeF {{fl = tcFuel env}} Γ u) env ≡ Right r
infer-worker {Γ = Γ} {u} env eq with runTCM (inferTypeF {{fl = tcFuel env}} Γ u) env
... | Left _ = case eq of λ ()
... | Right (a , t) with runTCM (checkFormationF {{fl = tcFuel env}} Γ a) env
...   | Left _ = case eq of λ ()
...   | Right _ = eq

@0 check-certified : ∀ {Γ : Context α} {u a} (env : TCEnv)
  (d : Γ ⊢ u ∶ a) → BidirComplete d → Certified d →
  ∀ {e} → runTCM (checkType Γ u a) env ≡ Right e → Certified e
check-certified env d bc (n , t) eq = twice n , checked (tcFuel env) env d bc n t (check-worker env eq)

@0 infer-certified : ∀ {Γ : Context α} {u a} (env : TCEnv)
  (d : Γ ⊢ u ∶ a) → BidirComplete d → Certified d →
  ∀ {r} → runTCM (inferType Γ u) env ≡ Right r → Certified (snd r) × (fst r ≡ synthesis d)
infer-certified {Γ = Γ} {u} env d bc (suc n , t) {r} eq =
  let h , same-type = inferred (tcFuel env) env d bc n t (infer-worker {Γ = Γ} {u} env eq)
  in (suc (twice n) , h) , same-type

-- Even when fuel or the operational environment changes, successful
-- synthesis has a unique result type in the covered fragment.
@0 agreement : ∀ {Γ : Context α} {u a} (d : Γ ⊢ u ∶ a) → BidirComplete d → Certified d →
  (env env′ : TCEnv) → ∀ {r r′} →
  runTCM (inferType Γ u) env ≡ Right r → runTCM (inferType Γ u) env′ ≡ Right r′ →
  fst r ≡ fst r′
agreement d p t env env′ h k =
  trans (snd (infer-certified env d p t h)) (sym (snd (infer-certified env′ d p t k)))
