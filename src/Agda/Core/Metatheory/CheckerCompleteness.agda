{-# OPTIONS --erasure #-}

-- Soundness and eventual success of the production checker.
-- The latter consumes only the conversions at actual checking sites.
-- TypedCheckerCompleteness derives these from certified derivations
-- and a solver for a specified class of formed conversion chains.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.WellFormed using (WfType)
open import Agda.Core.TCM.TCM
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.Converter
open import Agda.Core.Checkers.TypeCheck
module Agda.Core.Metatheory.CheckerCompleteness
  {{@0 globals : Globals}}
  {{@0 sig     : Signature}}
  where

private open module @0 G = Globals globals

private variable
  @0 x    : Name
  @0 α    : Scope Name
  @0 rβ   : RScope Name

---------------------------------------------------------------------------------------------------
            {- Part 1: Soundness by Construction & `TCM` Success Combinators -}
---------------------------------------------------------------------------------------------------

-- | Soundness of `checkType` and `inferType` is 100% unconditional by construction!
@0 checkType-sound
  : {Γ : Context α} {u : Term α} {ty : Type α} {env : TCEnv} {d : Γ ⊢ u ∶ ty}
  → runTCM (checkType Γ u ty) env ≡ Right d
  → Γ ⊢ u ∶ ty
checkType-sound {d = d} _ = d

@0 inferType-sound
  : {Γ : Context α} {u : Term α} {env : TCEnv} {ty : Type α} {d : Γ ⊢ u ∶ ty}
  → runTCM (inferType Γ u) env ≡ Right (ty , d)
  → Γ ⊢ u ∶ ty
inferType-sound {d = d} _ = d

-- | Predicate stating that a `TCM` computation succeeds under `env`.
@0 TCMOk : {A : Set} → TCEnv → TCM A → Set
TCMOk {A = A} env m = Σ[ v ∈ A ] (runTCM m env ≡ Right v)

@0 tcmOk-return : {A : Set} {env : TCEnv} (v : A) → TCMOk env (return v)
tcmOk-return v = v , refl

@0 tcmOk-bind
  : {A B : Set} {env : TCEnv} {m : TCM A} {f : A → TCM B}
  → (ok : TCMOk env m)
  → TCMOk env (f (fst ok))
  → TCMOk env (m >>= f)
tcmOk-bind {env = env} {m = MkTCM g} {f = f} (v , eqM) (y , eqF) with g env
tcmOk-bind (v , refl) (y , eqF) | Right .v = y , eqF

@0 tcmOk-fmap
  : {A B : Set} {env : TCEnv} (f : A → B) {m : TCM A}
  → TCMOk env m
  → TCMOk env (f <$> m)
tcmOk-fmap {env = env} f {m = MkTCM g} (v , eqM) with g env
tcmOk-fmap f (v , refl) | Right .v = f v , refl

---------------------------------------------------------------------------------------------------
         {- Part 2: Unconditional Atomic Synthesis Completeness (ZERO Assumptions!) -}
---------------------------------------------------------------------------------------------------

@0 inferTypeF-TVar-complete
  : (rsig : Singleton sig) (fl : Fuel) (Γ : Context α) (v : NameIn α)
  → runTCM (inferTypeF {{fl = More {{fl}}}} Γ (TVar v)) (MkTCEnv rsig (More {{fl}})) ≡ Right (lookupVar Γ v , TyTVar)
inferTypeF-TVar-complete _ _ _ _ = refl

@0 inferTypeF-TDef-complete
  : (rsig : Singleton sig) (fl : Fuel) (Γ : Context α) (f : NameIn defScope)
  → runTCM (inferTypeF {{fl = More {{fl}}}} Γ (TDef f)) (MkTCEnv rsig (More {{fl}})) ≡ Right (getType sig f , TyDef)
inferTypeF-TDef-complete (sing sig) _ _ _ = refl

@0 inferTypeF-TLevel-complete
  : (rsig : Singleton sig) (fl : Fuel) (Γ : Context α)
  → runTCM (inferTypeF {{fl = More {{fl}}}} Γ TLevel) (MkTCEnv rsig (More {{fl}})) ≡ Right (sortType levelSort , TyLevel)
inferTypeF-TLevel-complete _ _ _ = refl

@0 inferTypeF-TLZero-complete
  : (rsig : Singleton sig) (fl : Fuel) (Γ : Context α)
  → runTCM (inferTypeF {{fl = More {{fl}}}} Γ TLZero) (MkTCEnv rsig (More {{fl}})) ≡ Right (levelType , TyLZero)
inferTypeF-TLZero-complete _ _ _ = refl

@0 inferTypeF-TPrimTy-complete
  : (rsig : Singleton sig) (fl : Fuel) (Γ : Context α) (pt : PrimType)
  → runTCM (inferTypeF {{fl = More {{fl}}}} Γ (TPrimTy pt)) (MkTCEnv rsig (More {{fl}})) ≡ Right (sortType levelSort , TyPrimTy pt)
inferTypeF-TPrimTy-complete _ _ _ _ = refl

@0 inferTypeF-TLit-complete
  : (rsig : Singleton sig) (fl : Fuel) (Γ : Context α) (lit : Literal)
  → runTCM (inferTypeF {{fl = More {{fl}}}} Γ (TLit lit)) (MkTCEnv rsig (More {{fl}})) ≡ Right (El levelSort (TPrimTy (litType lit)) , TyLit lit)
inferTypeF-TLit-complete _ _ _ _ = refl

@0 inferTypeF-TSort-Inf-complete
  : (rsig : Singleton sig) (fl : Fuel) (Γ : Context α) (n : Nat)
  → runTCM (inferTypeF {{fl = More {{fl}}}} Γ (TSort (SInf n))) (MkTCEnv rsig (More {{fl}})) ≡ Right (sortType (SInf (1 + n)) , TyInf)
inferTypeF-TSort-Inf-complete _ _ _ _ = refl

@0 inferTypeF-TSort-PropInf-complete
  : (rsig : Singleton sig) (fl : Fuel) (Γ : Context α) (n : Nat)
  → runTCM (inferTypeF {{fl = More {{fl}}}} Γ (TSort (SPropInf n))) (MkTCEnv rsig (More {{fl}})) ≡ Right (sortType (SInf (1 + n)) , TyPropInf)
inferTypeF-TSort-PropInf-complete _ _ _ _ = refl

@0 inferTypeF-TSort-SSetInf-complete
  : (rsig : Singleton sig) (fl : Fuel) (Γ : Context α) (n : Nat)
  → runTCM (inferTypeF {{fl = More {{fl}}}} Γ (TSort (SSSetInf n))) (MkTCEnv rsig (More {{fl}})) ≡ Right (sortType (SSSetInf (1 + n)) , TySSetInf)
inferTypeF-TSort-SSetInf-complete _ _ _ _ = refl

---------------------------------------------------------------------------------------------------
         {- Part 3: Fuel Ordering (`_≤F_`), Max Fuel & Conversion Completeness Interface -}
---------------------------------------------------------------------------------------------------

data _≤F_ : Fuel → Fuel → Set where
  FLeNone : {fl : Fuel} → None ≤F fl
  FLeMore : {fl₁ fl₂ : Fuel} → fl₁ ≤F fl₂ → More {{fl₁}} ≤F More {{fl₂}}

@0 fLe-refl : (fl : Fuel) → fl ≤F fl
fLe-refl None          = FLeNone
fLe-refl (More {{fl}}) = FLeMore (fLe-refl fl)

@0 fLe-trans : {f₁ f₂ f₃ : Fuel} → f₁ ≤F f₂ → f₂ ≤F f₃ → f₁ ≤F f₃
fLe-trans FLeNone     _           = FLeNone
fLe-trans (FLeMore p) (FLeMore q) = FLeMore (fLe-trans p q)

@0 fLe-step : (fl : Fuel) → fl ≤F More {{fl}}
fLe-step None          = FLeNone
fLe-step (More {{fl}}) = FLeMore (fLe-step fl)

maxFuel : Fuel → Fuel → Fuel
maxFuel None          fl₂           = fl₂
maxFuel fl₁           None          = fl₁
maxFuel (More {{f₁}}) (More {{f₂}}) = More {{maxFuel f₁ f₂}}

@0 fLe-maxL : (f₁ f₂ : Fuel) → f₁ ≤F maxFuel f₁ f₂
fLe-maxL None          _             = FLeNone
fLe-maxL (More {{f₁}}) None          = fLe-refl (More {{f₁}})
fLe-maxL (More {{f₁}}) (More {{f₂}}) = FLeMore (fLe-maxL f₁ f₂)

@0 fLe-maxR : (f₁ f₂ : Fuel) → f₂ ≤F maxFuel f₁ f₂
fLe-maxR None          f₂            = fLe-refl f₂
fLe-maxR (More {{_}})  None          = FLeNone
fLe-maxR (More {{f₁}}) (More {{f₂}}) = FLeMore (fLe-maxR f₁ f₂)

-- | Eventual success under `Fuel`: there exists `fl₀` such that for ALL `fl ≥ fl₀`,
--   `runTCM (m fl) (MkTCEnv rsig fl)` succeeds!
@0 EventuallyOk : {A : Set} → Singleton sig → (Fuel → TCM A) → Set
EventuallyOk rsig m =
  Σ[ fl₀ ∈ Fuel ] (∀ (fl : Fuel) → fl₀ ≤F fl → TCMOk (MkTCEnv rsig fl) (m fl))

-- | Eventual inference of a specific type `ty₀` under `Fuel`:
--   there exists `fl₀` such that for ALL `fl ≥ fl₀`, `inferTypeF {{fl = fl}} Γ u`
--   succeeds and returns `(ty₀ , d)` for some derivation `d : Γ ⊢ u ∶ ty₀`!
@0 EventuallyInfer : Singleton sig → Context α → Term α → Type α → Set
EventuallyInfer rsig Γ u ty₀ =
  Σ[ fl₀ ∈ Fuel ]
    (∀ (fl : Fuel) → fl₀ ≤F fl → Σ[ d ∈ (Γ ⊢ u ∶ ty₀) ] runTCM (inferTypeF {{fl = fl}} Γ u) (MkTCEnv rsig fl) ≡ Right (ty₀ , d))

-- | Direct `Either` reduction combinators (eliminates all `TCM` higher-order unification metas!).
@0 either-right
  : {A B : Set} {e : Either TCError A} {f : A → Either TCError B} {v : A} {y : B}
  → e ≡ Right v → f v ≡ Right y → either Left f e ≡ Right y
either-right refl eqF = eqF

@0 map-right
  : {A B : Set} (f : A → B) {e : Either TCError A} {v : A}
  → e ≡ Right v → (f <$> e) ≡ Right (f v)
map-right _ refl = refl

-- | Bidirectional completeness coverage predicates on `TyTerm` & `TyTermS` derivations:
--   covers 19/25 `TyTerm` rules (`TVar`, `TDef`, `TData`, `TRec`, `TPi`, `TLevel`, `TLZero`,
--   `TLSuc`, `TLMax`, `TPrimTy`, `TLit`, `TyType`, `TyProp`, `TySSet`, `TyInf`, `TyPropInf`,
--   `TySSetInf`, `TyAnn`, `TyConv`) and all `TyTermS` (`TyNil`, `TyCons`) derivations!
@0 BidirComplete  : {Γ : Context α} {u : Term α} {A : Type α} → Γ ⊢ u ∶ A → Set
@0 BidirCompleteS : {Γ : Context α} {s : TermS α rβ} {t : Telescope α rβ} → Γ ⊢ˢ s ∶ t → Set

BidirComplete TyTVar         = ⊤
BidirComplete TyDef          = ⊤
BidirComplete (TyData dp di) = BidirCompleteS dp × BidirCompleteS di
BidirComplete (TyRec dp)     = BidirCompleteS dp
BidirComplete (TyPi dl dk du dv)   = BidirComplete dl × (BidirComplete dk × (BidirComplete du × BidirComplete dv))
BidirComplete TyLevel        = ⊤
BidirComplete TyLZero        = ⊤
BidirComplete (TyLSuc du)    = BidirComplete du
BidirComplete (TyLMax du dv) = BidirComplete du × BidirComplete dv
BidirComplete (TyPrimTy _)   = ⊤
BidirComplete (TyLit _)      = ⊤
BidirComplete (TyType dl)    = BidirComplete dl
BidirComplete (TyProp dl)    = BidirComplete dl
BidirComplete (TySSet dl)    = BidirComplete dl
BidirComplete TyInf          = ⊤
BidirComplete TyPropInf      = ⊤
BidirComplete TySSetInf      = ⊤
BidirComplete (TyAnn dl da du)  = BidirComplete dl × (BidirComplete da × BidirComplete du)
BidirComplete (TyConv du _)  = BidirComplete du
BidirComplete _              = ⊥

BidirCompleteS TyNil          = ⊤
BidirCompleteS (TyCons du ds) = BidirComplete du × BidirCompleteS ds

opaque
  unfolding caseTermSNil caseTermSCons

  @0 checkTermSF-nil-eq
    : (flRec : Fuel) (Γ : Context α) (env : TCEnv)
    → runTCM (checkTermSF {{fl = flRec}} Γ EmptyTel TSNil) env ≡ Right TyNil
  checkTermSF-nil-eq _ _ _ = refl

  @0 caseTermSCons-cons
    : {A : Set} {x : Name} {u : Term α} {s : TermS α rβ}
      (f : (u' : Term α) (s' : TermS α rβ) → {{@0 _ : (x ↦ u ◂ s) ≡ (x ↦ u' ◂ s')}} → A)
    → caseTermSCons (x ↦ u ◂ s) f ≡ f u s {{refl}}
  caseTermSCons-cons _ = refl

@0 synthesis : ∀ {Γ : Context α} {u a} → Γ ⊢ u ∶ a → Type α
synthesis (TyConv t _) = synthesis t
synthesis {a = a} _ = a

-- Checking adds one comparison after synthesis. The algorithm skips
-- all intermediate outer casts, even when there are several of them.
@0 Relation : Set₁
Relation = ∀ {@0 α} → Context α → Type α → Type α → Set

@0 Converts : Singleton sig → Relation
Converts rsig Γ a b = EventuallyOk rsig (λ _ → convertType Γ a b)

@0 Sites : Relation → ∀ {Γ : Context α} {u a} → Γ ⊢ u ∶ a → Set
@0 Subsites : Relation → ∀ {Γ : Context α} {u a} → Γ ⊢ u ∶ a → Set
@0 SpineSites : Relation → ∀ {Γ : Context α} {s : TermS α rβ} {t} → Γ ⊢ˢ s ∶ t → Set

Sites R {Γ = Γ} {a = a} d = R Γ (synthesis d) a × Subsites R d
Subsites R TyTVar         = ⊤
Subsites R TyDef          = ⊤
Subsites R (TyData dp di) = SpineSites R dp × SpineSites R di
Subsites R (TyRec dp)     = SpineSites R dp
Subsites R (TyPi dl dk du dv)   = Sites R dl × (Sites R dk × (Sites R du × Sites R dv))
Subsites R TyLevel        = ⊤
Subsites R TyLZero        = ⊤
Subsites R (TyLSuc du)    = Sites R du
Subsites R (TyLMax du dv) = Sites R du × Sites R dv
Subsites R (TyPrimTy _)   = ⊤
Subsites R (TyLit _)      = ⊤
Subsites R (TyType dl)    = Sites R dl
Subsites R (TyProp dl)    = Sites R dl
Subsites R (TySSet dl)    = Sites R dl
Subsites R TyInf          = ⊤
Subsites R TyPropInf      = ⊤
Subsites R TySSetInf      = ⊤
Subsites R (TyAnn dl da du)  = Sites R dl × (Sites R da × Sites R du)
Subsites R (TyConv du _)  = Subsites R du
Subsites R _              = ⊥

SpineSites R TyNil          = ⊤
SpineSites R (TyCons du ds) = Sites R du × SpineSites R ds

@0 checkTypeF-complete
  : {rsig : Singleton sig}
    (Γ : Context α) {u : Term α} {A : Type α}
    (d : Γ ⊢ u ∶ A) → Sites (Converts rsig) d
  → EventuallyOk rsig (λ fl → checkTypeF {{fl = fl}} Γ u A)

@0 EventuallyOkGen : {A : Set} → Singleton sig → (Fuel → TCM A) → Set
EventuallyOkGen rsig m =
  Σ[ fl₀ ∈ Fuel ] (∀ (flEnv flRec : Fuel) → fl₀ ≤F flEnv → fl₀ ≤F flRec → TCMOk (MkTCEnv rsig flEnv) (m flRec))

@0 checkTypeF-complete-conv
  : {rsig : Singleton sig}
    (Γ : Context α) {u : Term α} {a b : Type α}
    (d : Γ ⊢ u ∶ a) → Converts rsig Γ (synthesis d) b → Subsites (Converts rsig) d
  → EventuallyOkGen rsig (λ fl → checkTypeF {{fl = fl}} Γ u b)

@0 checkTermSF-complete
  : {rsig : Singleton sig}
    (Γ : Context α) {s : TermS α rβ} {t : Telescope α rβ}
    (ds : Γ ⊢ˢ s ∶ t) → SpineSites (Converts rsig) ds
  → EventuallyOkGen rsig (λ fl → checkTermSF {{fl = fl}} Γ t s)

checkTermSF-complete {rsig = rsig} Γ TyNil _ =
  None , (λ flEnv flRec _ _ → TyNil , checkTermSF-nil-eq flRec Γ (MkTCEnv rsig flEnv))
checkTermSF-complete {rsig = rsig} Γ (TyCons du ds) (bcU , bcS) =
  let (flU , okU) = checkTypeF-complete-conv Γ du (fst bcU) (snd bcU)
      (flS , okS) = checkTermSF-complete Γ ds bcS
      fl₀ = maxFuel flU flS
  in  fl₀ , (λ flEnv flRec leEnv leRec →
        let (du' , eqU) = okU flEnv flRec (fLe-trans (fLe-maxL flU flS) leEnv) (fLe-trans (fLe-maxL flU flS) leRec)
            (ds' , eqS) = okS flEnv flRec (fLe-trans (fLe-maxR flU flS) leEnv) (fLe-trans (fLe-maxR flU flS) leRec)
        in  TyCons du' ds' , trans (cong (λ m → runTCM m _) (caseTermSCons-cons _)) (either-right eqU (either-right eqS refl)))

-- Base helper for atomic 1-step synthesis rules (`TVar`, `TDef`, `TLevel`, `TLZero`, `TPrimTy`, `TLit`, `SInf`, `SPropInf`, `SSSetInf`)
@0 atomic-check-complete
  : {rsig : Singleton sig}
    (Γ : Context α) (u : Term α) {ty₀ A : Type α}
    (d₀ : Γ ⊢ u ∶ ty₀)
  → (∀ flEnv flRec → runTCM (checkTypeF {{fl = More {{flRec}}}} Γ u A) (MkTCEnv rsig flEnv)
                     ≡ runTCM (TyConv d₀ <$> convertType Γ ty₀ A) (MkTCEnv rsig flEnv))
  → Converts rsig Γ ty₀ A
  → EventuallyOkGen rsig (λ fl → checkTypeF {{fl = fl}} Γ u A)
atomic-check-complete {rsig = rsig} Γ u {ty₀ = ty₀} {A = A} d₀ eqCheck conv =
  let (flCv , okCv) = conv
      fl₀ = More {{flCv}}
  in  fl₀ , (λ where
        flEnv (More {{flRec}}) leEnv (FLeMore leRec) →
          let (cv , eqCv) = okCv flEnv (fLe-trans (fLe-step flCv) leEnv)
          in  TyConv d₀ cv , trans (eqCheck flEnv flRec) (map-right (TyConv d₀) eqCv))

checkTypeF-complete-conv Γ (TyTVar {x = v}) c _ =
  atomic-check-complete Γ (TVar v) TyTVar (λ _ _ → refl) c
checkTypeF-complete-conv {rsig = sing sig} Γ (TyDef {f = f}) c _ =
  atomic-check-complete Γ (TDef f) TyDef (λ _ _ → refl) c
checkTypeF-complete-conv {rsig = sing sig} Γ (TyData dp di) c (bcP , bcI) =
  let (flP , okP) = checkTermSF-complete Γ dp bcP
      (flI , okI) = checkTermSF-complete Γ di bcI
      (flC , okC) = c
      flPI = maxFuel flP flI
      flM  = maxFuel flPI flC
      fl₀  = More {{flM}}
  in  fl₀ , (λ where
        flEnv (More {{flRec}}) leEnv (FLeMore leRec) →
          let leEnvM = fLe-trans (fLe-step flM) leEnv
              (dp' , eqP) = okP flEnv flRec (fLe-trans (fLe-maxL flP flI) (fLe-trans (fLe-maxL flPI flC) leEnvM)) (fLe-trans (fLe-maxL flP flI) (fLe-trans (fLe-maxL flPI flC) leRec))
              (di' , eqI) = okI flEnv flRec (fLe-trans (fLe-maxR flP flI) (fLe-trans (fLe-maxL flPI flC) leEnvM)) (fLe-trans (fLe-maxR flP flI) (fLe-trans (fLe-maxL flPI flC) leRec))
              (cv  , eqC) = okC flEnv (fLe-trans (fLe-maxR flPI flC) leEnvM)
          in  TyConv (TyData dp' di') cv ,
                either-right (either-right eqP (either-right eqI refl)) (map-right (TyConv (TyData dp' di')) eqC))
checkTypeF-complete-conv {rsig = sing sig} Γ (TyRec dp) c bcP =
  let (flP , okP) = checkTermSF-complete Γ dp bcP
      (flC , okC) = c
      flM  = maxFuel flP flC
      fl₀  = More {{flM}}
  in  fl₀ , (λ where
        flEnv (More {{flRec}}) leEnv (FLeMore leRec) →
          let leEnvM = fLe-trans (fLe-step flM) leEnv
              (dp' , eqP) = okP flEnv flRec (fLe-trans (fLe-maxL flP flC) leEnvM) (fLe-trans (fLe-maxL flP flC) leRec)
              (cv  , eqC) = okC flEnv (fLe-trans (fLe-maxR flP flC) leEnvM)
          in  TyConv (TyRec dp') cv ,
                either-right (either-right eqP refl) (map-right (TyConv (TyRec dp')) eqC))
checkTypeF-complete-conv {rsig = rsig} Γ (TyPi dl dk du dv) c (bcL , bcK , bcU , bcV) =
  let (flL , okL) = checkTypeF-complete-conv Γ dl (fst bcL) (snd bcL)
      (flK , okK) = checkTypeF-complete-conv _ dk (fst bcK) (snd bcK)
      (flU , okU) = checkTypeF-complete-conv Γ du (fst bcU) (snd bcU)
      (flV , okV) = checkTypeF-complete-conv _ dv (fst bcV) (snd bcV)
      lo = maxFuel flL flK
      hi = maxFuel flU flV
      m = maxFuel lo hi
      (flC , okC) = c
  in More {{(maxFuel m flC)}} , (λ where
      env (More {{rec}}) le (FLeMore lr) →
        let em = fLe-trans (fLe-step (maxFuel m flC)) le
            e = fLe-trans (fLe-maxL m flC) em
            r = fLe-trans (fLe-maxL m flC) lr
            (cv , ec) = okC env (fLe-trans (fLe-maxR m flC) em)
            elo = fLe-trans (fLe-maxL lo hi) e
            rlo = fLe-trans (fLe-maxL lo hi) r
            (dl′ , el) = okL env rec (fLe-trans (fLe-maxL flL flK) elo) (fLe-trans (fLe-maxL flL flK) rlo)
            (dk′ , ek) = okK env rec (fLe-trans (fLe-maxR flL flK) elo) (fLe-trans (fLe-maxR flL flK) rlo)
            ehi = fLe-trans (fLe-maxR lo hi) e
            rhi = fLe-trans (fLe-maxR lo hi) r
            (du′ , eu) = okU env rec (fLe-trans (fLe-maxL flU flV) ehi) (fLe-trans (fLe-maxL flU flV) rhi)
            (dv′ , ev) = okV env rec (fLe-trans (fLe-maxR flU flV) ehi) (fLe-trans (fLe-maxR flU flV) rhi)
        in TyConv (TyPi dl′ dk′ du′ dv′) cv , either-right (either-right el (either-right ek (either-right eu (either-right ev refl)))) (map-right (TyConv (TyPi dl′ dk′ du′ dv′)) ec))
checkTypeF-complete-conv Γ TyLevel c _ =
  atomic-check-complete Γ TLevel TyLevel (λ _ _ → refl) c
checkTypeF-complete-conv Γ TyLZero c _ =
  atomic-check-complete Γ TLZero TyLZero (λ _ _ → refl) c
checkTypeF-complete-conv Γ (TyPrimTy pt) c _ =
  atomic-check-complete Γ (TPrimTy pt) (TyPrimTy pt) (λ _ _ → refl) c
checkTypeF-complete-conv Γ (TyLit lit) c _ =
  atomic-check-complete Γ (TLit lit) (TyLit lit) (λ _ _ → refl) c
checkTypeF-complete-conv Γ (TyInf {n = n}) c _ =
  atomic-check-complete Γ (TSort (SInf n)) TyInf (λ _ _ → refl) c
checkTypeF-complete-conv Γ (TyPropInf {n = n}) c _ =
  atomic-check-complete Γ (TSort (SPropInf n)) TyPropInf (λ _ _ → refl) c
checkTypeF-complete-conv Γ (TySSetInf {n = n}) c _ =
  atomic-check-complete Γ (TSort (SSSetInf n)) TySSetInf (λ _ _ → refl) c
checkTypeF-complete-conv {rsig = rsig} Γ (TyLSuc du) c bcU =
  let (flU , okU) = checkTypeF-complete-conv Γ du (fst bcU) (snd bcU)
      (flC , okC) = c
      fl₀ = More {{maxFuel flU flC}}
  in  fl₀ , (λ where
        flEnv (More {{flRec}}) leEnv (FLeMore leRec) →
          let leEnvM = fLe-trans (fLe-step (maxFuel flU flC)) leEnv
              (du' , eqU) = okU flEnv flRec (fLe-trans (fLe-maxL flU flC) leEnvM) (fLe-trans (fLe-maxL flU flC) leRec)
              (cv  , eqC) = okC flEnv (fLe-trans (fLe-maxR flU flC) leEnvM)
          in  TyConv (TyLSuc du') cv ,
                either-right (either-right eqU refl) (map-right (TyConv (TyLSuc du')) eqC))
checkTypeF-complete-conv {rsig = rsig} Γ (TyLMax du dv) c (bcU , bcV) =
  let (flU , okU) = checkTypeF-complete-conv Γ du (fst bcU) (snd bcU)
      (flV , okV) = checkTypeF-complete-conv Γ dv (fst bcV) (snd bcV)
      (flC , okC) = c
      flUV = maxFuel flU flV
      flM  = maxFuel flUV flC
      fl₀  = More {{flM}}
  in  fl₀ , (λ where
        flEnv (More {{flRec}}) leEnv (FLeMore leRec) →
          let leEnvM = fLe-trans (fLe-step flM) leEnv
              (du' , eqU) = okU flEnv flRec (fLe-trans (fLe-maxL flU flV) (fLe-trans (fLe-maxL flUV flC) leEnvM)) (fLe-trans (fLe-maxL flU flV) (fLe-trans (fLe-maxL flUV flC) leRec))
              (dv' , eqV) = okV flEnv flRec (fLe-trans (fLe-maxR flU flV) (fLe-trans (fLe-maxL flUV flC) leEnvM)) (fLe-trans (fLe-maxR flU flV) (fLe-trans (fLe-maxL flUV flC) leRec))
              (cv  , eqC) = okC flEnv (fLe-trans (fLe-maxR flUV flC) leEnvM)
          in  TyConv (TyLMax du' dv') cv ,
                either-right (either-right eqU (either-right eqV refl)) (map-right (TyConv (TyLMax du' dv')) eqC))
checkTypeF-complete-conv {rsig = rsig} Γ (TyType dl) c bcL =
  let (flL , okL) = checkTypeF-complete-conv Γ dl (fst bcL) (snd bcL)
      (flC , okC) = c
      fl₀ = More {{maxFuel flL flC}}
  in  fl₀ , (λ where
        flEnv (More {{flRec}}) leEnv (FLeMore leRec) →
          let leEnvM = fLe-trans (fLe-step (maxFuel flL flC)) leEnv
              (dl' , eqL) = okL flEnv flRec (fLe-trans (fLe-maxL flL flC) leEnvM) (fLe-trans (fLe-maxL flL flC) leRec)
              (cv  , eqC) = okC flEnv (fLe-trans (fLe-maxR flL flC) leEnvM)
          in  TyConv (TyType dl') cv ,
                either-right (either-right eqL refl) (map-right (TyConv (TyType dl')) eqC))
checkTypeF-complete-conv {rsig = rsig} Γ (TyProp dl) c bcL =
  let (flL , okL) = checkTypeF-complete-conv Γ dl (fst bcL) (snd bcL)
      (flC , okC) = c
      fl₀ = More {{maxFuel flL flC}}
  in  fl₀ , (λ where
        flEnv (More {{flRec}}) leEnv (FLeMore leRec) →
          let leEnvM = fLe-trans (fLe-step (maxFuel flL flC)) leEnv
              (dl' , eqL) = okL flEnv flRec (fLe-trans (fLe-maxL flL flC) leEnvM) (fLe-trans (fLe-maxL flL flC) leRec)
              (cv  , eqC) = okC flEnv (fLe-trans (fLe-maxR flL flC) leEnvM)
          in  TyConv (TyProp dl') cv ,
                either-right (either-right eqL refl) (map-right (TyConv (TyProp dl')) eqC))
checkTypeF-complete-conv {rsig = rsig} Γ (TySSet dl) c bcL =
  let (flL , okL) = checkTypeF-complete-conv Γ dl (fst bcL) (snd bcL)
      (flC , okC) = c
      fl₀ = More {{maxFuel flL flC}}
  in  fl₀ , (λ where
        flEnv (More {{flRec}}) leEnv (FLeMore leRec) →
          let leEnvM = fLe-trans (fLe-step (maxFuel flL flC)) leEnv
              (dl' , eqL) = okL flEnv flRec (fLe-trans (fLe-maxL flL flC) leEnvM) (fLe-trans (fLe-maxL flL flC) leRec)
              (cv  , eqC) = okC flEnv (fLe-trans (fLe-maxR flL flC) leEnvM)
          in  TyConv (TySSet dl') cv ,
                either-right (either-right eqL refl) (map-right (TyConv (TySSet dl')) eqC))
checkTypeF-complete-conv {rsig = rsig} Γ (TyAnn dl da du) c (bcL , bcA , bcU) =
  let (flL , okL) = checkTypeF-complete-conv Γ dl (fst bcL) (snd bcL)
      (flA , okA) = checkTypeF-complete-conv Γ da (fst bcA) (snd bcA)
      (flU , okU) = checkTypeF-complete-conv Γ du (fst bcU) (snd bcU)
      (flC , okC) = c
      flT = maxFuel flA flU
      flM = maxFuel flL flT
  in  More {{maxFuel flM flC}} , (λ where
        flEnv (More {{flRec}}) leEnv (FLeMore leRec) →
          let le = fLe-trans (fLe-step (maxFuel flM flC)) leEnv
              e₀ = fLe-trans (fLe-maxL flM flC) le
              r₀ = fLe-trans (fLe-maxL flM flC) leRec
              e = fLe-trans (fLe-maxR flL flT) e₀
              r = fLe-trans (fLe-maxR flL flT) r₀
              (dl′ , eqL) = okL flEnv flRec (fLe-trans (fLe-maxL flL flT) e₀) (fLe-trans (fLe-maxL flL flT) r₀)
              (da′ , eqA) = okA flEnv flRec (fLe-trans (fLe-maxL flA flU) e) (fLe-trans (fLe-maxL flA flU) r)
              (du′ , eqU) = okU flEnv flRec (fLe-trans (fLe-maxR flA flU) e) (fLe-trans (fLe-maxR flA flU) r)
              (cv , eqC) = okC flEnv (fLe-trans (fLe-maxR flM flC) le)
          in TyConv (TyAnn dl′ da′ du′) cv , either-right eqL (either-right eqA
            (either-right (map-right (TyAnn dl′ da′) eqU) (map-right (TyConv (TyAnn dl′ da′ du′)) eqC))))
checkTypeF-complete-conv Γ (TyConv du _) c bcU =
  checkTypeF-complete-conv Γ du c bcU

checkTypeF-complete Γ d bc =
  let (fl₀ , ok) = checkTypeF-complete-conv Γ d (fst bc) (snd bc)
  in  fl₀ , (λ fl le → ok fl fl le le)

-- The sort index uses the same conversion-site criterion as the
-- type expression. Both checks run at the public fuel budget.
@0 LevelSites : Relation → Context α → Sort α → Set
LevelSites R Γ s = Σ[ l ∈ (Γ ⊢ annotationLevel s ∶ levelType) ] Sites R l

@0 formation-complete : {rsig : Singleton sig} (Γ : Context α) (a : Type α)
  → LevelSites (Converts rsig) Γ (typeSort a)
  → (wf : WfType Γ a) → Sites (Converts rsig) wf
  → EventuallyOk rsig (λ fl → checkFormationF {{fl = fl}} Γ a)
formation-complete Γ a (l , bl) wf bw =
  let n , index = checkTypeF-complete Γ l bl
      m , form = checkTypeF-complete Γ wf bw
  in maxFuel n m , λ fl le →
    let _ , el = index fl (fLe-trans (fLe-maxL n m) le)
        w , ew = form fl (fLe-trans (fLe-maxR n m) le)
    in w , either-right el ew

-- | TOP-LEVEL EXECUTABLE COMPLETENESS COROLLARY (`checkType-complete`):
--   Our ACTUAL production top-level entry point `checkType Γ u A` succeeds
--   for all sufficient fuel `fl ≥ fl₀`!
@0 checkType-complete
  : {rsig : Singleton sig}
    (Γ : Context α) {u : Term α} {A : Type α}
    (d : Γ ⊢ u ∶ A) → Sites (Converts rsig) d
  → LevelSites (Converts rsig) Γ (typeSort A)
  → (wf : WfType Γ A) → Sites (Converts rsig) wf
  → EventuallyOk rsig (λ _ → checkType Γ u A)
checkType-complete Γ {A = a} d bc bl wf bw =
  let n , chk = checkTypeF-complete Γ d bc
      m , form = formation-complete Γ a bl wf bw
  in maxFuel n m , (λ fl le →
    let t , et = chk fl (fLe-trans (fLe-maxL n m) le)
        w , ew = form fl (fLe-trans (fLe-maxR n m) le)
    in t , map-right fst (either-right ew (either-right et refl)))

@0 EventuallySynthesizes
  : {Γ : Context α} {u : Term α} → Singleton sig → (Fuel → TCM (Σ[ t ∈ Type α ] Γ ⊢ u ∶ t)) → Type α → Set
EventuallySynthesizes {Γ = Γ} {u = u} rsig m B =
  Σ[ fl₀ ∈ Fuel ]
    (∀ flEnv flRec → fl₀ ≤F flEnv → fl₀ ≤F flRec →
      Σ[ d' ∈ (Γ ⊢ u ∶ B) ]
        (runTCM (m flRec) (MkTCEnv rsig flEnv) ≡ Right (B , d')))

@0 inferTypeF-complete-gen
  : {rsig : Singleton sig}
    (Γ : Context α) {u : Term α} {A : Type α}
    (d : Γ ⊢ u ∶ A) → Subsites (Converts rsig) d
  → EventuallySynthesizes rsig (λ fl → inferTypeF {{fl = fl}} Γ u) (synthesis d)
inferTypeF-complete-gen Γ TyTVar _ =
  More {{None}} , (λ where _ (More {{_}}) _ _ → TyTVar , refl)
inferTypeF-complete-gen {rsig = sing sig} Γ TyDef _ =
  More {{None}} , (λ where _ (More {{_}}) _ _ → TyDef , refl)
inferTypeF-complete-gen {rsig = sing sig} Γ (TyData dp di) (bcP , bcI) =
  let (flP , okP) = checkTermSF-complete Γ dp bcP
      (flI , okI) = checkTermSF-complete Γ di bcI
      flM = maxFuel flP flI
  in  More {{flM}} , (λ where
        flEnv (More {{flRec}}) leEnv (FLeMore leRec) →
          let leEnvM = fLe-trans (fLe-step flM) leEnv
              (dp' , eqP) = okP flEnv flRec (fLe-trans (fLe-maxL flP flI) leEnvM) (fLe-trans (fLe-maxL flP flI) leRec)
              (di' , eqI) = okI flEnv flRec (fLe-trans (fLe-maxR flP flI) leEnvM) (fLe-trans (fLe-maxR flP flI) leRec)
          in  TyData dp' di' , either-right eqP (either-right eqI refl))
inferTypeF-complete-gen {rsig = sing sig} Γ (TyRec dp) bcP =
  let (flP , okP) = checkTermSF-complete Γ dp bcP
  in  More {{flP}} , (λ where
        flEnv (More {{flRec}}) leEnv (FLeMore leRec) →
          let (dp' , eqP) = okP flEnv flRec (fLe-trans (fLe-step flP) leEnv) leRec
          in  TyRec dp' , either-right eqP refl)
inferTypeF-complete-gen Γ (TyPi dl dk du dv) (bcL , bcK , bcU , bcV) =
  let (flL , okL) = checkTypeF-complete-conv Γ dl (fst bcL) (snd bcL)
      (flK , okK) = checkTypeF-complete-conv _ dk (fst bcK) (snd bcK)
      (flU , okU) = checkTypeF-complete-conv Γ du (fst bcU) (snd bcU)
      (flV , okV) = checkTypeF-complete-conv _ dv (fst bcV) (snd bcV)
      lo = maxFuel flL flK
      hi = maxFuel flU flV
      m = maxFuel lo hi
  in More {{m}} , (λ where
      env (More {{rec}}) le (FLeMore lr) →
        let em = fLe-trans (fLe-step m) le
            e = em
            r = lr
            elo = fLe-trans (fLe-maxL lo hi) e
            rlo = fLe-trans (fLe-maxL lo hi) r
            (dl′ , el) = okL env rec (fLe-trans (fLe-maxL flL flK) elo) (fLe-trans (fLe-maxL flL flK) rlo)
            (dk′ , ek) = okK env rec (fLe-trans (fLe-maxR flL flK) elo) (fLe-trans (fLe-maxR flL flK) rlo)
            ehi = fLe-trans (fLe-maxR lo hi) e
            rhi = fLe-trans (fLe-maxR lo hi) r
            (du′ , eu) = okU env rec (fLe-trans (fLe-maxL flU flV) ehi) (fLe-trans (fLe-maxL flU flV) rhi)
            (dv′ , ev) = okV env rec (fLe-trans (fLe-maxR flU flV) ehi) (fLe-trans (fLe-maxR flU flV) rhi)
        in TyPi dl′ dk′ du′ dv′ , either-right el (either-right ek (either-right eu (either-right ev refl))))
inferTypeF-complete-gen Γ TyLevel _ =
  More {{None}} , (λ where _ (More {{_}}) _ _ → TyLevel , refl)
inferTypeF-complete-gen Γ TyLZero _ =
  More {{None}} , (λ where _ (More {{_}}) _ _ → TyLZero , refl)
inferTypeF-complete-gen Γ (TyLSuc du) bcU =
  let (flU , okU) = checkTypeF-complete-conv Γ du (fst bcU) (snd bcU)
  in  More {{flU}} , (λ where
        flEnv (More {{flRec}}) leEnv (FLeMore leRec) →
          let (du' , eqU) = okU flEnv flRec (fLe-trans (fLe-step flU) leEnv) leRec
          in  TyLSuc du' , either-right eqU refl)
inferTypeF-complete-gen Γ (TyLMax du dv) (bcU , bcV) =
  let (flU , okU) = checkTypeF-complete-conv Γ du (fst bcU) (snd bcU)
      (flV , okV) = checkTypeF-complete-conv Γ dv (fst bcV) (snd bcV)
      flM = maxFuel flU flV
  in  More {{flM}} , (λ where
        flEnv (More {{flRec}}) leEnv (FLeMore leRec) →
          let leEnvM = fLe-trans (fLe-step flM) leEnv
              (du' , eqU) = okU flEnv flRec (fLe-trans (fLe-maxL flU flV) leEnvM) (fLe-trans (fLe-maxL flU flV) leRec)
              (dv' , eqV) = okV flEnv flRec (fLe-trans (fLe-maxR flU flV) leEnvM) (fLe-trans (fLe-maxR flU flV) leRec)
          in  TyLMax du' dv' , either-right eqU (either-right eqV refl))
inferTypeF-complete-gen Γ (TyPrimTy pt) _ =
  More {{None}} , (λ where _ (More {{_}}) _ _ → TyPrimTy pt , refl)
inferTypeF-complete-gen Γ (TyLit lit) _ =
  More {{None}} , (λ where _ (More {{_}}) _ _ → TyLit lit , refl)
inferTypeF-complete-gen Γ (TyType dl) bcL =
  let (flL , okL) = checkTypeF-complete-conv Γ dl (fst bcL) (snd bcL)
  in  More {{flL}} , (λ where
        flEnv (More {{flRec}}) leEnv (FLeMore leRec) →
          let (dl' , eqL) = okL flEnv flRec (fLe-trans (fLe-step flL) leEnv) leRec
          in  TyType dl' , either-right eqL refl)
inferTypeF-complete-gen Γ (TyProp dl) bcL =
  let (flL , okL) = checkTypeF-complete-conv Γ dl (fst bcL) (snd bcL)
  in  More {{flL}} , (λ where
        flEnv (More {{flRec}}) leEnv (FLeMore leRec) →
          let (dl' , eqL) = okL flEnv flRec (fLe-trans (fLe-step flL) leEnv) leRec
          in  TyProp dl' , either-right eqL refl)
inferTypeF-complete-gen Γ (TySSet dl) bcL =
  let (flL , okL) = checkTypeF-complete-conv Γ dl (fst bcL) (snd bcL)
  in  More {{flL}} , (λ where
        flEnv (More {{flRec}}) leEnv (FLeMore leRec) →
          let (dl' , eqL) = okL flEnv flRec (fLe-trans (fLe-step flL) leEnv) leRec
          in  TySSet dl' , either-right eqL refl)
inferTypeF-complete-gen Γ TyInf _ =
  More {{None}} , (λ where _ (More {{_}}) _ _ → TyInf , refl)
inferTypeF-complete-gen Γ TyPropInf _ =
  More {{None}} , (λ where _ (More {{_}}) _ _ → TyPropInf , refl)
inferTypeF-complete-gen Γ TySSetInf _ =
  More {{None}} , (λ where _ (More {{_}}) _ _ → TySSetInf , refl)
inferTypeF-complete-gen Γ (TyAnn dl da du) (bcL , bcA , bcU) =
  let (flL , okL) = checkTypeF-complete-conv Γ dl (fst bcL) (snd bcL)
      (flA , okA) = checkTypeF-complete-conv Γ da (fst bcA) (snd bcA)
      (flU , okU) = checkTypeF-complete-conv Γ du (fst bcU) (snd bcU)
      k = maxFuel flA flU
      m = maxFuel flL k
  in More {{m}} , (λ where
      env (More {{rec}}) le (FLeMore lr₀) →
        let e₀ = fLe-trans (fLe-step m) le
            e = fLe-trans (fLe-maxR flL k) e₀
            lr = fLe-trans (fLe-maxR flL k) lr₀
            (dl′ , el) = okL env rec (fLe-trans (fLe-maxL flL k) e₀) (fLe-trans (fLe-maxL flL k) lr₀)
            (da′ , ea) = okA env rec (fLe-trans (fLe-maxL flA flU) e) (fLe-trans (fLe-maxL flA flU) lr)
            (du′ , eu) = okU env rec (fLe-trans (fLe-maxR flA flU) e) (fLe-trans (fLe-maxR flA flU) lr)
        in TyAnn dl′ da′ du′ , either-right el (either-right ea (map-right (_,_ _) (map-right (TyAnn dl′ da′) eu))))
inferTypeF-complete-gen Γ (TyConv du _) bcU = inferTypeF-complete-gen Γ du bcU

@0 inferTypeF-complete
  : {rsig : Singleton sig}
    (Γ : Context α) {u : Term α} {A : Type α}
    (d : Γ ⊢ u ∶ A) → Subsites (Converts rsig) d
  → Σ[ fl₀ ∈ Fuel ]
      (∀ fl → fl₀ ≤F fl →
        Σ[ d' ∈ (Γ ⊢ u ∶ synthesis d) ]
          (runTCM (inferTypeF {{fl = fl}} Γ u) (MkTCEnv rsig fl) ≡ Right (synthesis d , d')))
inferTypeF-complete Γ d bc =
  let (fl₀ , ok) = inferTypeF-complete-gen Γ d bc
  in fl₀ , (λ fl le → ok fl fl le le)

-- The public checker additionally validates the actual synthesized type.
@0 inferType-complete
  : {rsig : Singleton sig}
    (Γ : Context α) {u : Term α} {A : Type α}
    (d : Γ ⊢ u ∶ A) → Subsites (Converts rsig) d
  → LevelSites (Converts rsig) Γ (typeSort (synthesis d))
  → (wf : WfType Γ (synthesis d)) → Sites (Converts rsig) wf
  → Σ[ fl₀ ∈ Fuel ]
      (∀ fl → fl₀ ≤F fl →
        Σ[ t ∈ (Γ ⊢ u ∶ synthesis d) ]
          (runTCM (inferType Γ u) (MkTCEnv rsig fl) ≡ Right (synthesis d , t)))
inferType-complete Γ d bc bl wf bw =
  let n , syn = inferTypeF-complete-gen Γ d bc
      m , form = formation-complete Γ (synthesis d) bl wf bw
  in maxFuel n m , (λ fl le →
    let l = fLe-trans (fLe-maxL n m) le
        t , et = syn fl fl l l
        w , ew = form fl (fLe-trans (fLe-maxR n m) le)
    in t , either-right (either-right et (either-right ew refl)) refl)

-- In this fragment the pre-conversion type is determined by the term.
-- The other derivation may use arbitrary final conversions.
@0 unique-synthesis : ∀ {Γ : Context α} {u a b}
  (d : Γ ⊢ u ∶ a) (e : Γ ⊢ u ∶ b) → BidirComplete d → synthesis d ≡ synthesis e
unique-synthesis (TyConv d _) e p = unique-synthesis d e p
unique-synthesis d (TyConv e _) p = unique-synthesis d e p
unique-synthesis TyTVar TyTVar _ = refl
unique-synthesis TyDef TyDef _ = refl
unique-synthesis (TyData _ _) (TyData _ _) _ = refl
unique-synthesis (TyRec _) (TyRec _) _ = refl
unique-synthesis (TyPi _ _ _ _) (TyPi _ _ _ _) _ = refl
unique-synthesis TyLevel TyLevel _ = refl
unique-synthesis TyLZero TyLZero _ = refl
unique-synthesis (TyLSuc _) (TyLSuc _) _ = refl
unique-synthesis (TyLMax _ _) (TyLMax _ _) _ = refl
unique-synthesis (TyPrimTy _) (TyPrimTy _) _ = refl
unique-synthesis (TyLit _) (TyLit _) _ = refl
unique-synthesis (TyType _) (TyType _) _ = refl
unique-synthesis (TyProp _) (TyProp _) _ = refl
unique-synthesis (TySSet _) (TySSet _) _ = refl
unique-synthesis TyInf TyInf _ = refl
unique-synthesis TyPropInf TyPropInf _ = refl
unique-synthesis TySSetInf TySSetInf _ = refl
unique-synthesis (TyAnn _ _ _) (TyAnn _ _ _) _ = refl
unique-synthesis (TyDataCon _) _ ()
unique-synthesis (TyRecCon _) _ ()
unique-synthesis (TyLam _) _ ()
unique-synthesis (TyApp _ _) _ ()
unique-synthesis (TyCase _ _ _ _) _ ()
unique-synthesis (TyProj _ _ _) _ ()
unique-synthesis (TyLet _ _) _ ()
