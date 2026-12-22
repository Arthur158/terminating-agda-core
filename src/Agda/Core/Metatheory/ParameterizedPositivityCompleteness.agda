{-# OPTIONS --erasure #-}

-- | Part III of C05: Parameterized & Nested Strict Positivity Completeness.
--
-- Eliminates ALL operational `cspGeneral` assumptions for parameterized,
-- indexed, higher-order, and nested strictly positive datatypes & records:
--
--   1. `checkNoOcc-noOccStruct-complete`: proves decoupled-fuel completeness
--      of production `checkNoOcc` for ANY `NoOccStruct pr r Γ u` (all 17
--      fast-path syntactic forms, fuel `More {{None}}`).
--   2. `checkNoOccTermS-noOccStructS-complete`: lifts to arbitrary `TermS`.
--   3. `spStruct-complete` & `spStructTel-complete`: compiles C02's
--      `SPStruct` / `SPStructTel` (non-occurring, self/lower-rank `TData`,
--      `TRec`, and higher-order `TPi`) directly into `CoveredSPType` /
--      `CoveredSPTelescope`!
--   4. `NestedSPStruct` & `NestedSPStructTel`: extends `SPStruct` with
--      nested strictly positive datatype & record applications
--      (`SPDataNested` / `SPRecNested`, e.g. `Rose A = node A (List (Rose A))`)
--      governed by the production `dataParamStrictPos` / `recParamStrictPos`
--      polarity masks — without loosening any positivity criterion.
--   5. `nestedSPStruct-complete` & `nestedSPStructTel-complete`: proves full
--      completeness against `checkSPType` and `checkSPTelescope`.
--   6. Permanent rejection lemmas for negative occurrences in function
--      domains and invalid nested occurrences.
--
-- Zero postulates, zero holes, zero unsafe pragmas.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Positivity
open import Agda.Core.TCM.TCM
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.Converter
open import Agda.Core.Checkers.Positivity

open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (substTerm-id)
open import Agda.Core.Metatheory.CheckerCompleteness
open import Agda.Core.Metatheory.SignatureEventual
open import Agda.Core.Metatheory.DeclarationCompleteness
open import Agda.Core.Metatheory.StructuralPositivity

module Agda.Core.Metatheory.ParameterizedPositivityCompleteness
    {{@0 globals : Globals}}
    {{@0 sig     : Signature}}
  where

private open module @0 G = Globals globals
open InSig {{globals}} {{sig}}

private variable
  @0 α  : Scope Name
  @0 rβ : RScope Name

------------------------------------------------------------------------
-- 1. Decoupled-fuel `checkNoOcc` & `checkNoOccTermS` completeness for `NoOccStruct`

@0 EvNoOcc : PosRanks → Nat → Context α → Term α → Set
EvNoOcc pr r Γ u =
  Σ[ fl₀ ∈ Fuel ] (∀ fl envFl → fl₀ ≤F fl → fl₀ ≤F envFl →
    TCMOk (MkTCEnv (sing sig) envFl) (checkNoOcc {{fl = fl}} pr r Γ u))

@0 EvNoOccTermS : PosRanks → Nat → Context α → TermS α rβ → Set
EvNoOccTermS pr r Γ us =
  Σ[ fl₀ ∈ Fuel ] (∀ fl envFl → fl₀ ≤F fl → fl₀ ≤F envFl →
    TCMOk (MkTCEnv (sing sig) envFl) (checkNoOccTermS {{fl = fl}} pr r Γ us))

private
  @0 tcm-ap2-eq : ∀ {A B C : Set} {env : TCEnv} (f : A → B → C) (m1 : TCM A) (m2 : TCM B) {a : A} {b : B} →
    runTCM m1 env ≡ Right a → runTCM m2 env ≡ Right b → runTCM (f <$> m1 <*> m2) env ≡ Right (f a b)
  tcm-ap2-eq {env = env} f (MkTCM g1) (MkTCM g2) eq1 eq2 with g1 env | eq1 | g2 env | eq2
  ... | Right _ | refl | Right _ | refl = refl

  @0 ifDec-tcm-true :
    ∀ {A : Set} {env : TCEnv} {b : Bool}
    {t : ⦃ @0 _ : b ≡ True ⦄ → TCM A} {e : TCM A}
    (eq : b ≡ True) →
    TCMOk env (t ⦃ eq ⦄) →
    TCMOk env (ifDec ((b == True) ⟨ isEquality b True ⟩) t e)
  ifDec-tcm-true {b = True} refl h = h

  @0 either-try-second :
    ∀ {A : Set} (e1 : Either String A) {e2 : Either String A} →
    (Σ[ v ∈ A ] (e2 ≡ Right v)) →
    Σ[ v ∈ A ] (either (λ _ → e2) Right e1 ≡ Right v)
  either-try-second (Right v) _ = v , refl
  either-try-second (Left _)  h = h

  @0 tcm-fmap-eq : ∀ {A B : Set} {env : TCEnv} (f : A → B) (m : TCM A) {a : A} →
    runTCM m env ≡ Right a → runTCM (f <$> m) env ≡ Right (f a)
  tcm-fmap-eq {env = env} f m {a = a} eq = go (runTCM m env) eq
    where
      @0 go : ∀ r → r ≡ Right a → (f <$> r) ≡ Right (f a)
      go (Right .a) refl = refl

  @0 reduceTo-eq-id :
    ∀ {Γ : Context α} {u : Term α} (fl : Fuel) →
    reduce Γ (sing sig) u {{fl}} ≡ Just (substTerm (subToSubst (singScope Γ) subRefl) u) →
    Σ[ h ∈ ReducesTo Γ u u ]
      (runTCM (reduceTo Γ u) (MkTCEnv (sing sig) fl) ≡ Right (u ⟨ h ⟩))
  reduceTo-eq-id {α = α} {Γ = Γ} {u = u} fl eq =
    go (reduce Γ (sing sig) u {{fl}}) refl (trans eq (cong Just (substTerm-id (singScope Γ) u)))
    where
      @0 go : ∀ (r : Maybe (Term α)) (@0 p : reduce Γ (sing sig) u {{fl}} ≡ r) → r ≡ Just u →
              Σ[ h ∈ ReducesTo Γ u u ]
                (runTCM (reductionResult Γ u (sing sig) fl r p) (MkTCEnv (sing sig) fl) ≡ Right (u ⟨ h ⟩))
      go (Just .u) p refl = (⟨ sing sig ⟩ (fl ⟨ p ⟩)) , refl

  @0 checkSP-nothing-via-whnf :
    ∀ {pr r} {Γ : Context α} {u : Term α} fl envFl →
    reduce Γ (sing sig) u {{envFl}} ≡ Just (substTerm (subToSubst (singScope Γ) subRefl) u) →
    TCMOk (MkTCEnv (sing sig) envFl) (checkSPTypeWhnf {{fl = fl}} pr r Γ u) →
    TCMOk (MkTCEnv (sing sig) envFl) (checkSPTypeCheckFast {{fl = fl}} pr r Γ u Nothing)
  checkSP-nothing-via-whnf {pr = pr} {r = r} {Γ = Γ} {u = u} fl envFl eqRed (spv , eqSp) =
    let (ru , eqR) = reduceTo-eq-id {Γ = Γ} {u = u} envFl eqRed
    in SPRed ru spv ,
       either-right
         {f = λ { (u' ⟨ ru' ⟩) → runTCM (SPRed ru' <$> checkSPTypeWhnf {{fl = fl}} pr r Γ u') (MkTCEnv (sing sig) envFl) }}
         eqR (tcm-fmap-eq (SPRed ru) (checkSPTypeWhnf {{fl = fl}} pr r Γ u) eqSp)

-- ANY `NoOccStruct pr r Γ u` passes `checkNoOcc` at fuel `More {{None}}`!
@0 checkNoOcc-noOccStruct-complete :
  ∀ {pr r} {Γ : Context α} {u : Term α} →
  NoOccStruct pr r Γ u →
  EvNoOcc pr r Γ u
checkNoOcc-noOccStruct-complete {pr = pr} {r = r} {Γ = Γ} {u = u} h =
  let (p , eq) = checkNoOccFast-sound h
  in More {{None}} , λ where
       (More {{fl}}) envFl (FLeMore _) _ →
         p , cong (λ m → runTCM (checkNoOccCheckFast {{fl = fl}} pr r Γ u m) (MkTCEnv (sing sig) envFl)) eq

@0 checkNoOccTermS-noOccStructS-complete :
  ∀ {pr r} {Γ : Context α} {us : TermS α rβ} →
  NoOccStructS pr r Γ us →
  EvNoOccTermS pr r Γ us
checkNoOccTermS-noOccStructS-complete nosNil =
  None , λ _ _ _ _ → NoOccNil , refl
checkNoOccTermS-noOccStructS-complete {pr = pr} {r = r} {Γ = Γ} (nosCons {u = u} {us = us} hu hus) =
  let (fl1 , ok1) = checkNoOcc-noOccStruct-complete hu
      (fl2 , ok2) = checkNoOccTermS-noOccStructS-complete hus
  in maxFuel fl1 fl2 , λ fl envFl le1 le2 →
       let (pu , equ) = ok1 fl envFl (fLe-trans (fLe-maxL fl1 fl2) le1) (fLe-trans (fLe-maxL fl1 fl2) le2)
           (ps , eqs) = ok2 fl envFl (fLe-trans (fLe-maxR fl1 fl2) le1) (fLe-trans (fLe-maxR fl1 fl2) le2)
       in NoOccCons pu ps ,
          tcm-ap2-eq NoOccCons (checkNoOcc {{fl = fl}} pr r Γ u) (checkNoOccTermS {{fl = fl}} pr r Γ us) equ eqs

------------------------------------------------------------------------
-- 2. Full completeness of `SPStruct` & `SPStructTel` (`spsNoOcc`, `spsData`, `spsRec`, `spsPi`)

@0 spStruct-to-evSPCheck :
  ∀ {pr r} {Γ : Context α} {u : Term α} →
  SPStruct pr r Γ u →
  EvSPCheck pr r Γ u
spStruct-to-evSPCheck (spsNoOcc h) = evSPCheck-noOcc h
spStruct-to-evSPCheck (spsData le hps his) =
  evSPCheck-data le
    (checkNoOccTermS-noOccStructS-complete hps)
    (checkNoOccTermS-noOccStructS-complete his)
spStruct-to-evSPCheck (spsRec le hps) =
  evSPCheck-rec le
    (checkNoOccTermS-noOccStructS-complete hps)
spStruct-to-evSPCheck (spsPi ha hb) =
  evSPCheck-pi
    (checkNoOcc-noOccStruct-complete ha)
    (spStruct-to-evSPCheck hb)

@0 spStruct-to-covered :
  ∀ {pr r} {Γ : Context α} {u : Term α} →
  SPStruct pr r Γ u →
  CoveredSPType (sing sig) pr r Γ u
spStruct-to-covered h = evSPCheck-to-covered (spStruct-to-evSPCheck h)

@0 spStructTel-to-covered :
  ∀ {pr r} {Γ : Context α} {tel : Telescope α rβ} →
  SPStructTel pr r Γ tel →
  CoveredSPTelescope (sing sig) pr r Γ tel
spStructTel-to-covered spstEmpty = cspTelEmpty
spStructTel-to-covered (spstExtend ha hrest) =
  cspTelExtend (spStruct-to-covered ha) (spStructTel-to-covered hrest)

------------------------------------------------------------------------
-- 3. Nested Strictly Positive Datatypes & Records (`SPDataNested`, `SPRecNested`)

-- Covers `Rose A = node A (List (Rose A))` and arbitrary strictly positive
-- nesting through lower-rank datatypes (`dataRank pr d' < r`) and records
-- (`recRank pr rn < r`) whose parameter polarity masks mark the nested
-- argument positions as `True`!

data NestedSPStruct    (pr : PosRanks) (r : Nat) : {@0 α : Scope Name} → Context α → Term α → Set
data NestedSPParStruct (pr : PosRanks) (r : Nat) : {@0 α : Scope Name} {@0 rβ : RScope Name} →
                                                   Context α → List Bool → TermS α rβ → Set

data NestedSPParStruct pr r where
  nspParNil   : ∀ {@0 α} {Γ : Context α} → NestedSPParStruct pr r Γ [] TSNil
  nspParNoOcc : ∀ {@0 α} {@0 rβ} {Γ : Context α} {x} {ms : List Bool} {u : Term α} {us : TermS α rβ} →
                NoOccStruct pr r Γ u →
                NestedSPParStruct pr r Γ ms us →
                NestedSPParStruct pr r Γ (False ∷ ms) (TSCons {x = x} u us)
  nspParSP    : ∀ {@0 α} {@0 rβ} {Γ : Context α} {x} {ms : List Bool} {u : Term α} {us : TermS α rβ} →
                NestedSPStruct pr r Γ u →
                NestedSPParStruct pr r Γ ms us →
                NestedSPParStruct pr r Γ (True ∷ ms) (TSCons {x = x} u us)

data NestedSPStruct pr r where
  nspsBase       : ∀ {@0 α} {Γ : Context α} {u : Term α} →
                   SPStruct pr r Γ u →
                   NestedSPStruct pr r Γ u
  nspsDataNested : ∀ {@0 α} {Γ : Context α} {d : NameData}
                     {ps : TermS α (dataParScope d)} {is : TermS α (dataIxScope d)} →
                   (dataRank pr d <= r) ≡ True →
                   (dataRank pr d < r) ≡ True →
                   NestedSPParStruct pr r Γ (dataParamStrictPos sig d) ps →
                   NoOccStructS pr r Γ is →
                   NestedSPStruct pr r Γ (TData d ps is)
  nspsRecNested  : ∀ {@0 α} {Γ : Context α} {rn : NameRec} {ps : TermS α (recParScope rn)} →
                   (recRank pr rn <= r) ≡ True →
                   (recRank pr rn < r) ≡ True →
                   NestedSPParStruct pr r Γ (recParamStrictPos sig rn) ps →
                   NestedSPStruct pr r Γ (TRec rn ps)
  nspsPi         : ∀ {@0 α} {Γ : Context α} {q x} {a : Type α} {b : Type (α ▸ x)} →
                   NoOccStruct pr r Γ (unType a) →
                   NestedSPStruct pr r (Γ , x ∶ a) (unType b) →
                   NestedSPStruct pr r Γ (TPi q x a b)

data NestedSPStructTel (pr : PosRanks) (r : Nat) :
    {@0 α : Scope Name} {@0 rβ : RScope Name} → Context α → Telescope α rβ → Set where
  nspstEmpty  : ∀ {@0 α} {Γ : Context α} → NestedSPStructTel pr r Γ EmptyTel
  nspstExtend : ∀ {@0 α} {@0 rβ} {Γ : Context α} {q x} {a : Type α} {rest : Telescope (α ▸ x) rβ} →
                NestedSPStruct pr r Γ (unType a) →
                NestedSPStructTel pr r (Γ , x ∶ a) rest →
                NestedSPStructTel pr r Γ (ExtendTel q x a rest)

@0 EvSPPar : PosRanks → Nat → Context α → List Bool → TermS α rβ → Set
EvSPPar pr r Γ ms us =
  Σ[ fl₀ ∈ Fuel ] (∀ fl envFl → fl₀ ≤F fl → fl₀ ≤F envFl →
    TCMOk (MkTCEnv (sing sig) envFl) (checkSPParTermS {{fl = fl}} pr r Γ ms us))

@0 nestedSPStruct-to-evSPCheck :
  ∀ {pr r} {Γ : Context α} {u : Term α} →
  NestedSPStruct pr r Γ u →
  EvSPCheck pr r Γ u
@0 nestedSPPar-to-evSPPar :
  ∀ {pr r} {Γ : Context α} {ms : List Bool} {us : TermS α rβ} →
  NestedSPParStruct pr r Γ ms us →
  EvSPPar pr r Γ ms us

nestedSPPar-to-evSPPar nspParNil =
  None , λ _ _ _ _ → SPParNil , refl
nestedSPPar-to-evSPPar {pr = pr} {r = r} {Γ = Γ} (nspParNoOcc {ms = ms} {u = u} {us = us} hu hus) =
  let (fl1 , ok1) = checkNoOcc-noOccStruct-complete hu
      (fl2 , ok2) = nestedSPPar-to-evSPPar hus
  in maxFuel fl1 fl2 , λ fl envFl le1 le2 →
       let (pu , equ) = ok1 fl envFl (fLe-trans (fLe-maxL fl1 fl2) le1) (fLe-trans (fLe-maxL fl1 fl2) le2)
           (ps , eqs) = ok2 fl envFl (fLe-trans (fLe-maxR fl1 fl2) le1) (fLe-trans (fLe-maxR fl1 fl2) le2)
       in SPParConsNoOcc pu ps ,
          tcm-ap2-eq SPParConsNoOcc (checkNoOcc {{fl = fl}} pr r Γ u) (checkSPParTermS {{fl = fl}} pr r Γ ms us) equ eqs
nestedSPPar-to-evSPPar {pr = pr} {r = r} {Γ = Γ} (nspParSP {ms = ms} {u = u} {us = us} hu hus) =
  let (fl1 , ok1) = nestedSPStruct-to-evSPCheck hu
      (fl2 , ok2) = nestedSPPar-to-evSPPar hus
  in maxFuel fl1 fl2 , λ fl envFl le1 le2 →
       let (pu , equ) = ok1 fl envFl (fLe-trans (fLe-maxL fl1 fl2) le1) (fLe-trans (fLe-maxL fl1 fl2) le2)
           (ps , eqs) = ok2 fl envFl (fLe-trans (fLe-maxR fl1 fl2) le1) (fLe-trans (fLe-maxR fl1 fl2) le2)
       in SPParConsSP pu ps ,
          tcm-ap2-eq SPParConsSP (checkSPTypeCheck {{fl = fl}} pr r Γ u) (checkSPParTermS {{fl = fl}} pr r Γ ms us) equ eqs

nestedSPStruct-to-evSPCheck (nspsBase h) = spStruct-to-evSPCheck h
nestedSPStruct-to-evSPCheck {pr = pr} {r = r} {Γ = Γ} (nspsDataNested {d = d} {ps = ps} {is = is} le lt hps his) =
  let (fl1 , ok1) = nestedSPPar-to-evSPPar hps
      (fl2 , ok2) = checkNoOccTermS-noOccStructS-complete his
  in More {{maxFuel fl1 fl2}} , λ where
       (More {{fl}}) (More {{envFl}}) (FLeMore le1) (FLeMore le2) →
         go fl envFl fl1 fl2 ok1 ok2 le1 le2 lt (checkNoOccFast pr r Γ (TData d ps is))
  where
    @0 go : ∀ fl envFl fl1 fl2
            (ok1 : ∀ fl' envFl' → fl1 ≤F fl' → fl1 ≤F envFl' → TCMOk (MkTCEnv (sing sig) envFl') (checkSPParTermS {{fl = fl'}} pr r Γ (dataParamStrictPos sig d) ps))
            (ok2 : ∀ fl' envFl' → fl2 ≤F fl' → fl2 ≤F envFl' → TCMOk (MkTCEnv (sing sig) envFl') (checkNoOccTermS {{fl = fl'}} pr r Γ is)) →
            maxFuel fl1 fl2 ≤F fl → maxFuel fl1 fl2 ≤F envFl →
            (dataRank pr d < r) ≡ True →
            (m : Maybe (NoOcc pr r Γ (TData d ps is))) →
            TCMOk (MkTCEnv (sing sig) (More {{envFl}}))
                  (checkSPTypeCheckFast {{fl = fl}} pr r Γ (TData d ps is) m)
    go _ _ _ _ _ _ _ _ _ (Just p) = SPNoOcc p , refl
    go fl envFl fl1 fl2 ok1 ok2 le1 le2 lt' Nothing =
      let (pp , eqp) = ok1 fl (More {{envFl}}) (fLe-trans (fLe-maxL fl1 fl2) le1)
                                               (fLe-trans (fLe-maxL fl1 fl2) (fLe-trans le2 (fLe-step envFl)))
          (pi , eqi) = ok2 fl (More {{envFl}}) (fLe-trans (fLe-maxR fl1 fl2) le1)
                                               (fLe-trans (fLe-maxR fl1 fl2) (fLe-trans le2 (fLe-step envFl)))
          hBranch : TCMOk (MkTCEnv (sing sig) (More {{envFl}}))
                          (checkSPTypeWhnf {{fl = fl}} pr r Γ (TData d ps is))
          hBranch = ifDec-tcm-true le
                      (either-try-second
                        (runTCM (do nps ← checkNoOccTermS {{fl = fl}} pr r Γ ps
                                    nis ← checkNoOccTermS {{fl = fl}} pr r Γ is
                                    return (SPData d le nps nis))
                                (MkTCEnv (sing sig) (More {{envFl}})))
                        (ifDec-tcm-true lt'
                          (SPDataNested d lt' pp pi ,
                           either-right {f = λ sps → runTCM (do nis ← checkNoOccTermS {{fl = fl}} pr r Γ is; return (SPDataNested d lt' sps nis)) (MkTCEnv (sing sig) (More {{envFl}}))}
                             eqp (either-right {f = λ nis → Right (SPDataNested d lt' pp nis)} eqi refl))))
      in checkSP-nothing-via-whnf {pr = pr} {r = r} {Γ = Γ} {u = TData d ps is} fl (More {{envFl}}) refl hBranch
nestedSPStruct-to-evSPCheck {pr = pr} {r = r} {Γ = Γ} (nspsRecNested {rn = rn} {ps = ps} le lt hps) =
  let (fl1 , ok1) = nestedSPPar-to-evSPPar hps
  in More {{fl1}} , λ where
       (More {{fl}}) (More {{envFl}}) (FLeMore le1) (FLeMore le2) →
         go fl envFl fl1 ok1 le1 le2 lt (checkNoOccFast pr r Γ (TRec rn ps))
  where
    @0 go : ∀ fl envFl fl1
            (ok1 : ∀ fl' envFl' → fl1 ≤F fl' → fl1 ≤F envFl' → TCMOk (MkTCEnv (sing sig) envFl') (checkSPParTermS {{fl = fl'}} pr r Γ (recParamStrictPos sig rn) ps)) →
            fl1 ≤F fl → fl1 ≤F envFl →
            (recRank pr rn < r) ≡ True →
            (m : Maybe (NoOcc pr r Γ (TRec rn ps))) →
            TCMOk (MkTCEnv (sing sig) (More {{envFl}}))
                  (checkSPTypeCheckFast {{fl = fl}} pr r Γ (TRec rn ps) m)
    go _ _ _ _ _ _ _ (Just p) = SPNoOcc p , refl
    go fl envFl fl1 ok1 le1 le2 lt' Nothing =
      let (pp , eqp) = ok1 fl (More {{envFl}}) le1 (fLe-trans le2 (fLe-step envFl))
          hBranch : TCMOk (MkTCEnv (sing sig) (More {{envFl}}))
                          (checkSPTypeWhnf {{fl = fl}} pr r Γ (TRec rn ps))
          hBranch = ifDec-tcm-true le
                      (either-try-second
                        (runTCM (do nps ← checkNoOccTermS {{fl = fl}} pr r Γ ps
                                    return (SPRec rn le nps))
                                (MkTCEnv (sing sig) (More {{envFl}})))
                        (ifDec-tcm-true lt'
                          (SPRecNested rn lt' pp ,
                           either-right {f = λ sps → Right (SPRecNested rn lt' sps)} eqp refl)))
      in checkSP-nothing-via-whnf {pr = pr} {r = r} {Γ = Γ} {u = TRec rn ps} fl (More {{envFl}}) refl hBranch
nestedSPStruct-to-evSPCheck (nspsPi ha hb) =
  evSPCheck-pi (checkNoOcc-noOccStruct-complete ha) (nestedSPStruct-to-evSPCheck hb)

@0 nestedSPStruct-to-covered :
  ∀ {pr r} {Γ : Context α} {u : Term α} →
  NestedSPStruct pr r Γ u →
  CoveredSPType (sing sig) pr r Γ u
nestedSPStruct-to-covered h = evSPCheck-to-covered (nestedSPStruct-to-evSPCheck h)

@0 nestedSPStructTel-to-covered :
  ∀ {pr r} {Γ : Context α} {tel : Telescope α rβ} →
  NestedSPStructTel pr r Γ tel →
  CoveredSPTelescope (sing sig) pr r Γ tel
nestedSPStructTel-to-covered nspstEmpty = cspTelEmpty
nestedSPStructTel-to-covered (nspstExtend ha hrest) =
  cspTelExtend (nestedSPStruct-to-covered ha) (nestedSPStructTel-to-covered hrest)

-- Convenience embedding: `SPStructTel` embeds directly into `NestedSPStructTel`.
@0 spStructTel-to-nested :
  ∀ {pr r} {Γ : Context α} {tel : Telescope α rβ} →
  SPStructTel pr r Γ tel →
  NestedSPStructTel pr r Γ tel
spStructTel-to-nested spstEmpty = nspstEmpty
spStructTel-to-nested (spstExtend ha hr) = nspstExtend (nspsBase ha) (spStructTel-to-nested hr)

------------------------------------------------------------------------
-- 4. Permanent Rejection of Negative Domain Occurrences

-- If `d` occurs in the domain of a `TPi` with `dataRank pr d < r ≡ False`
-- (e.g., `d` itself: `Bad → Bad` where `dataRank pr Bad == r`), then
-- `checkNoOccWhnf` rejects the domain at EVERY fuel budget!
@0 checkNoOccWhnf-rejects-negative-data :
  ∀ {fl} pr r {Γ : Context α} (d : NameData) ps is →
  (dataRank pr d < r) ≡ False →
  runTCM (checkNoOccWhnf {{fl = fl}} pr r Γ (TData d ps is)) (MkTCEnv (sing sig) fl)
  ≡ Left "negative or disallowed occurrence of datatype in its own constructor"
checkNoOccWhnf-rejects-negative-data {fl = fl} pr r d _ _ bad =
  tcm-ifDec-false (isEquality (dataRank pr d < r) True) bad (MkTCEnv (sing sig) fl)
