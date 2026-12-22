{-# OPTIONS --erasure #-}

-- | Part I of C05: General Dependent Telescope Completeness.
--
-- Develops reusable compositional coverage combinators for:
--   1. Atomic term inference & checking (`TVar`, `TDef`, `TLevel`, `TLZero`,
--      `TLSuc`, `TLMax`, `TPrimTy`, `TLit`, `TSort`, `TData`, `TRec`, `TPi`),
--   2. Well-formed types (`CoveredWfType`) and sorts (`CoveredSort`),
--   3. Sort subtyping (`CoveredSortLeq`: `Set₀ ≤ Set₀`, `Set ℓ ≤ Set ℓ`,
--      `Set₀ ≤ Set₁`, `Set ℓ ≤ Set (ℓ ⊔ ℓ')`, `Prop ≤ Set`, `Setω`),
--   4. General dependent telescopes (`StructuralTel → CoveredTelescope`)
--      and bounded telescopes (`StructuralBoundedTel → CoveredTelescopeBounded`),
--   5. Reusable parameter-telescope templates (`(A : Set₀)`, `(A B : Set₀)`,
--      `(A : Set₀) (x : A)`, `(A : Set₀) (B : A → Set₀)`, `(ℓ : Level) (A : Set ℓ)`).
--
-- Reuses `DependentCompleteness`, `ConstructorCompleteness`, `ConversionFragment`,
-- `LevelComparison`, and `ContextCompleteness` throughout.
-- Zero postulates, zero holes, zero unsafe pragmas.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.WellFormed
open import Agda.Core.TCM.TCM
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.Converter
open import Agda.Core.Checkers.TypeCheck
open import Agda.Core.Checkers.WellFormed

open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (substTerm-id)
open import Agda.Core.Metatheory.CheckerCompleteness
open import Agda.Core.Metatheory.CheckerAgreement using (Ordinary)
open import Agda.Core.Metatheory.LevelComparison as LC
open import Agda.Core.Metatheory.ConversionFragment as CF
open import Agda.Core.Metatheory.DependentCompleteness as DC
open import Agda.Core.Metatheory.ConstructorCompleteness as ConC
open import Agda.Core.Metatheory.SignatureEventual as SE
open import Agda.Core.Metatheory.ContextCompleteness

module Agda.Core.Metatheory.DependentTelescopeCompleteness
    {{@0 globals : Globals}}
    {{@0 sig     : Signature}}
  where

private open module @0 G = Globals globals
open SE.InSig {{globals}} {{sig}}

private variable
  @0 x y : Name
  @0 α   : Scope Name
  @0 rβ  : RScope Name

------------------------------------------------------------------------
-- 1. Atomic `DC.Infers` & `DC.Checks` combinators

@0 infVar : ∀ {rs : Singleton sig} {Γ : Context α} (v : NameIn α) →
            DC.Infers rs Γ (TVar v) (lookupVar Γ v)
infVar v = More {{None}} , λ where
  _ (More {{_}}) _ (FLeMore _) → TyTVar {x = v} , refl

@0 infDef : ∀ {rs : Singleton sig} {Γ : Context α} (f : NameIn defScope) →
            DC.Infers rs Γ (TDef f) (getType sig f)
infDef {rs = sing .sig} f = More {{None}} , λ where
  _ (More {{_}}) _ (FLeMore _) → tyDef' (getType sig f) refl , refl

@0 infLevel : ∀ {rs : Singleton sig} {Γ : Context α} →
              DC.Infers rs Γ TLevel (sortType levelSort)
infLevel = More {{None}} , λ where
  _ (More {{_}}) _ (FLeMore _) → TyLevel , refl

@0 infLZero : ∀ {rs : Singleton sig} {Γ : Context α} →
              DC.Infers rs Γ TLZero levelType
infLZero = More {{None}} , λ where
  _ (More {{_}}) _ (FLeMore _) → TyLZero , refl

@0 infLMax : ∀ {rs : Singleton sig} {Γ : Context α} {u v : Term α} →
             DC.Checks rs Γ u levelType →
             DC.Checks rs Γ v levelType →
             DC.Infers rs Γ (TLMax u v) levelType
infLMax (n1 , h1) (n2 , h2) =
  More {{maxFuel n1 n2}} , λ where
    i (More {{j}}) l (FLeMore r) →
      let (d1 , e1) = h1 i j (fLe-trans (fLe-maxL n1 n2) (fLe-trans (fLe-step (maxFuel n1 n2)) l))
                             (fLe-trans (fLe-maxL n1 n2) r)
          (d2 , e2) = h2 i j (fLe-trans (fLe-maxR n1 n2) (fLe-trans (fLe-step (maxFuel n1 n2)) l))
                             (fLe-trans (fLe-maxR n1 n2) r)
      in TyLMax d1 d2 , either-right e1 (either-right e2 refl)

@0 infPrimTy : ∀ {rs : Singleton sig} {Γ : Context α} (pt : PrimType) →
               DC.Infers rs Γ (TPrimTy pt) (sortType levelSort)
infPrimTy pt = More {{None}} , λ where
  _ (More {{_}}) _ (FLeMore _) → TyPrimTy pt , refl

@0 infLit : ∀ {rs : Singleton sig} {Γ : Context α} (lit : Literal) →
            DC.Infers rs Γ (TLit lit) (El levelSort (TPrimTy (litType lit)))
infLit lit = More {{None}} , λ where
  _ (More {{_}}) _ (FLeMore _) → TyLit lit , refl

@0 infSortProp : ∀ {rs : Singleton sig} {Γ : Context α} {u : Term α} →
                 DC.Checks rs Γ u levelType →
                 DC.Infers rs Γ (TSort (SProp u)) (sortType (STyp (TLSuc u)))
infSortProp (n , h) = More {{n}} , λ where
  i (More {{j}}) l (FLeMore r) →
    let (d , e) = h i j (fLe-trans (fLe-step n) l) r
    in TyProp d , either-right e refl

@0 infSortSSet : ∀ {rs : Singleton sig} {Γ : Context α} {u : Term α} →
                 DC.Checks rs Γ u levelType →
                 DC.Infers rs Γ (TSort (SSSet u)) (sortType (SSSet (TLSuc u)))
infSortSSet (n , h) = More {{n}} , λ where
  i (More {{j}}) l (FLeMore r) →
    let (d , e) = h i j (fLe-trans (fLe-step n) l) r
    in TySSet d , either-right e refl

@0 infSortInf : ∀ {rs : Singleton sig} {Γ : Context α} (n : Nat) →
                DC.Infers rs Γ (TSort (SInf n)) (sortType (SInf (1 + n)))
infSortInf _ = More {{None}} , λ where
  _ (More {{_}}) _ (FLeMore _) → TyInf , refl

-- Direct checking via `DC.check-at` + `CF.same` (fast syntactic equality).
@0 chkFast : ∀ {rs : Singleton sig} {Γ : Context α} {u : Term α} {a : Type α} →
             Ordinary u →
             DC.Infers rs Γ u a →
             synEqType a a ≡ Just (Erased refl) →
             DC.Checks rs Γ u a
chkFast ord inf eq = DC.check-at ord inf (CF.same eq)

@0 chkLZero : ∀ {rs : Singleton sig} {Γ : Context α} →
              DC.Checks rs Γ TLZero levelType
chkLZero = More {{None}} , λ where
  _ (More {{_}}) _ (FLeMore _) → TyConv TyLZero CTypeRefl , refl

@0 chkLSuc : ∀ {rs : Singleton sig} {Γ : Context α} {u : Term α} →
             DC.Checks rs Γ u levelType →
             DC.Checks rs Γ (TLSuc u) levelType
chkLSuc hu = chkFast tt (DC.successor hu) refl

@0 chkLMax : ∀ {rs : Singleton sig} {Γ : Context α} {u v : Term α} →
             DC.Checks rs Γ u levelType →
             DC.Checks rs Γ v levelType →
             DC.Checks rs Γ (TLMax u v) levelType
chkLMax hu hv = chkFast tt (infLMax hu hv) refl

@0 chkLevelVar : ∀ {rs : Singleton sig} {Γ : Context α} (v : NameIn α) →
                 lookupVar Γ v ≡ levelType →
                 DC.Checks rs Γ (TVar v) levelType
chkLevelVar {rs = rs} {Γ = Γ} v eq =
  DC.check-at tt (transport (λ a → DC.Infers rs Γ (TVar v) a) eq (infVar v)) (CF.same refl)

@0 chkVarEq : ∀ {rs : Singleton sig} {Γ : Context α} (v : NameIn α) {a : Type α} →
              lookupVar Γ v ≡ a →
              CF.Fragment Γ a a →
              DC.Checks rs Γ (TVar v) a
chkVarEq {rs = rs} {Γ = Γ} v eq frag =
  DC.check-at tt (transport (λ t → DC.Infers rs Γ (TVar v) t) eq (infVar v)) frag

@0 chkVarFast : ∀ {rs : Singleton sig} {Γ : Context α} (v : NameIn α) {a : Type α} →
                lookupVar Γ v ≡ a →
                synEqType a a ≡ Just (Erased refl) →
                DC.Checks rs Γ (TVar v) a
chkVarFast v eq seq = chkVarEq v eq (CF.same seq)

@0 chkDefFast : ∀ {rs : Singleton sig} {Γ : Context α} (f : NameIn defScope) {a : Type α} →
                getType sig f ≡ a →
                synEqType a a ≡ Just (Erased refl) →
                DC.Checks rs Γ (TDef f) a
chkDefFast {rs = rs} {Γ = Γ} f eq seq =
  DC.check-at tt (transport (λ t → DC.Infers rs Γ (TDef f) t) eq (infDef f)) (CF.same seq)

@0 chkLit : ∀ {rs : Singleton sig} {Γ : Context α} (lit : Literal) →
            DC.Checks rs Γ (TLit lit) (El levelSort (TPrimTy (litType lit)))
chkLit lit = chkFast tt (infLit lit) (go (litType lit))
  where
    @0 go : ∀ pt → synEqType (El levelSort (TPrimTy pt)) (El levelSort (TPrimTy pt)) ≡ Just (Erased refl)
    go PTWord64 = refl
    go PTChar   = refl
    go PTString = refl
    go PTFloat  = refl

------------------------------------------------------------------------
-- 2. Reusable `CoveredSort` and `CoveredWfType` combinators

@0 covCheck-of :
  ∀ {rs : Singleton sig} {Γ : Context α} {u : Term α} {a : Type α} →
  DC.Checks rs Γ u a →
  DC.Forms rs Γ a →
  DC.Checks rs Γ (annotationLevel (typeSort a)) levelType →
  CoveredCheck rs Γ u a
covCheck-of c f l = c , f , l

@0 covSort0 : ∀ {rs : Singleton sig} {Γ : Context α} →
              CoveredSort rs Γ (STyp TLZero)
covSort0 = chkLZero , chkFast tt infLevel refl , chkLZero

@0 covSort1 : ∀ {rs : Singleton sig} {Γ : Context α} →
              CoveredSort rs Γ (STyp (TLSuc TLZero))
covSort1 = chkLSuc chkLZero , chkFast tt infLevel refl , chkLZero

@0 covSortTyp : ∀ {rs : Singleton sig} {Γ : Context α} {l : Term α} →
                DC.Checks rs Γ l levelType →
                CoveredSort rs Γ (STyp l)
covSortTyp hl = hl , chkFast tt infLevel refl , chkLZero

@0 covSortProp : ∀ {rs : Singleton sig} {Γ : Context α} {l : Term α} →
                 DC.Checks rs Γ l levelType →
                 CoveredSort rs Γ (SProp l)
covSortProp hl = hl , chkFast tt infLevel refl , chkLZero

@0 covSortInf : ∀ {rs : Singleton sig} {Γ : Context α} (n : Nat) →
                CoveredSort rs Γ (SInf n)
covSortInf _ = tt

private
  @0 synEqType-mk : ∀ {s : Sort α} {u : Term α} →
                    synEqSort s s ≡ Just (Erased refl) →
                    synEqTerm u u ≡ Just (Erased refl) →
                    synEqType (El s u) (El s u) ≡ Just (Erased refl)
  synEqType-mk hs hu rewrite hs | hu = refl

  @0 synEqTerm-suc : ∀ {t : Term α} → synEqTerm t t ≡ Just (Erased refl) →
                     synEqTerm (TLSuc t) (TLSuc t) ≡ Just (Erased refl)
  synEqTerm-suc {t = t} h with synEqTerm t t | h
  ... | Just (Erased refl) | refl = refl

  @0 synEqSort-typ : ∀ {t : Term α} → synEqTerm t t ≡ Just (Erased refl) →
                     synEqSort (STyp t) (STyp t) ≡ Just (Erased refl)
  synEqSort-typ {t = t} h with synEqTerm t t | h
  ... | Just (Erased refl) | refl = refl

  @0 synEqTerm-sort : ∀ {s : Sort α} → synEqSort s s ≡ Just (Erased refl) →
                      synEqTerm (TSort s) (TSort s) ≡ Just (Erased refl)
  synEqTerm-sort {s = s} h with synEqSort s s | h
  ... | Just (Erased refl) | refl = refl

-- `annotationLevel` of `sortType s`:
@0 chkSortTypForm : ∀ {rs : Singleton sig} {Γ : Context α} {l : Term α} →
                    DC.Checks rs Γ l levelType →
                    synEqTerm l l ≡ Just (Erased refl) →
                    DC.Forms rs Γ (sortType (STyp l))
chkSortTypForm hl eql =
  chkFast tt (DC.universe hl)
    (synEqType-mk (synEqSort-typ (synEqTerm-suc (synEqTerm-suc eql)))
                  (synEqTerm-sort (synEqSort-typ (synEqTerm-suc eql))))

@0 covWfSet0 : ∀ {rs : Singleton sig} {Γ : Context α} →
               CoveredWfType rs Γ (El (STyp (TLSuc TLZero)) (TSort (STyp TLZero)))
covWfSet0 =
  chkFast tt (DC.universe chkLZero) refl
  , chkSortTypForm (chkLSuc chkLZero) refl
  , chkLSuc (chkLSuc chkLZero)

@0 covWfSet1 : ∀ {rs : Singleton sig} {Γ : Context α} →
               CoveredWfType rs Γ (El (STyp (TLSuc (TLSuc TLZero))) (TSort (STyp (TLSuc TLZero))))
covWfSet1 =
  chkFast tt (DC.universe (chkLSuc chkLZero)) refl
  , chkSortTypForm (chkLSuc (chkLSuc chkLZero)) refl
  , chkLSuc (chkLSuc (chkLSuc chkLZero))

@0 covWfSetL : ∀ {rs : Singleton sig} {Γ : Context α} {l : Term α} →
               DC.Checks rs Γ l levelType →
               synEqTerm l l ≡ Just (Erased refl) →
               CoveredWfType rs Γ (El (STyp (TLSuc l)) (TSort (STyp l)))
covWfSetL hl eql =
  chkSortTypForm hl eql
  , chkSortTypForm (chkLSuc hl) (go eql)
  , chkLSuc (chkLSuc hl)
  where
    @0 go : ∀ {t : Term α} → synEqTerm t t ≡ Just (Erased refl) →
            synEqTerm (TLSuc t) (TLSuc t) ≡ Just (Erased refl)
    go eq rewrite eq = refl

@0 covWfLevel : ∀ {rs : Singleton sig} {Γ : Context α} →
                CoveredWfType rs Γ levelType
covWfLevel =
  chkFast tt infLevel refl
  , chkSortTypForm chkLZero refl
  , chkLSuc chkLZero

@0 covWfPrimTy : ∀ {rs : Singleton sig} {Γ : Context α} (pt : PrimType) →
                 CoveredWfType rs Γ (El (STyp TLZero) (TPrimTy pt))
covWfPrimTy pt =
  chkFast tt (infPrimTy pt) refl
  , chkSortTypForm chkLZero refl
  , chkLSuc chkLZero

@0 covWfVarSet0 : ∀ {rs : Singleton sig} {Γ : Context α} (v : NameIn α) →
                  lookupVar Γ v ≡ El (STyp (TLSuc TLZero)) (TSort (STyp TLZero)) →
                  CoveredWfType rs Γ (El (STyp TLZero) (TVar v))
covWfVarSet0 v eq =
  chkVarFast v eq refl
  , chkSortTypForm chkLZero refl
  , chkLSuc chkLZero

@0 covWfVarSetL : ∀ {rs : Singleton sig} {Γ : Context α} (v : NameIn α) {l : Term α} →
                  lookupVar Γ v ≡ El (STyp (TLSuc l)) (TSort (STyp l)) →
                  DC.Checks rs Γ l levelType →
                  synEqTerm l l ≡ Just (Erased refl) →
                  CoveredWfType rs Γ (El (STyp l) (TVar v))
covWfVarSetL v eq hl eql =
  chkVarFast v eq
    (synEqType-mk (synEqSort-typ (synEqTerm-suc eql)) (synEqTerm-sort (synEqSort-typ eql)))
  , chkSortTypForm hl eql
  , chkLSuc hl

-- ANY parameterized and/or indexed datatype application `TData d ps ix` at `Set₀`!
@0 covWfData0 : ∀ {rs : Singleton sig} {Γ : Context α} {d : NameData}
                  {ps : TermS α (dataParScope d)} {ix : TermS α (dataIxScope d)} →
                instDataSort (sigData sig d) ps ≡ STyp TLZero →
                ConC.Spine rs Γ ps (instDataParTel (sigData sig d)) →
                ConC.Spine rs Γ ix (instDataIxTel (sigData sig d) ps) →
                CoveredWfType rs Γ (El (STyp TLZero) (TData d ps ix))
covWfData0 {rs = rs} {Γ = Γ} {d = d} {ps = ps} {ix = ix} eqS hps hix =
  let inf : DC.Infers rs Γ (TData d ps ix) (sortType (STyp TLZero))
      inf = transport (λ s → DC.Infers rs Γ (TData d ps ix) (sortType s)) eqS (ConC.family hps hix)
  in chkFast tt inf refl
   , chkSortTypForm chkLZero refl
   , chkLSuc chkLZero

-- ANY parameterized and/or indexed datatype application `TData d ps ix` at arbitrary `Set l`!
@0 covWfDataL : ∀ {rs : Singleton sig} {Γ : Context α} {d : NameData}
                  {ps : TermS α (dataParScope d)} {ix : TermS α (dataIxScope d)} {l : Term α} →
                instDataSort (sigData sig d) ps ≡ STyp l →
                DC.Checks rs Γ l levelType →
                synEqTerm l l ≡ Just (Erased refl) →
                ConC.Spine rs Γ ps (instDataParTel (sigData sig d)) →
                ConC.Spine rs Γ ix (instDataIxTel (sigData sig d) ps) →
                CoveredWfType rs Γ (El (STyp l) (TData d ps ix))
covWfDataL {rs = rs} {Γ = Γ} {d = d} {ps = ps} {ix = ix} {l = l} eqS hl eql hps hix =
  let inf : DC.Infers rs Γ (TData d ps ix) (sortType (STyp l))
      inf = transport (λ s → DC.Infers rs Γ (TData d ps ix) (sortType s)) eqS (ConC.family hps hix)
  in chkFast tt inf (synEqType-mk (synEqSort-typ (synEqTerm-suc eql)) (synEqTerm-sort (synEqSort-typ eql)))
   , chkSortTypForm hl eql
   , chkLSuc hl

-- ANY parameterized record type `TRec r ps` at `Set₀`!
@0 covWfRec0 : ∀ {rs : Singleton sig} {Γ : Context α} {r : NameRec}
                 {ps : TermS α (recParScope r)} →
               instRecSort (sigRecs sig r) ps ≡ STyp TLZero →
               ConC.Spine rs Γ ps (instRecParTel (sigRecs sig r)) →
               CoveredWfType rs Γ (El (STyp TLZero) (TRec r ps))
covWfRec0 {rs = rs} {Γ = Γ} {r = r} {ps = ps} eqS hps =
  let inf : DC.Infers rs Γ (TRec r ps) (sortType (STyp TLZero))
      inf = transport (λ s → DC.Infers rs Γ (TRec r ps) (sortType s)) eqS (ConC.record-type hps)
  in chkFast tt inf refl
   , chkSortTypForm chkLZero refl
   , chkLSuc chkLZero

-- ANY dependent product `TPi q x a b` at `Set₀ → Set₀` or arbitrary `Set l`!
@0 covWfPi00 : ∀ {rs : Singleton sig} {Γ : Context α} {q} {x : Name}
                 {u : Term α} {v : Term (α ▸ x)} →
               CoveredWfType rs Γ (El (STyp TLZero) u) →
               CoveredWfType rs (Γ , x ∶ El (STyp TLZero) u) (El (STyp TLZero) v) →
               CoveredWfType rs Γ (El (STyp TLZero) (TPi q x (El (STyp TLZero) u) (El (STyp TLZero) v)))
covWfPi00 {rs = rs} {Γ = Γ} {q = q} {x = x} {u = u} {v = v} ca cb =
  let inf = DC.function chkLZero chkLZero (fst ca) (fst cb)
      -- `piSort (STyp TLZero) (STyp TLZero) = STyp (TLMax TLZero TLZero)` reduces to `STyp TLZero`!
      redMax : ReducesTo Γ (TLMax TLZero TLZero) (TLMax TLZero TLZero)
      redMax = ⟨ rs ⟩ (More {{None}} ⟨ refl ⟩)
      redZero : ReducesTo Γ TLZero TLZero
      redZero = ⟨ rs ⟩ (More {{None}} ⟨ refl ⟩)
      sp1 : LC.SortPath Γ (STyp (TLMax TLZero TLZero)) (STyp TLZero)
      sp1 = LC.types (LC.maximum-of redMax (LC.bottom redZero (LC.at-zero redZero)) (LC.bottom redZero (LC.at-zero redZero)))
                   (LC.bottom redZero (LC.left-max redMax (LC.at-zero redZero)))
      sp2 : LC.SortPath Γ (STyp (TLSuc (TLMax TLZero TLZero))) (STyp (TLSuc TLZero))
      sp2 = LC.types (LC.successor (⟨ rs ⟩ (More {{None}} ⟨ refl ⟩))
                     (LC.maximum-of redMax
                       (LC.bottom redZero (LC.consume (⟨ rs ⟩ (More {{None}} ⟨ refl ⟩)) (LC.at-zero redZero)))
                       (LC.bottom redZero (LC.consume (⟨ rs ⟩ (More {{None}} ⟨ refl ⟩)) (LC.at-zero redZero)))))
                   (LC.successor (⟨ rs ⟩ (More {{None}} ⟨ refl ⟩))
                     (LC.bottom redZero (LC.consume (⟨ rs ⟩ (More {{None}} ⟨ refl ⟩)) (LC.left-max redMax (LC.at-zero redZero)))))
      frag : CF.Fragment Γ (sortType (STyp (TLMax TLZero TLZero))) (sortType (STyp TLZero))
      frag = CF.universe sp2 sp1 (⟨ rs ⟩ (More {{None}} ⟨ refl ⟩)) (⟨ rs ⟩ (More {{None}} ⟨ refl ⟩))
  in DC.check-at tt inf frag
   , chkSortTypForm chkLZero refl
   , chkLSuc chkLZero

-- Dependent product `(x : A) → Set₀` (e.g. `B : A → Set₀` in `Sigma`!) has sort `Set₁`!
@0 covWfPi01 : ∀ {rs : Singleton sig} {Γ : Context α} {q} {x : Name}
                 {u : Term α} {v : Term (α ▸ x)} →
               CoveredWfType rs Γ (El (STyp TLZero) u) →
               CoveredWfType rs (Γ , x ∶ El (STyp TLZero) u) (El (STyp (TLSuc TLZero)) v) →
               CoveredWfType rs Γ (El (STyp (TLSuc TLZero)) (TPi q x (El (STyp TLZero) u) (El (STyp (TLSuc TLZero)) v)))
covWfPi01 {rs = rs} {Γ = Γ} {q = q} {x = x} {u = u} {v = v} ca cb =
  let inf = DC.function chkLZero (chkLSuc chkLZero) (fst ca) (fst cb)
      redZero : ReducesTo Γ TLZero TLZero
      redZero = ⟨ rs ⟩ (More {{None}} ⟨ refl ⟩)
      redOne : ReducesTo Γ (TLSuc TLZero) (TLSuc TLZero)
      redOne = ⟨ rs ⟩ (More {{None}} ⟨ refl ⟩)
      redMax : ReducesTo Γ (TLMax TLZero (TLSuc TLZero)) (TLMax TLZero (TLSuc TLZero))
      redMax = ⟨ rs ⟩ (More {{None}} ⟨ refl ⟩)
      sp1 : LC.SortPath Γ (STyp (TLMax TLZero (TLSuc TLZero))) (STyp (TLSuc TLZero))
      sp1 = LC.types
              (LC.maximum-of redMax
                (LC.bottom redZero (LC.at-suc redOne))
                (LC.successor redOne (LC.bottom redZero (LC.consume redOne (LC.at-zero redZero)))))
              (LC.successor redOne (LC.bottom redZero (LC.right-max redMax (LC.consume redOne (LC.at-zero redZero)))))
      redSucMax : ReducesTo Γ (TLSuc (TLMax TLZero (TLSuc TLZero))) (TLSuc (TLMax TLZero (TLSuc TLZero)))
      redSucMax = ⟨ rs ⟩ (More {{None}} ⟨ refl ⟩)
      redTwo : ReducesTo Γ (TLSuc (TLSuc TLZero)) (TLSuc (TLSuc TLZero))
      redTwo = ⟨ rs ⟩ (More {{None}} ⟨ refl ⟩)
      sp2 : LC.SortPath Γ (STyp (TLSuc (TLMax TLZero (TLSuc TLZero)))) (STyp (TLSuc (TLSuc TLZero)))
      sp2 = LC.types
              (LC.successor redSucMax
                (LC.maximum-of redMax
                  (LC.bottom redZero (LC.consume redTwo (LC.at-suc redOne)))
                  (LC.successor redOne (LC.bottom redZero (LC.consume redTwo (LC.consume redOne (LC.at-zero redZero)))))))
              (LC.successor redTwo
                (LC.successor redOne
                  (LC.bottom redZero (LC.consume redSucMax (LC.right-max redMax (LC.consume redOne (LC.at-zero redZero)))))))
      frag : CF.Fragment Γ (sortType (STyp (TLMax TLZero (TLSuc TLZero)))) (sortType (STyp (TLSuc TLZero)))
      frag = CF.universe sp2 sp1 (⟨ rs ⟩ (More {{None}} ⟨ refl ⟩)) (⟨ rs ⟩ (More {{None}} ⟨ refl ⟩))
  in DC.check-at tt inf frag
   , chkSortTypForm (chkLSuc chkLZero) refl
   , chkLSuc (chkLSuc chkLZero)

-- Polymorphic product `(A : Set₀) → B` (domain at `Set₁`, codomain at `Set₀` → result at `Set₁`!)
@0 covWfPi10 : ∀ {rs : Singleton sig} {Γ : Context α} {q} {x : Name}
                 {u : Term α} {v : Term (α ▸ x)} →
               CoveredWfType rs Γ (El (STyp (TLSuc TLZero)) u) →
               CoveredWfType rs (Γ , x ∶ El (STyp (TLSuc TLZero)) u) (El (STyp TLZero) v) →
               CoveredWfType rs Γ (El (STyp (TLSuc TLZero)) (TPi q x (El (STyp (TLSuc TLZero)) u) (El (STyp TLZero) v)))
covWfPi10 {rs = rs} {Γ = Γ} {q = q} {x = x} {u = u} {v = v} ca cb =
  let inf = DC.function (chkLSuc chkLZero) chkLZero (fst ca) (fst cb)
      redZero : ReducesTo Γ TLZero TLZero
      redZero = ⟨ rs ⟩ (More {{None}} ⟨ refl ⟩)
      redOne : ReducesTo Γ (TLSuc TLZero) (TLSuc TLZero)
      redOne = ⟨ rs ⟩ (More {{None}} ⟨ refl ⟩)
      redMax : ReducesTo Γ (TLMax (TLSuc TLZero) TLZero) (TLMax (TLSuc TLZero) TLZero)
      redMax = ⟨ rs ⟩ (More {{None}} ⟨ refl ⟩)
      sp1 : LC.SortPath Γ (STyp (TLMax (TLSuc TLZero) TLZero)) (STyp (TLSuc TLZero))
      sp1 = LC.types
              (LC.maximum-of redMax
                (LC.successor redOne (LC.bottom redZero (LC.consume redOne (LC.at-zero redZero))))
                (LC.bottom redZero (LC.at-suc redOne)))
              (LC.successor redOne (LC.bottom redZero (LC.left-max redMax (LC.consume redOne (LC.at-zero redZero)))))
      redSucMax : ReducesTo Γ (TLSuc (TLMax (TLSuc TLZero) TLZero)) (TLSuc (TLMax (TLSuc TLZero) TLZero))
      redSucMax = ⟨ rs ⟩ (More {{None}} ⟨ refl ⟩)
      redTwo : ReducesTo Γ (TLSuc (TLSuc TLZero)) (TLSuc (TLSuc TLZero))
      redTwo = ⟨ rs ⟩ (More {{None}} ⟨ refl ⟩)
      sp2 : LC.SortPath Γ (STyp (TLSuc (TLMax (TLSuc TLZero) TLZero))) (STyp (TLSuc (TLSuc TLZero)))
      sp2 = LC.types
              (LC.successor redSucMax
                (LC.maximum-of redMax
                  (LC.successor redOne (LC.bottom redZero (LC.consume redTwo (LC.consume redOne (LC.at-zero redZero)))))
                  (LC.bottom redZero (LC.consume redTwo (LC.at-suc redOne)))))
              (LC.successor redTwo
                (LC.successor redOne
                  (LC.bottom redZero (LC.consume redSucMax (LC.left-max redMax (LC.consume redOne (LC.at-zero redZero)))))))
      frag : CF.Fragment Γ (sortType (STyp (TLMax (TLSuc TLZero) TLZero))) (sortType (STyp (TLSuc TLZero)))
      frag = CF.universe sp2 sp1 (⟨ rs ⟩ (More {{None}} ⟨ refl ⟩)) (⟨ rs ⟩ (More {{None}} ⟨ refl ⟩))
  in DC.check-at tt inf frag
   , chkSortTypForm (chkLSuc chkLZero) refl
   , chkLSuc (chkLSuc chkLZero)

-- Polymorphic product `(A : Set₀) → (B : Set₀) → ...` (both at `Set₁` → result at `Set₁`!)
@0 covWfPi11 : ∀ {rs : Singleton sig} {Γ : Context α} {q} {x : Name}
                 {u : Term α} {v : Term (α ▸ x)} →
               CoveredWfType rs Γ (El (STyp (TLSuc TLZero)) u) →
               CoveredWfType rs (Γ , x ∶ El (STyp (TLSuc TLZero)) u) (El (STyp (TLSuc TLZero)) v) →
               CoveredWfType rs Γ (El (STyp (TLSuc TLZero)) (TPi q x (El (STyp (TLSuc TLZero)) u) (El (STyp (TLSuc TLZero)) v)))
covWfPi11 {rs = rs} {Γ = Γ} {q = q} {x = x} {u = u} {v = v} ca cb =
  let inf = DC.function (chkLSuc chkLZero) (chkLSuc chkLZero) (fst ca) (fst cb)
      redZero : ReducesTo Γ TLZero TLZero
      redZero = ⟨ rs ⟩ (More {{None}} ⟨ refl ⟩)
      redOne : ReducesTo Γ (TLSuc TLZero) (TLSuc TLZero)
      redOne = ⟨ rs ⟩ (More {{None}} ⟨ refl ⟩)
      redMax : ReducesTo Γ (TLMax (TLSuc TLZero) (TLSuc TLZero)) (TLMax (TLSuc TLZero) (TLSuc TLZero))
      redMax = ⟨ rs ⟩ (More {{None}} ⟨ refl ⟩)
      sp1 : LC.SortPath Γ (STyp (TLMax (TLSuc TLZero) (TLSuc TLZero))) (STyp (TLSuc TLZero))
      sp1 = LC.types
              (LC.maximum-of redMax
                (LC.successor redOne (LC.bottom redZero (LC.consume redOne (LC.at-zero redZero))))
                (LC.successor redOne (LC.bottom redZero (LC.consume redOne (LC.at-zero redZero)))))
              (LC.successor redOne (LC.bottom redZero (LC.left-max redMax (LC.consume redOne (LC.at-zero redZero)))))
      redSucMax : ReducesTo Γ (TLSuc (TLMax (TLSuc TLZero) (TLSuc TLZero))) (TLSuc (TLMax (TLSuc TLZero) (TLSuc TLZero)))
      redSucMax = ⟨ rs ⟩ (More {{None}} ⟨ refl ⟩)
      redTwo : ReducesTo Γ (TLSuc (TLSuc TLZero)) (TLSuc (TLSuc TLZero))
      redTwo = ⟨ rs ⟩ (More {{None}} ⟨ refl ⟩)
      sp2 : LC.SortPath Γ (STyp (TLSuc (TLMax (TLSuc TLZero) (TLSuc TLZero)))) (STyp (TLSuc (TLSuc TLZero)))
      sp2 = LC.types
              (LC.successor redSucMax
                (LC.maximum-of redMax
                  (LC.successor redOne (LC.bottom redZero (LC.consume redTwo (LC.consume redOne (LC.at-zero redZero)))))
                  (LC.successor redOne (LC.bottom redZero (LC.consume redTwo (LC.consume redOne (LC.at-zero redZero)))))))
              (LC.successor redTwo
                (LC.successor redOne
                  (LC.bottom redZero (LC.consume redSucMax (LC.left-max redMax (LC.consume redOne (LC.at-zero redZero)))))))
      frag : CF.Fragment Γ (sortType (STyp (TLMax (TLSuc TLZero) (TLSuc TLZero)))) (sortType (STyp (TLSuc TLZero)))
      frag = CF.universe sp2 sp1 (⟨ rs ⟩ (More {{None}} ⟨ refl ⟩)) (⟨ rs ⟩ (More {{None}} ⟨ refl ⟩))
  in DC.check-at tt inf frag
   , chkSortTypForm (chkLSuc chkLZero) refl
   , chkLSuc (chkLSuc chkLZero)

------------------------------------------------------------------------
-- 3. Reusable `CoveredSortLeq` combinators

@0 sortLeq-zero : ∀ {Γ : Context α} → CoveredSortLeq Γ (STyp TLZero) (STyp TLZero)
sortLeq-zero =
  LC.bottom (⟨ sing sig ⟩ (More {{None}} ⟨ refl ⟩))
            (LC.at-zero (⟨ sing sig ⟩ (More {{None}} ⟨ refl ⟩)))

@0 sortLeq-zero-suc : ∀ {Γ : Context α} {l : Term α} →
                      CoveredSortLeq Γ (STyp TLZero) (STyp (TLSuc l))
sortLeq-zero-suc =
  LC.bottom (⟨ sing sig ⟩ (More {{None}} ⟨ refl ⟩))
            (LC.at-suc (⟨ sing sig ⟩ (More {{None}} ⟨ refl ⟩)))

@0 sortLeq-var-refl : ∀ {Γ : Context α} (v : NameIn α) →
                      lookupLet Γ (proj₂ v) ≡ Nothing →
                      CoveredSortLeq Γ (STyp (TVar v)) (STyp (TVar v))
sortLeq-var-refl {Γ = Γ} v hNoLet =
  let redV : ReducesTo Γ (TVar v) (TVar v)
      redV = ⟨ sing sig ⟩ (More {{None}} ⟨ go ⟩)
  in LC.free redV (LC.at-self redV hNoLet)
  where
    @0 go : reduce Γ (sing sig) (TVar v) {{More {{None}}}} ≡ Just (TVar v)
    go rewrite hNoLet = cong Just (substTerm-id (singScope Γ) (TVar v))

@0 sortLeq-prop0-typ0 : ∀ {Γ : Context α} → CoveredSortLeq Γ (SProp TLZero) (STyp TLZero)
sortLeq-prop0-typ0 = sortLeq-zero

@0 sortLeq-typ-inf : ∀ {Γ : Context α} {l : Term α} {n : Nat} →
                     CoveredSortLeq Γ (STyp l) (SInf n)
sortLeq-typ-inf = tt

------------------------------------------------------------------------
-- 4. Structural Telescope Predicates (`StructuralTel`, `StructuralBoundedTel`)

data StructuralTel (rs : Singleton sig) :
    {@0 α : Scope Name} {@0 rβ : RScope Name} → Context α → Telescope α rβ → Set where
  stEmpty  : ∀ {Γ : Context α} → StructuralTel rs Γ EmptyTel
  stSet0   : ∀ {Γ : Context α} {q x} {rest : Telescope (α ▸ x) rβ} →
             StructuralTel rs (Γ , x ∶ El (STyp (TLSuc TLZero)) (TSort (STyp TLZero))) rest →
             StructuralTel rs Γ (ExtendTel q x (El (STyp (TLSuc TLZero)) (TSort (STyp TLZero))) rest)
  stSet1   : ∀ {Γ : Context α} {q x} {rest : Telescope (α ▸ x) rβ} →
             StructuralTel rs (Γ , x ∶ El (STyp (TLSuc (TLSuc TLZero))) (TSort (STyp (TLSuc TLZero)))) rest →
             StructuralTel rs Γ (ExtendTel q x (El (STyp (TLSuc (TLSuc TLZero))) (TSort (STyp (TLSuc TLZero)))) rest)
  stLevel  : ∀ {Γ : Context α} {q x} {rest : Telescope (α ▸ x) rβ} →
             StructuralTel rs (Γ , x ∶ levelType) rest →
             StructuralTel rs Γ (ExtendTel q x levelType rest)
  stPrimTy : ∀ {Γ : Context α} {q x pt} {rest : Telescope (α ▸ x) rβ} →
             StructuralTel rs (Γ , x ∶ El (STyp TLZero) (TPrimTy pt)) rest →
             StructuralTel rs Γ (ExtendTel q x (El (STyp TLZero) (TPrimTy pt)) rest)
  stVarSet0 : ∀ {Γ : Context α} {q x} (v : NameIn α) {rest : Telescope (α ▸ x) rβ} →
              lookupVar Γ v ≡ El (STyp (TLSuc TLZero)) (TSort (STyp TLZero)) →
              StructuralTel rs (Γ , x ∶ El (STyp TLZero) (TVar v)) rest →
              StructuralTel rs Γ (ExtendTel q x (El (STyp TLZero) (TVar v)) rest)
  stData0  : ∀ {Γ : Context α} {q x} {d : NameData}
               {ps : TermS α (dataParScope d)} {ix : TermS α (dataIxScope d)}
               {rest : Telescope (α ▸ x) rβ} →
             instDataSort (sigData sig d) ps ≡ STyp TLZero →
             ConC.Spine rs Γ ps (instDataParTel (sigData sig d)) →
             ConC.Spine rs Γ ix (instDataIxTel (sigData sig d) ps) →
             StructuralTel rs (Γ , x ∶ El (STyp TLZero) (TData d ps ix)) rest →
             StructuralTel rs Γ (ExtendTel q x (El (STyp TLZero) (TData d ps ix)) rest)
  stRec0   : ∀ {Γ : Context α} {q x} {r : NameRec} {ps : TermS α (recParScope r)}
               {rest : Telescope (α ▸ x) rβ} →
             instRecSort (sigRecs sig r) ps ≡ STyp TLZero →
             ConC.Spine rs Γ ps (instRecParTel (sigRecs sig r)) →
             StructuralTel rs (Γ , x ∶ El (STyp TLZero) (TRec r ps)) rest →
             StructuralTel rs Γ (ExtendTel q x (El (STyp TLZero) (TRec r ps)) rest)
  stPi00   : ∀ {Γ : Context α} {q x qp xp} {u : Term α} {v : Term (α ▸ xp)}
               {rest : Telescope (α ▸ x) rβ} →
             CoveredWfType rs Γ (El (STyp TLZero) u) →
             CoveredWfType rs (Γ , xp ∶ El (STyp TLZero) u) (El (STyp TLZero) v) →
             StructuralTel rs (Γ , x ∶ El (STyp TLZero) (TPi qp xp (El (STyp TLZero) u) (El (STyp TLZero) v))) rest →
             StructuralTel rs Γ (ExtendTel q x (El (STyp TLZero) (TPi qp xp (El (STyp TLZero) u) (El (STyp TLZero) v))) rest)
  stPi01   : ∀ {Γ : Context α} {q x qp xp} {u : Term α} {v : Term (α ▸ xp)}
               {rest : Telescope (α ▸ x) rβ} →
             CoveredWfType rs Γ (El (STyp TLZero) u) →
             CoveredWfType rs (Γ , xp ∶ El (STyp TLZero) u) (El (STyp (TLSuc TLZero)) v) →
             StructuralTel rs (Γ , x ∶ El (STyp (TLSuc TLZero)) (TPi qp xp (El (STyp TLZero) u) (El (STyp (TLSuc TLZero)) v))) rest →
             StructuralTel rs Γ (ExtendTel q x (El (STyp (TLSuc TLZero)) (TPi qp xp (El (STyp TLZero) u) (El (STyp (TLSuc TLZero)) v))) rest)
  stExtend : ∀ {Γ : Context α} {q x a} {rest : Telescope (α ▸ x) rβ} →
             CoveredWfType rs Γ a →
             StructuralTel rs (Γ , x ∶ a) rest →
             StructuralTel rs Γ (ExtendTel q x a rest)

@0 structuralTel-to-covered :
  ∀ {rs : Singleton sig} {Γ : Context α} {tel : Telescope α rβ} →
  StructuralTel rs Γ tel →
  CoveredTelescope rs Γ tel
structuralTel-to-covered stEmpty                   = covTelEmpty
structuralTel-to-covered (stSet0 r)                = covTelExtend covWfSet0 (structuralTel-to-covered r)
structuralTel-to-covered (stSet1 r)                = covTelExtend covWfSet1 (structuralTel-to-covered r)
structuralTel-to-covered (stLevel r)               = covTelExtend covWfLevel (structuralTel-to-covered r)
structuralTel-to-covered (stPrimTy {pt = pt} r)    = covTelExtend (covWfPrimTy pt) (structuralTel-to-covered r)
structuralTel-to-covered (stVarSet0 v eq r)        = covTelExtend (covWfVarSet0 v eq) (structuralTel-to-covered r)
structuralTel-to-covered (stData0 eqS hp hi r)     = covTelExtend (covWfData0 eqS hp hi) (structuralTel-to-covered r)
structuralTel-to-covered (stRec0 eqS hp r)         = covTelExtend (covWfRec0 eqS hp) (structuralTel-to-covered r)
structuralTel-to-covered (stPi00 ca cb r)          = covTelExtend (covWfPi00 ca cb) (structuralTel-to-covered r)
structuralTel-to-covered (stPi01 ca cb r)          = covTelExtend (covWfPi01 ca cb) (structuralTel-to-covered r)
structuralTel-to-covered (stExtend ca r)           = covTelExtend ca (structuralTel-to-covered r)

@0 checkWfTelescope-structural-complete :
  ∀ {rs : Singleton sig} {Γ : Context α} {tel : Telescope α rβ} →
  StructuralTel rs Γ tel →
  EvTCM rs (checkWfTelescope Γ tel)
checkWfTelescope-structural-complete st = checkWfTelescope-complete (structuralTel-to-covered st)

-- Bounded structural telescope (for constructor fields & record fields at `Set₀` or general `k`).
data StructuralBoundedTel (rs : Singleton sig) :
    {@0 α : Scope Name} {@0 rβ : RScope Name} →
    Context α → Sort α → Bool → Telescope α rβ → Set where
  stbEmpty   : ∀ {Γ : Context α} {k isRec} →
               StructuralBoundedTel rs Γ k isRec EmptyTel
  stbVarSet0 : ∀ {Γ : Context α} {isRec q x} (v : NameIn α) {rest : Telescope (α ▸ x) rβ} →
               lookupVar Γ v ≡ El (STyp (TLSuc TLZero)) (TSort (STyp TLZero)) →
               StructuralBoundedTel rs (Γ , x ∶ El (STyp TLZero) (TVar v)) (STyp TLZero) isRec rest →
               StructuralBoundedTel rs Γ (STyp TLZero) isRec (ExtendTel q x (El (STyp TLZero) (TVar v)) rest)
  stbPrimTy0 : ∀ {Γ : Context α} {isRec q x pt} {rest : Telescope (α ▸ x) rβ} →
               StructuralBoundedTel rs (Γ , x ∶ El (STyp TLZero) (TPrimTy pt)) (STyp TLZero) isRec rest →
               StructuralBoundedTel rs Γ (STyp TLZero) isRec (ExtendTel q x (El (STyp TLZero) (TPrimTy pt)) rest)
  stbData0   : ∀ {Γ : Context α} {isRec q x} {d : NameData}
                 {ps : TermS α (dataParScope d)} {ix : TermS α (dataIxScope d)}
                 {rest : Telescope (α ▸ x) rβ} →
               instDataSort (sigData sig d) ps ≡ STyp TLZero →
               ConC.Spine rs Γ ps (instDataParTel (sigData sig d)) →
               ConC.Spine rs Γ ix (instDataIxTel (sigData sig d) ps) →
               StructuralBoundedTel rs (Γ , x ∶ El (STyp TLZero) (TData d ps ix)) (STyp TLZero) isRec rest →
               StructuralBoundedTel rs Γ (STyp TLZero) isRec (ExtendTel q x (El (STyp TLZero) (TData d ps ix)) rest)
  stbRec0    : ∀ {Γ : Context α} {isRec q x} {r : NameRec} {ps : TermS α (recParScope r)}
                 {rest : Telescope (α ▸ x) rβ} →
               instRecSort (sigRecs sig r) ps ≡ STyp TLZero →
               ConC.Spine rs Γ ps (instRecParTel (sigRecs sig r)) →
               StructuralBoundedTel rs (Γ , x ∶ El (STyp TLZero) (TRec r ps)) (STyp TLZero) isRec rest →
               StructuralBoundedTel rs Γ (STyp TLZero) isRec (ExtendTel q x (El (STyp TLZero) (TRec r ps)) rest)
  stbPi00    : ∀ {Γ : Context α} {isRec q x qp xp} {u : Term α} {v : Term (α ▸ xp)}
                 {rest : Telescope (α ▸ x) rβ} →
               CoveredWfType rs Γ (El (STyp TLZero) u) →
               CoveredWfType rs (Γ , xp ∶ El (STyp TLZero) u) (El (STyp TLZero) v) →
               StructuralBoundedTel rs (Γ , x ∶ El (STyp TLZero) (TPi qp xp (El (STyp TLZero) u) (El (STyp TLZero) v))) (STyp TLZero) isRec rest →
               StructuralBoundedTel rs Γ (STyp TLZero) isRec (ExtendTel q x (El (STyp TLZero) (TPi qp xp (El (STyp TLZero) u) (El (STyp TLZero) v))) rest)
  stbExtend  : ∀ {Γ : Context α} {k isRec q x a} {rest : Telescope (α ▸ x) rβ} →
               (not isRec || propProjOk k (typeSort a)) ≡ True →
               CoveredWfType rs Γ a →
               CoveredSortLeq Γ (typeSort a) k →
               StructuralBoundedTel rs (Γ , x ∶ a) (weakenSort (subBindDrop subRefl) k) isRec rest →
               StructuralBoundedTel rs Γ k isRec (ExtendTel q x a rest)

private
  @0 not-or-true : ∀ (b : Bool) → (not b || True) ≡ True
  not-or-true False = refl
  not-or-true True  = refl

@0 structuralBoundedTel-to-covered :
  ∀ {rs : Singleton sig} {Γ : Context α} {k : Sort α} {isRec : Bool} {tel : Telescope α rβ} →
  StructuralBoundedTel rs Γ k isRec tel →
  CoveredTelescopeBounded rs Γ k isRec tel
structuralBoundedTel-to-covered stbEmpty = covTelBEmpty
structuralBoundedTel-to-covered (stbVarSet0 {isRec = isRec} v eq r) =
  covTelBExtend (not-or-true isRec) (covWfVarSet0 v eq) sortLeq-zero (structuralBoundedTel-to-covered r)
structuralBoundedTel-to-covered (stbPrimTy0 {isRec = isRec} {pt = pt} r) =
  covTelBExtend (not-or-true isRec) (covWfPrimTy pt) sortLeq-zero (structuralBoundedTel-to-covered r)
structuralBoundedTel-to-covered (stbData0 {isRec = isRec} eqS hp hi r) =
  covTelBExtend (not-or-true isRec) (covWfData0 eqS hp hi) sortLeq-zero (structuralBoundedTel-to-covered r)
structuralBoundedTel-to-covered (stbRec0 {isRec = isRec} eqS hp r) =
  covTelBExtend (not-or-true isRec) (covWfRec0 eqS hp) sortLeq-zero (structuralBoundedTel-to-covered r)
structuralBoundedTel-to-covered (stbPi00 {isRec = isRec} ca cb r) =
  covTelBExtend (not-or-true isRec) (covWfPi00 ca cb) sortLeq-zero (structuralBoundedTel-to-covered r)
structuralBoundedTel-to-covered (stbExtend pok ca sl r) =
  covTelBExtend pok ca sl (structuralBoundedTel-to-covered r)

@0 checkWfTelescopeBounded-structural-complete :
  ∀ {rs : Singleton sig} {Γ : Context α} {k : Sort α} {isRec : Bool} {tel : Telescope α rβ} →
  StructuralBoundedTel rs Γ k isRec tel →
  EvTCM rs (checkWfTelescopeBounded Γ k isRec tel)
checkWfTelescopeBounded-structural-complete stb =
  checkWfTelescopeBounded-complete (structuralBoundedTel-to-covered stb)

------------------------------------------------------------------------
-- 5. Ready-made Parameter-Telescope Templates

-- `(A : Set₀)` (e.g. `Maybe`, `List`, `Tree`, `Rose`, `Vec`, `Wrap`)
@0 parTel-oneSet0 :
  ∀ {rs : Singleton sig} {q} {x : Name} →
  StructuralTel rs CtxEmpty (ExtendTel q x (El (STyp (TLSuc TLZero)) (TSort (STyp TLZero))) EmptyTel)
parTel-oneSet0 = stSet0 stEmpty

-- `(A : Set₀) (B : Set₀)` (e.g. `Either`, `Pair`, `Product`)
@0 parTel-twoSet0 :
  ∀ {rs : Singleton sig} {q1 q2} {x1 x2 : Name} →
  StructuralTel rs CtxEmpty
    (ExtendTel q1 x1 (El (STyp (TLSuc TLZero)) (TSort (STyp TLZero)))
      (ExtendTel q2 x2 (El (STyp (TLSuc TLZero)) (TSort (STyp TLZero))) EmptyTel))
parTel-twoSet0 = stSet0 (stSet0 stEmpty)

opaque
  unfolding ScopeThings

  -- `(A : Set₀) (x : A)` (e.g. `Eq A x : A → Set₀`)
  @0 parTel-set0AndEl :
    ∀ {rs : Singleton sig} {q1 q2} {xA x : Name} →
    StructuralTel rs CtxEmpty
      (ExtendTel q1 xA (El (STyp (TLSuc TLZero)) (TSort (STyp TLZero)))
        (ExtendTel q2 x (El (STyp TLZero) (TVar (⟨ xA ⟩ inHere))) EmptyTel))
  parTel-set0AndEl = stSet0 (stVarSet0 (⟨ _ ⟩ inHere) refl stEmpty)

  -- `(A : Set₀) (B : A → Set₀)` (e.g. `Sigma A B : Set₀`)
  @0 parTel-set0AndFamily :
    ∀ {rs : Singleton sig} {q1 q2 q3} {xA xB xa : Name} →
    StructuralTel rs CtxEmpty
      (ExtendTel q1 xA (El (STyp (TLSuc TLZero)) (TSort (STyp TLZero)))
        (ExtendTel q2 xB
          (El (STyp (TLSuc TLZero))
            (TPi q3 xa (El (STyp TLZero) (TVar (⟨ xA ⟩ inHere)))
                       (El (STyp (TLSuc TLZero)) (TSort (STyp TLZero)))))
          EmptyTel))
  parTel-set0AndFamily =
    stSet0 (stPi01 (covWfVarSet0 (⟨ _ ⟩ inHere) refl) covWfSet0 stEmpty)
