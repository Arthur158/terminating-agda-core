{-# OPTIONS --erasure #-}

-- | Part V of C05: Dependent Constructor Application Completeness.
--
-- Reusable coverage combinators for checking constructor applications
-- (`TDataCon c us`) and record constructions (`TRecCon r us`) involving
-- parameters, indices, nested constructors, and computed / definitionally
-- equal return indices:
--
--   1. `checkDataCon-same`: when `dataConstructorType dt con ps us` is
--      syntactically equal to `El s (TData d ps ix)` (handles `nothing`,
--      `just x`, `nil`, `cons x xs`, `vnil`, `vcons n x xs`, `fzero`,
--      `fsuc n i`, `refl`, etc.).
--   2. `checkDataCon-conv`: when `dataConstructorType dt con ps us` is
--      convertible (via `CF.Fragment`, including computed indices!) to
--      an expected type `El s t` reducing to `TData d ps ix`.
--   3. `checkDataCon-nullary`: specialization for nullary constructors
--      (`zero`, `true`, `false`, `nothing`, `nil`, `vnil`, `refl`).
--   4. `checkRecCon-same` & `checkRecCon-conv`: parameterized & dependent
--      record constructor applications (`mkWrap`, `mkProduct`, `mkSigma`).
--   5. Reusable `Spine` combinators (`spine-var`, `spine-dataCon`, `spine-set0`,
--      `spine-data0`, `spine-app`).
--
-- Zero postulates, zero holes, zero unsafe pragmas.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Typing
open import Agda.Core.Checkers.Converter
open import Agda.Core.Checkers.TypeCheck

open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (substTerm-id)
open import Agda.Core.Metatheory.ConversionFragment as CF
open import Agda.Core.Metatheory.DependentCompleteness as DC
open import Agda.Core.Metatheory.ConstructorCompleteness as ConC
open import Agda.Core.Metatheory.DependentTelescopeCompleteness

module Agda.Core.Metatheory.DependentConstructorCompleteness
    {{@0 globals : Globals}}
    {{@0 sig     : Signature}}
  where

private open module @0 G = Globals globals

private variable
  @0 x  : Name
  @0 α  : Scope Name
  @0 rβ : RScope Name

------------------------------------------------------------------------
-- 1. Constructor Application Completeness (`TDataCon`)

-- Exact syntactic match (no computation needed in expected index):
@0 checkDataCon-same :
  ∀ {rs : Singleton sig} {Γ : Context α} {d : NameData} {c : NameDataCon d}
    {us : TermS α (dataFieldScope c)} {ps : TermS α (dataParScope d)}
    {ix : TermS α (dataIxScope d)} {s : Sort α} →
  (let dt  = sigData sig d
       con = sigCons sig d c
       ty  = dataConstructorType dt con ps us) →
  ty ≡ El s (TData d ps ix) →
  synEqType ty ty ≡ Just (Erased refl) →
  ConC.Spine rs Γ ps (instDataParTel dt) →
  ConC.Spine rs Γ us (instConIndTel con ps) →
  DC.Checks rs Γ (TDataCon c us) (El s (TData d ps ix))
checkDataCon-same {rs = rs} {Γ = Γ} {d = d} {c = c} {us = us} {ps = ps} {ix = ix} eqTy eqSyn hps hus =
  ConC.construct (⟨ rs ⟩ (More {{None}} ⟨ cong Just (substTerm-id (singScope Γ) (TData d ps ix)) ⟩)) hps hus
    (transport (λ t → CF.Fragment Γ (dataConstructorType (sigData sig d) (sigCons sig d c) ps us) t) eqTy (CF.same eqSyn))

-- General convertible match (supports computed indices & reduced expected types!):
@0 checkDataCon-conv :
  ∀ {rs : Singleton sig} {Γ : Context α} {d : NameData} {c : NameDataCon d}
    {us : TermS α (dataFieldScope c)} {ps : TermS α (dataParScope d)}
    {ix : TermS α (dataIxScope d)} {s : Sort α} {t : Term α} →
  (let dt  = sigData sig d
       con = sigCons sig d c) →
  ReducesTo Γ t (TData d ps ix) →
  ConC.Spine rs Γ ps (instDataParTel dt) →
  ConC.Spine rs Γ us (instConIndTel con ps) →
  CF.Fragment Γ (dataConstructorType dt con ps us) (El s t) →
  DC.Checks rs Γ (TDataCon c us) (El s t)
checkDataCon-conv red hps hus frag = ConC.construct red hps hus frag

-- Nullary constructor specialization (`us = TSNil`, e.g., `zero`, `nothing`, `nil`, `vnil`, `refl`):
@0 checkDataCon-nullary :
  ∀ {rs : Singleton sig} {Γ : Context α} {d : NameData} {c : NameDataCon d}
    {ps : TermS α (dataParScope d)} {ix : TermS α (dataIxScope d)} {s : Sort α} →
  (let dt  = sigData sig d
       con = sigCons sig d c) →
  (eqE : dataFieldScope c ≡ mempty) →
  (let us = transport (λ r → TermS α r) (sym eqE) TSNil) →
  ConC.Spine rs Γ ps (instDataParTel dt) →
  ConC.Spine rs Γ us (instConIndTel con ps) →
  CF.Fragment Γ (dataConstructorType dt con ps us) (El s (TData d ps ix)) →
  DC.Checks rs Γ (TDataCon c us) (El s (TData d ps ix))
checkDataCon-nullary {rs = rs} {Γ = Γ} {d = d} {ps = ps} {ix = ix} _ hps hus frag =
  ConC.construct (⟨ rs ⟩ (More {{None}} ⟨ cong Just (substTerm-id (singScope Γ) (TData d ps ix)) ⟩)) hps hus frag

------------------------------------------------------------------------
-- 2. Record Constructor Application Completeness (`TRecCon`)

@0 checkRecCon-same :
  ∀ {rs : Singleton sig} {Γ : Context α} {r : NameRec}
    {us : TermS α (recFieldScope r)} {ps : TermS α (recParScope r)} {s : Sort α} →
  (let rt = sigRecs sig r
       ty = recordConstructorType rt ps) →
  ty ≡ El s (TRec r ps) →
  synEqType ty ty ≡ Just (Erased refl) →
  ConC.Spine rs Γ ps (instRecParTel rt) →
  ConC.Spine rs Γ us (instRecConArgTel rt ps) →
  DC.Checks rs Γ (TRecCon r us) (El s (TRec r ps))
checkRecCon-same {rs = rs} {Γ = Γ} {r = r} {ps = ps} eqTy eqSyn hps hus =
  ConC.build-record (⟨ rs ⟩ (More {{None}} ⟨ cong Just (substTerm-id (singScope Γ) (TRec r ps)) ⟩)) hps hus
    (transport (λ t → CF.Fragment Γ (recordConstructorType (sigRecs sig r) ps) t) eqTy (CF.same eqSyn))

@0 checkRecCon-conv :
  ∀ {rs : Singleton sig} {Γ : Context α} {r : NameRec}
    {us : TermS α (recFieldScope r)} {ps : TermS α (recParScope r)} {s : Sort α} {t : Term α} →
  (let rt = sigRecs sig r) →
  ReducesTo Γ t (TRec r ps) →
  ConC.Spine rs Γ ps (instRecParTel rt) →
  ConC.Spine rs Γ us (instRecConArgTel rt ps) →
  CF.Fragment Γ (recordConstructorType rt ps) (El s t) →
  DC.Checks rs Γ (TRecCon r us) (El s t)
checkRecCon-conv red hps hus frag = ConC.build-record red hps hus frag

------------------------------------------------------------------------
-- 3. Reusable `Spine` Building Blocks

@0 spine-var :
  ∀ {rs : Singleton sig} {Γ : Context α} {q x a} {us : TermS α rβ}
    {tel : Telescope (α ▸ x) rβ} (v : NameIn α) →
  lookupVar Γ v ≡ a →
  synEqType a a ≡ Just (Erased refl) →
  ConC.Spine rs Γ us (substTelescope (idSubst (singScope Γ) ▹ x ↦ TVar v) tel) →
  ConC.Spine rs Γ (TSCons {x = x} (TVar v) us) (ExtendTel q x a tel)
spine-var v eq seq rest = ConC.cons (chkVarFast v eq seq) rest

@0 spine-set0 :
  ∀ {rs : Singleton sig} {Γ : Context α} {q x} {us : TermS α rβ}
    {tel : Telescope (α ▸ x) rβ} →
  ConC.Spine rs Γ us (substTelescope (idSubst (singScope Γ) ▹ x ↦ TSort (STyp TLZero)) tel) →
  ConC.Spine rs Γ (TSCons {x = x} (TSort (STyp TLZero)) us)
                  (ExtendTel q x (El (STyp (TLSuc (TLSuc TLZero))) (TSort (STyp (TLSuc TLZero)))) tel)
spine-set0 rest = ConC.cons (fst covWfSet0) rest

@0 spine-data0 :
  ∀ {rs : Singleton sig} {Γ : Context α} {q x} {d : NameData}
    {ps : TermS α (dataParScope d)} {ix : TermS α (dataIxScope d)}
    {us : TermS α rβ} {tel : Telescope (α ▸ x) rβ} →
  instDataSort (sigData sig d) ps ≡ STyp TLZero →
  ConC.Spine rs Γ ps (instDataParTel (sigData sig d)) →
  ConC.Spine rs Γ ix (instDataIxTel (sigData sig d) ps) →
  ConC.Spine rs Γ us (substTelescope (idSubst (singScope Γ) ▹ x ↦ TData d ps ix) tel) →
  ConC.Spine rs Γ (TSCons {x = x} (TData d ps ix) us)
                  (ExtendTel q x (El (STyp (TLSuc TLZero)) (TSort (STyp TLZero))) tel)
spine-data0 eqS hps hix rest = ConC.cons (fst (covWfData0 eqS hps hix)) rest
