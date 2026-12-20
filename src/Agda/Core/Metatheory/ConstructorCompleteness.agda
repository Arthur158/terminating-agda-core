{-# OPTIONS --erasure #-}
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
open import Agda.Core.Metatheory.CheckerCompleteness
open import Agda.Core.Metatheory.DependentCompleteness using (Infers; Checks)
import Agda.Core.Metatheory.EliminationCompleteness as E
open import Agda.Core.Metatheory.ConversionFragment using (Fragment; complete)

module Agda.Core.Metatheory.ConstructorCompleteness
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
open E.Helpers
private variable
  @0 α : Scope Name
  @0 rs : Singleton sig

@0 Spine : ∀ {@0 r} → Singleton sig → Context α → TermS α r → Telescope α r → Set
Spine rs Γ us tel = EventuallyOkGen rs (λ j → checkTermSF {{fl = j}} Γ tel us)

@0 nil : ∀ {Γ : Context α} → Spine rs Γ TSNil EmptyTel
nil {rs = rs} {Γ = Γ} = None , λ i j _ _ → TyNil , checkTermSF-nil-eq j Γ (MkTCEnv rs i)

@0 cons : ∀ {@0 r} {Γ : Context α} {x q a u} {us : TermS α r} {tel : Telescope (α ▸ x) r} →
  Checks rs Γ u a → Spine rs Γ us (substTelescope (idSubst (singScope Γ) ▹ x ↦ u) tel) →
  Spine rs Γ (TSCons {x = x} u us) (ExtendTel q x a tel)
cons p q =
  let n , h = pair p q
  in n , λ i j l k →
    let (a , ea) , b , eb = h i j l k
    in TyCons a b , trans (cong (λ m → runTCM m _) (caseTermSCons-cons _)) (either-right ea (either-right eb refl))

@0 family : ∀ {Γ : Context α} {d : NameData} {ps ix} →
  (let dt = sigData sig d) →
  Spine rs Γ ps (instDataParTel dt) → Spine rs Γ ix (instDataIxTel dt ps) →
  Infers rs Γ (TData d ps ix) (sortType (instDataSort dt ps))
family {rs = sing sig} p q =
  let n , h = pair {{globals}} {{sig}} p q
  in More {{n}} , λ where
    i (More {{j}}) l (FLeMore k) →
      let (a , ea) , b , eb = h i j (fLe-trans {{globals}} {{sig}} (fLe-step {{globals}} {{sig}} n) l) k
      in TyData a b , either-right {{globals}} {{sig}} ea (either-right {{globals}} {{sig}} eb refl)

@0 record-type : ∀ {Γ : Context α} {r : NameRec} {ps} →
  Spine rs Γ ps (instRecParTel (sigRecs sig r)) →
  Infers rs Γ (TRec r ps) (sortType (instRecSort (sigRecs sig r) ps))
record-type {rs = sing sig} (n , h) = More {{n}} , λ where
  i (More {{j}}) l (FLeMore k) →
    let a , ea = h i j (fLe-trans {{globals}} {{sig}} (fLe-step {{globals}} {{sig}} n) l) k
    in TyRec a , either-right {{globals}} {{sig}} ea refl

@0 construct : ∀ {Γ : Context α} {d : NameData} {c : NameDataCon d} {us s t ps ix} →
  (let dt = sigData sig d
       con = sigCons sig d c) →
  ReducesTo Γ t (TData d ps ix) →
  Spine rs Γ ps (instDataParTel dt) → Spine rs Γ us (instConIndTel con ps) →
  Fragment Γ (dataConstructorType dt con ps us) (El s t) →
  Checks rs Γ (TDataCon c us) (El s t)
construct {rs = rs} {Γ = Γ} {d} {c} {us} {s} {t} {ps} {ix} red pars fields cv =
  let m , cmp = complete rs cv
      n , h = pair (pair (reduce-ok {rs = rs} red) pars) (pair fields (m , λ i j l _ → cmp i i l l))
  in More {{n}} , λ where
    i (More {{j}}) l (FLeMore k) →
      let ((p , ep) , a , ea) , (b , eb) , z , ez = h i j (fLe-trans (fLe-step n) l) k
      in go rs i j p a b z ep ea eb ez
  where
  dt = sigData sig d
  con = sigCons sig d c
  ty = dataConstructorType dt con ps us
  @0 go : ∀ (r : Singleton sig) i j (p : ReducesTo Γ t (TData d ps ix))
    (a : Γ ⊢ˢ ps ∶ instDataParTel dt) (b : Γ ⊢ˢ us ∶ instConIndTel con ps)
    (z : Γ ⊢ ty ≅ᵀ El s t) → (let ρ = MkTCEnv r i) →
    runTCM (reduceTo Γ t) ρ ≡ Right (TData d ps ix ⟨ p ⟩) →
    runTCM (checkTermSF {{fl = j}} Γ (instDataParTel dt) ps) ρ ≡ Right a →
    runTCM (checkTermSF {{fl = j}} Γ (instConIndTel con ps) us) ρ ≡ Right b →
    runTCM (convertType Γ ty (El s t)) ρ ≡ Right z →
    TCMOk ρ (checkDataConF {{fl = j}} Γ c us (El s t))
  go (sing sig) i j p a b z ep ea eb ez rewrite ep with decIn (proj₂ d) (proj₂ d)
  ... | False ⟨ bad ⟩ = case bad refl of λ ()
  ... | True ⟨ refl ⟩ rewrite ea | eb | ez = _ , refl

@0 build-record : ∀ {Γ : Context α} {d : NameRec} {us s t ps} →
  (let dt = sigRecs sig d) →
  ReducesTo Γ t (TRec d ps) →
  Spine rs Γ ps (instRecParTel dt) → Spine rs Γ us (instRecConArgTel dt ps) →
  Fragment Γ (recordConstructorType dt ps) (El s t) →
  Checks rs Γ (TRecCon d us) (El s t)
build-record {rs = rs} {Γ = Γ} {d} {us} {s} {t} {ps} red pars fields cv =
  let m , cmp = complete rs cv
      n , h = pair (pair (reduce-ok {rs = rs} red) pars) (pair fields (m , λ i j l _ → cmp i i l l))
  in More {{n}} , λ where
    i (More {{j}}) l (FLeMore k) →
      let ((p , ep) , a , ea) , (b , eb) , z , ez = h i j (fLe-trans (fLe-step n) l) k
      in go rs i j p a b z ep ea eb ez
  where
  dt = sigRecs sig d
  ty = recordConstructorType dt ps
  @0 go : ∀ (r : Singleton sig) i j (p : ReducesTo Γ t (TRec d ps))
    (a : Γ ⊢ˢ ps ∶ instRecParTel dt) (b : Γ ⊢ˢ us ∶ instRecConArgTel dt ps)
    (z : Γ ⊢ ty ≅ᵀ El s t) → (let ρ = MkTCEnv r i) →
    runTCM (reduceTo Γ t) ρ ≡ Right (TRec d ps ⟨ p ⟩) →
    runTCM (checkTermSF {{fl = j}} Γ (instRecParTel dt) ps) ρ ≡ Right a →
    runTCM (checkTermSF {{fl = j}} Γ (instRecConArgTel dt ps) us) ρ ≡ Right b →
    runTCM (convertType Γ ty (El s t)) ρ ≡ Right z →
    TCMOk ρ (checkRecConF {{fl = j}} Γ d us (El s t))
  go (sing sig) i j p a b z ep ea eb ez rewrite ep with decIn (proj₂ d) (proj₂ d)
  ... | False ⟨ bad ⟩ = case bad refl of λ ()
  ... | True ⟨ refl ⟩ rewrite ea | eb | ez = _ , refl
