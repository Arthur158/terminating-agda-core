{-# OPTIONS --erasure #-}

-- Recover the premises that checkTypeF verifies but omits from the
-- runtime TyTerm payload. The equations identify the exact worker calls.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.WellFormed using (WfType)
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.Converter
open import Agda.Core.Checkers.TypeCheck
open import Agda.Core.Metatheory.CheckerTransfer using (check-worker; map-ok)

module Agda.Core.Metatheory.CheckerIntroductions
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 α : Scope Name

data DataIntro (fl : Fuel) (env : TCEnv) (Γ : Context α) {d : NameData} (c : NameDataCon d)
  (us : TermS α (dataFieldScope c)) (a : Type α) : Γ ⊢ TDataCon c us ∶ a → Set where
  data-intro : ∀ {ps : TermS α (dataParScope d)} {ixs}
    (let dt = sigData sig d
         con = sigCons sig d c)
    → ReducesTo Γ (unType a) (TData d ps ixs)
    → (p : Γ ⊢ˢ ps ∶ instDataParTel dt)
    → runTCM (checkTermSF {{fl = fl}} Γ (instDataParTel dt) ps) env ≡ Right p
    → (t : Γ ⊢ˢ us ∶ instConIndTel con ps)
    → runTCM (checkTermSF {{fl = fl}} Γ (instConIndTel con ps) us) env ≡ Right t
    → (cv : Γ ⊢ dataConstructorType dt con ps us ≅ᵀ a)
    → DataIntro fl env Γ c us a (TyConv (TyDataCon {pars = ps} t) cv)

@0 data-success : ∀ (fl : Fuel) (env : TCEnv) (Γ : Context α) {d : NameData} (c : NameDataCon d)
  (us : TermS α (dataFieldScope c)) (a : Type α) {t}
  → runTCM (checkTypeF {{fl = More {{fl}}}} Γ (TDataCon c us) a) env ≡ Right t
  → DataIntro fl env Γ c us a t
data-success fl env@(MkTCEnv (sing sig) fuel) Γ {d} c us a@(El s ty) eq
  with runTCM (reduceToData Γ ty
    "can't typecheck a constructor TDataCon with a type that isn't a TData") env
... | Left _ = case eq of λ ()
... | Right (d' , (ps , is) ⟨ red ⟩) with decIn (proj₂ d) (proj₂ d')
...   | False ⟨ _ ⟩ = case eq of λ ()
...   | True ⟨ refl ⟩ with runTCM (checkTermSF {{fl = fl}} Γ (instDataParTel (sigData sig d)) ps) env in ep
...     | Left _ = case eq of λ ()
...     | Right p with runTCM (checkTermSF {{fl = fl}} Γ (instConIndTel (sigCons sig d c) ps) us) env in et
...       | Left _ = case eq of λ ()
...       | Right t =
  map-ok (runTCM (convertType Γ (dataConstructorType (sigData sig d) (sigCons sig d c) ps us) a) env)
    (TyConv (TyDataCon {pars = ps} t)) eq λ cv _ h →
    transport (DataIntro fl env Γ c us a) h (data-intro red p ep t et cv)

data RecordIntro (fl : Fuel) (env : TCEnv) (Γ : Context α) (r : NameRec)
  (us : TermS α (recFieldScope r)) (a : Type α) : Γ ⊢ TRecCon r us ∶ a → Set where
  record-intro : ∀ {ps : TermS α (recParScope r)}
    (let rt = sigRecs sig r)
    → ReducesTo Γ (unType a) (TRec r ps)
    → (p : Γ ⊢ˢ ps ∶ instRecParTel rt)
    → runTCM (checkTermSF {{fl = fl}} Γ (instRecParTel rt) ps) env ≡ Right p
    → (t : Γ ⊢ˢ us ∶ instRecConArgTel rt ps)
    → runTCM (checkTermSF {{fl = fl}} Γ (instRecConArgTel rt ps) us) env ≡ Right t
    → (cv : Γ ⊢ recordConstructorType rt ps ≅ᵀ a)
    → RecordIntro fl env Γ r us a (TyConv (TyRecCon {pars = ps} t) cv)

@0 record-success : ∀ (fl : Fuel) (env : TCEnv) (Γ : Context α) (r : NameRec)
  (us : TermS α (recFieldScope r)) (a : Type α) {t}
  → runTCM (checkTypeF {{fl = More {{fl}}}} Γ (TRecCon r us) a) env ≡ Right t
  → RecordIntro fl env Γ r us a t
record-success fl env@(MkTCEnv (sing sig) fuel) Γ r us a@(El s ty) eq
  with runTCM (reduceToRec Γ ty
    "can't typecheck a record constructor TRecCon with a type that isn't a TRec") env
... | Left _ = case eq of λ ()
... | Right (r' , ps ⟨ red ⟩) with decIn (proj₂ r) (proj₂ r')
...   | False ⟨ _ ⟩ = case eq of λ ()
...   | True ⟨ refl ⟩ with runTCM (checkTermSF {{fl = fl}} Γ (instRecParTel (sigRecs sig r)) ps) env in ep
...     | Left _ = case eq of λ ()
...     | Right p with runTCM (checkTermSF {{fl = fl}} Γ (instRecConArgTel (sigRecs sig r) ps) us) env in et
...       | Left _ = case eq of λ ()
...       | Right t =
  map-ok (runTCM (convertType Γ (recordConstructorType (sigRecs sig r) ps) a) env)
    (TyConv (TyRecCon {pars = ps} t)) eq λ cv _ h →
    transport (RecordIntro fl env Γ r us a) h (record-intro red p ep t et cv)

data LambdaIntro (fl : Fuel) (env : TCEnv) (Γ : Context α) (x : Name)
  (u : Term (α ▸ x)) (a : Type α) : Γ ⊢ TLam x u ∶ a → Set where
  lambda-intro : ∀ {q y} {dom : Type α} {b : Type (α ▸ y)}
    (let cod : Type (α ▸ x)
         cod = renameTopType (singScope Γ) b
         Δ = Γ , x ∶ dom)
    → ReducesTo Γ (unType a) (TPi q y dom b)
    → (w : WfType Γ dom)
    → runTCM (checkTypeF {{fl = fl}} Γ (unType dom) (sortType (typeSort dom))) env ≡ Right w
    → (z : WfType Δ cod)
    → runTCM (checkTypeF {{fl = fl}} Δ (unType cod) (sortType (typeSort cod))) env ≡ Right z
    → (t : Δ ⊢ u ∶ cod)
    → runTCM (checkTypeF {{fl = fl}} Δ u cod) env ≡ Right t
    → (cv : Γ ⊢ El (piSort (typeSort dom) (typeSort cod)) (TPi q x dom cod) ≅ᵀ a)
    → LambdaIntro fl env Γ x u a (TyConv (TyLam {q = q} t) cv)

@0 lambda-success : ∀ (fl : Fuel) (env : TCEnv) (Γ : Context α) (x : Name)
  (u : Term (α ▸ x)) (a : Type α) {t}
  → runTCM (checkTypeF {{fl = More {{fl}}}} Γ (TLam x u) a) env ≡ Right t
  → LambdaIntro fl env Γ x u a t
lambda-success fl env Γ x u a@(El s ty) eq with runTCM (reduceToPi Γ ty
  "couldn't reduce a term to a pi type") env
... | Left _ = case eq of λ ()
... | Right (q , (⟨ y ⟩ ((dom , b) ⟨ red ⟩)))
  with runTCM (checkTypeF {{fl = fl}} Γ (unType dom) (sortType (typeSort dom))) env in ew
...   | Left _ = case eq of λ ()
...   | Right w with runTCM (checkTypeF {{fl = fl}} (Γ , x ∶ dom)
  (unType (renameTopType (singScope Γ) b)) (sortType (typeSort (renameTopType {y = x} (singScope Γ) b)))) env in ez
...     | Left _ = case eq of λ ()
...     | Right z with runTCM (checkTypeF {{fl = fl}} (Γ , x ∶ dom) u (renameTopType (singScope Γ) b)) env in et
...       | Left _ = case eq of λ ()
...       | Right t with runTCM (convSorts Γ (piSort (typeSort dom) (typeSort (renameTopType {y = x} (singScope Γ) b))) s) env
...         | Left _ = case eq of λ ()
...         | Right cs with eq
...           | refl = lambda-intro red w ew z ez t et (CType cs (CTRedR red (CTPi CTypeRefl CTypeRefl)))

open import Agda.Core.Metatheory.CoreTypingMetatheory using (ReducesTo-det)

-- These consequences apply to any exposure of the expected type,
-- including the literal head and types that unfold to that head.
@0 data-parameters : ∀ (fl : Fuel) (env : TCEnv) {Γ : Context α} {d : NameData}
  {c : NameDataCon d} {us : TermS α (dataFieldScope c)} {a : Type α} {ps is t}
  → ReducesTo Γ (unType a) (TData d ps is)
  → runTCM (checkTypeF {{fl = fl}} Γ (TDataCon c us) a) env ≡ Right t
  → Γ ⊢ˢ ps ∶ instDataParTel (sigData sig d)
data-parameters None env r ()
data-parameters (More {{fl}}) env {Γ} {c = c} {us} {a} r eq with data-success fl env Γ c us a eq
... | data-intro red p _ _ _ _ with ReducesTo-det r red
...   | refl = p

@0 record-parameters : ∀ (fl : Fuel) (env : TCEnv) {Γ : Context α}
  {r : NameRec} {us : TermS α (recFieldScope r)} {a : Type α} {ps t}
  → ReducesTo Γ (unType a) (TRec r ps)
  → runTCM (checkTypeF {{fl = fl}} Γ (TRecCon r us) a) env ≡ Right t
  → Γ ⊢ˢ ps ∶ instRecParTel (sigRecs sig r)
record-parameters None env red ()
record-parameters (More {{fl}}) env {Γ} {r} {us} {a} red eq with record-success fl env Γ r us a eq
... | record-intro path p _ _ _ _ with ReducesTo-det red path
...   | refl = p

@0 lambda-types : ∀ (fl : Fuel) (env : TCEnv) {Γ : Context α}
  {x y} {u : Term (α ▸ x)} {a : Type α} {q dom} {b : Type (α ▸ y)} {t}
  → ReducesTo Γ (unType a) (TPi q y dom b)
  → runTCM (checkTypeF {{fl = fl}} Γ (TLam x u) a) env ≡ Right t
  → WfType Γ dom × WfType (Γ , x ∶ dom) (renameTopType (singScope Γ) b)
lambda-types None env red ()
lambda-types (More {{fl}}) env {Γ} {x} {u = u} {a} red eq with lambda-success fl env Γ x u a eq
... | lambda-intro path w _ z _ _ _ _ with ReducesTo-det red path
...   | refl = w , z
