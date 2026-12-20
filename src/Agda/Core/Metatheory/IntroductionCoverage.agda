{-# OPTIONS --erasure #-}

-- Recursive certification of checked introductions. The worker's
-- reduction fixes the parameters, including under a type alias.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.TypeCheck
open import Agda.Core.Metatheory.IntrinsicSubstitution using (Formed)
open import Agda.Core.Metatheory.IntrinsicUniverses
open import Agda.Core.Metatheory.CheckerCoverage
open import Agda.Core.Metatheory.CheckerIntroductions
open import Agda.Core.Metatheory.CheckerTransfer using (bind-ok)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (ReducesTo-det)
open import Agda.Core.Metatheory.IntrinsicInversion using (Spine)
import Agda.Core.Metatheory.IntrinsicDepth as H

module Agda.Core.Metatheory.IntroductionCoverage
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u : Term α
  @0 a b : Type α

@0 Checkable : (Γ : Context α) → Term α → Type α → Set
Checkable Γ u a = Formed Γ a → Checks Γ u a

@0 public-intro : Checkable Γ u a → TypeCovered Γ a → (env : TCEnv) → ∀ {d} →
  runTCM (checkType Γ u a) env ≡ Right d → Certified d
public-intro {Γ = Γ} {u} {a} h w env eq = public-check
  (h (public-formation {Γ = Γ} {u} {a} env w eq)) env eq

@0 Arguments : ∀ {@0 r} → (Γ : Context α) → TermS α r → Telescope α r → Set
Arguments Γ us tel = (fl : Fuel) (env : TCEnv) → ∀ {ds} →
  runTCM (checkTermSF {{fl = fl}} Γ tel us) env ≡ Right ds → Σ[ n ∈ Nat ] Fields n ds

@0 empty : Arguments Γ TSNil EmptyTel
empty fl env {TyNil} _ = 0 , tt

opaque
  unfolding caseTermSCons
  @0 extend : ∀ {Γ : Context α} {x q} {u a} {@0 r} {us : TermS α r} {tel : Telescope (α ▸ x) r}
    → Checks Γ u a → Arguments Γ us (substTelescope (idSubst (singScope Γ) ▹ x ↦ u) tel)
    → Arguments Γ (TSCons {x = x} u us) (ExtendTel q x a tel)
  extend {Γ = Γ} {x} {q} {u} {a} {us = us} {tel} h k fl env eq =
    let rest = substTelescope (idSubst (singScope Γ) ▹ x ↦ u) tel
        tail = runTCM (checkTermSF {{fl = fl}} Γ rest us) env
    in bind-ok (runTCM (checkTypeF {{fl = fl}} Γ u a) env)
      {f = λ d → either Left (λ ds → Right (TyCons d ds)) tail} eq λ d ed e₁ →
      bind-ok tail {f = λ ds → Right (TyCons d ds)} e₁ λ ds es e₂ →
      let n , p = h fl env ed
          m , z = k fl env es
          j , l , r = H.merge n m
      in case e₂ of λ where refl → j , H.inspect l d p , H.fields r ds z

@0 rec-term : ∀ {Γ : Context α} {r : NameRec} {ps : TermS α (recParScope r)}
  → Arguments Γ ps (instRecParTel (sigRecs sig r))
  → Kind Γ (instRecSort (sigRecs sig r) ps) → Covered Γ (TRec r ps)
rec-term {Γ = Γ} {r} {ps} h k = syn , (λ _ _ _ → refl)
  where
    @0 syn : Synthesizes Γ (TRec r ps)
    syn fl env@(MkTCEnv (sing sig) _) eq =
      bind-ok (runTCM (checkTermSF {{fl = fl}} Γ (instRecParTel (sigRecs sig r)) ps) env)
        {f = λ t → Right (_ , TyRec t)} eq λ t et er →
      let n , p = h fl env et
      in finish (TyRec t) er (attach (TyRec t) (sort-formed {s = instRecSort (sigRecs sig r) ps} k) n p)

@0 data-term : ∀ {Γ : Context α} {d : NameData} {ps : TermS α (dataParScope d)} {is}
  → Arguments Γ ps (instDataParTel (sigData sig d))
  → Arguments Γ is (instDataIxTel (sigData sig d) ps)
  → Kind Γ (instDataSort (sigData sig d) ps) → Covered Γ (TData d ps is)
data-term {Γ = Γ} {d} {ps} {is} h j k = syn , (λ _ _ _ → refl)
  where
    @0 syn : Synthesizes Γ (TData d ps is)
    syn fl env@(MkTCEnv (sing sig) _) eq =
      let dt = sigData sig d
          pars = runTCM (checkTermSF {{fl = fl}} Γ (instDataParTel dt) ps) env
          ixs = runTCM (checkTermSF {{fl = fl}} Γ (instDataIxTel dt ps) is) env
      in bind-ok pars {f = λ t → either Left (λ r → Right (_ , TyData t r)) ixs} eq λ t et e₁ →
         bind-ok ixs {f = λ r → Right (_ , TyData t r)} e₁ λ r er e₂ →
         let n , p = h fl env et
             m , q = j fl env er
             i , l , g = H.merge n m
         in finish (TyData t r) e₂ (attach (TyData t r) (sort-formed {s = instDataSort dt ps} k)
           i (H.fields l t p , H.fields g r q))

@0 cast : ∀ {Γ : Context α} {u a b} {t : Γ ⊢ u ∶ a} (cv : Γ ⊢ a ≅ᵀ b)
  → Formed Γ b → Certified t → Certified (TyConv t cv)
cast {t = t} cv w (n , p) = attach (TyConv t cv) w n p

@0 data-formation : ∀ {Γ : Context α} {d : NameData} {ps : TermS α (dataParScope d)} {is}
  → Spine Γ ps (instDataParTel (sigData sig d))
  → Spine Γ is (instDataIxTel (sigData sig d) ps)
  → Kind Γ (instDataSort (sigData sig d) ps)
  → Formed Γ (dataType d (instDataSort (sigData sig d) ps) ps is)
data-formation {Γ = Γ} {d} {ps} (p , n , hp) (i , m , hi) k =
  let j , l , r = H.merge n m
      z , h = attach {Γ = Γ} (TyData {d = d} p i)
        (sort-formed {s = instDataSort (sigData sig d) ps} k)
        j (H.fields l p hp , H.fields r i hi)
  in z , TyData p i , h

@0 record-formation : ∀ {Γ : Context α} {r : NameRec} {ps : TermS α (recParScope r)}
  → Spine Γ ps (instRecParTel (sigRecs sig r))
  → Kind Γ (instRecSort (sigRecs sig r) ps)
  → Formed Γ (recordConstructorType (sigRecs sig r) ps)
record-formation {Γ = Γ} {r} {ps} (p , n , hp) k =
  let z , h = attach {Γ = Γ} (TyRec {rn = r} p)
        (sort-formed {s = instRecSort (sigRecs sig r) ps} k) n hp
  in z , TyRec p , h

@0 data-con : ∀ {Γ : Context α} {d : NameData} {c : NameDataCon d}
  {us : TermS α (dataFieldScope c)} {a : Type α} {ps is}
  (let dt = sigData sig d
       con = sigCons sig d c)
  → ReducesTo Γ (unType a) (TData d ps is)
  → Arguments Γ ps (instDataParTel dt)
  → Arguments Γ us (instConIndTel con ps)
  → Spine Γ (instConIx con ps us) (instDataIxTel dt ps)
  → Kind Γ (instDataSort dt ps)
  → Checkable Γ (TDataCon c us) a
data-con red pars args ix k w None env ()
data-con {Γ = Γ} {d} {c} {us} {a} {ps} red pars args ix k w (More {{fl}}) env eq
  with data-success fl env Γ c us a eq
... | data-intro path p ep t et cv with ReducesTo-det red path
...   | refl =
  let n , hp = pars fl env ep
      m , ht = args fl env et
      j , l , r = H.merge n m
      wf = data-formation {d = d} {ps} (p , n , hp) ix k
  in cast cv w (attach (TyDataCon {pars = ps} t) wf j
       ((p , H.fields l p hp) , H.fields r t ht))

@0 record-con : ∀ {Γ : Context α} {r : NameRec} {us : TermS α (recFieldScope r)} {a : Type α} {ps}
  (let rt = sigRecs sig r)
  → ReducesTo Γ (unType a) (TRec r ps)
  → Arguments Γ ps (instRecParTel rt)
  → Arguments Γ us (instRecConArgTel rt ps)
  → Kind Γ (instRecSort rt ps)
  → Checkable Γ (TRecCon r us) a
record-con red pars args k w None env ()
record-con {Γ = Γ} {r} {us} {a} {ps} red pars args k w (More {{fl}}) env eq
  with record-success fl env Γ r us a eq
... | record-intro path p ep t et cv with ReducesTo-det red path
...   | refl =
  let n , hp = pars fl env ep
      m , ht = args fl env et
      j , f , g = H.merge n m
      wf = record-formation {r = r} {ps} (p , n , hp) k
  in cast cv w (attach (TyRecCon {pars = ps} t) wf j
       ((p , H.fields f p hp) , H.fields g t ht))

open import Agda.Core.Rules.WellFormed using (WfType)

@0 pi-formation : ∀ {Γ : Context α} {x} (q : Qty) {dom : Type α} {cod : Type (α ▸ x)}
  → Γ ⊢ⁱ annotationLevel (typeSort dom) ∶ levelType
  → (Γ , x ∶ dom) ⊢ⁱ annotationLevel (typeSort cod) ∶ levelType
  → (w : WfType Γ dom) → Certified w
  → (z : WfType (Γ , x ∶ dom) cod) → Certified z
  → Kind Γ (piSort (typeSort dom) (typeSort cod))
  → Formed Γ (El (piSort (typeSort dom) (typeSort cod)) (TPi q x dom cod))
pi-formation {Γ = Γ} {x} q {El s u} {El k v} (l , hl) (r , hr) w hw z hz kind =
  let j , h = attach-pi {q = q} l r w z hl hr hw hz kind
  in j , TyPi l r w z , h

@0 lambda : ∀ {Γ : Context α} {x y} {u : Term (α ▸ x)} {a : Type α}
  {q dom} {b : Type (α ▸ y)}
  (let cod : Type (α ▸ x)
       cod = renameTopType (singScope Γ) b
       Δ = Γ , x ∶ dom)
  → ReducesTo Γ (unType a) (TPi q y dom b)
  → Γ ⊢ⁱ annotationLevel (typeSort dom) ∶ levelType
  → Δ ⊢ⁱ annotationLevel (typeSort cod) ∶ levelType
  → TypeCovered Γ dom → TypeCovered Δ cod → Checkable Δ u cod
  → Kind Γ (piSort (typeSort dom) (typeSort cod))
  → Checkable Γ (TLam x u) a
lambda red lo hi domain range body kind wf None env ()
lambda {Γ = Γ} {x} {y} {u} {a} {q} {dom} {b} red lo hi domain range body kind wf (More {{fl}}) env eq
  with lambda-success fl env Γ x u a eq
... | lambda-intro path w ew z ez t et cv with ReducesTo-det red path
...   | refl =
  let (n , f) , hw = domain fl env ew
      wc , hz = range fl env ez
      m , p = body wc fl env et
      j , l , r = H.merge n m
      formed = pi-formation {x = x} q {dom} {renameTopType (singScope Γ) b} lo hi w hw z hz kind
  in cast cv wf (attach (TyLam {q = q} t) formed j (H.form l Γ dom f , H.inspect r t p))
