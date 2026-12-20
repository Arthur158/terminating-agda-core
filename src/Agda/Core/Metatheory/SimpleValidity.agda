{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.TypeCheck
open import Agda.Core.Checkers.Converter using (convertType; reduceToPi)
open import Agda.Core.Metatheory.SimpleFormation
open import Agda.Core.Metatheory.CoreTypingMetatheory using (ReducesTo-det)
open import Agda.Core.Metatheory.CheckerCoverage using (attach; attach-pi)
open import Agda.Core.Metatheory.CheckerTransfer using (check-worker; infer-worker; map-ok; bind-ok)
open import Agda.Core.Metatheory.CheckerAgreement using (Ordinary; factor)
open import Agda.Core.Metatheory.CheckerIntroductions using (lambda-success; lambda-intro)
open import Agda.Core.Metatheory.IntroductionCoverage using (cast)
import Agda.Core.Metatheory.CheckerCoverage as C
import Agda.Core.Metatheory.IntrinsicDepth as H

import Agda.Core.Metatheory.SimpleAccess as A
import Agda.Core.Metatheory.SimpleWeakening as M
import Agda.Core.Metatheory.IntrinsicSubstitution as I

module Agda.Core.Metatheory.SimpleValidity
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name

@0 Strong : ∀ {Γ : Context α} {u} → (Σ[ a ∈ Type α ] Γ ⊢ u ∶ a) → Set
Strong {Γ = Γ} {u} (a , d) = Simple a × (Certified d × M.Mobile Γ u a)

private
  @0 done : ∀ {Γ : Context α} {u a} {r : Σ[ b ∈ Type α ] Γ ⊢ u ∶ b}
    (d : Γ ⊢ u ∶ a) → Right {a = TCError} (a , d) ≡ Right r →
    Simple a → Certified d → M.Mobile Γ u a → Strong r
  done d refl h c w = h , c , w

  @0 ordinary : ∀ (fl : Fuel) (ρ : TCEnv) {Γ : Context α} {u a} {d : Γ ⊢ u ∶ a} →
    Ordinary u → Simple a →
    (∀ {r} → runTCM (inferTypeF {{fl = More {{fl}}}} Γ u) ρ ≡ Right r → Strong r) →
    runTCM (checkTypeF {{fl = More {{fl}}}} Γ u a) ρ ≡ Right d → Certified d × M.Mobile Γ u a
  ordinary fl ρ {Γ = Γ} {u} {a} h p syn eq =
    bind-ok (runTCM (inferTypeF {{fl = More {{fl}}}} Γ u) ρ)
      {f = λ r → runTCM (checkCoerce Γ u r a) ρ}
      (trans (sym (factor Γ u h fl ρ a)) eq) λ r er ec →
    map-ok (runTCM (convertType Γ (fst r) a) ρ) (TyConv (snd r)) ec λ cv _ ed →
      let _ , c , w = syn er
      in transport Certified ed (cast {t = snd r} cv (formed p) c) , M.cast cv p w

-- The two workers share one fuel induction. Ordinary checking invokes
-- inference at the same fuel. Inference only calls smaller workers.
@0 check-using : ∀ {Γ : Context α} {P : NameIn α → Set} {u a} (fl : Fuel) (ρ : TCEnv) → A.Sound P Γ → (h : Fragment u) → A.Uses P h → Simple a →
  ∀ {d} → runTCM (checkTypeF {{fl = fl}} Γ u a) ρ ≡ Right d → Certified d × M.Mobile Γ u a
@0 infer-using : ∀ {Γ : Context α} {P : NameIn α → Set} {u} (fl : Fuel) (ρ : TCEnv) → A.Sound P Γ → (h : Fragment u) → A.Uses P h →
  ∀ {r} → runTCM (inferTypeF {{fl = fl}} Γ u) ρ ≡ Right r → Strong r

check-using None ρ g h _ a ()
check-using (More {{fl}}) ρ g h@var access a = ordinary fl ρ tt a (infer-using (More {{fl}}) ρ g h access)
check-using (More {{fl}}) ρ g h@(def _) access a = ordinary fl ρ tt a (infer-using (More {{fl}}) ρ g h access)
check-using (More {{fl}}) ρ g h@base access a = ordinary fl ρ tt a (infer-using (More {{fl}}) ρ g h access)
check-using (More {{fl}}) ρ g h@(rise _) access a = ordinary fl ρ tt a (infer-using (More {{fl}}) ρ g h access)
check-using (More {{fl}}) ρ g h@(join _ _) access a = ordinary fl ρ tt a (infer-using (More {{fl}}) ρ g h access)
check-using (More {{fl}}) ρ g h@literal access a = ordinary fl ρ tt a (infer-using (More {{fl}}) ρ g h access)
check-using (More {{fl}}) ρ g h@level access a = ordinary fl ρ tt a (infer-using (More {{fl}}) ρ g h access)
check-using (More {{fl}}) ρ g h@prim-term access a = ordinary fl ρ tt a (infer-using (More {{fl}}) ρ g h access)
check-using (More {{fl}}) ρ g h@(universe _) access a = ordinary fl ρ tt a (infer-using (More {{fl}}) ρ g h access)
check-using (More {{fl}}) ρ g h@(pi _ _) access a = ordinary fl ρ tt a (infer-using (More {{fl}}) ρ g h access)
check-using (More {{fl}}) ρ g h@(app _ _) access a = ordinary fl ρ tt a (infer-using (More {{fl}}) ρ g h access)
check-using (More {{fl}}) ρ g h@(ann _ _) access a = ordinary fl ρ tt a (infer-using (More {{fl}}) ρ g h access)
check-using {Γ = Γ} {u = TLam x v} {a = El s u} (More {{fl}}) ρ g (lam h) access a eq
  with lambda-success fl ρ Γ x v (El s u) eq
... | lambda-intro {q = q} {dom = dom} {b = b} red _ _ _ _ t et cv =
  let p , r = expose a red
      j = substitute (liftBindSubst (idSubst (singScope Γ))) r
      (n , z₁) , mv = check-using fl ρ (A.under {Γ = Γ} {x = x} g p) h access j et
      k , w = formed {Γ = Γ} p
      i , l , o = H.merge n k
  in cast {t = TyLam {q = q} t} cv (formed a)
    (attach (TyLam t) (formed (arr p j)) i (H.form o Γ dom w , H.inspect l t z₁)) ,
    M.cast cv a (M.lambda {q = q} p j mv)
check-using {Γ = Γ} {u = TLet x u v} {a} (More {{fl}}) ρ g (let-in h k) (left , right) p eq
  with runTCM (inferTypeF {{fl = fl}} Γ u) ρ in et
... | Left _ = case eq of λ ()
... | Right (b , t) with runTCM (checkTypeF {{fl = fl}} Γ (unType b) (sortType (typeSort b))) ρ
...   | Left _ = case eq of λ ()
...   | Right _ with runTCM (checkTypeF {{fl = fl}} (CtxLet Γ x u b) v (weakenType (subBindDrop subRefl) a)) ρ in es
...     | Left _ = case eq of λ ()
...     | Right e =
  let sb , ht , mt = infer-using fl ρ g h left et
      w = wk-simple (subBindDrop {y = x} subRefl) p
      he , me = check-using fl ρ (A.under-let {Γ = Γ} {x = x} {v = u} g sb) k right w es
      n , r = C.join t e ht he
      j = substitute (idSubst (singScope Γ) ▹ x ↦ u) w
      c = attach (TyLet t e) (formed j) n r
  in map-ok (runTCM (convertType Γ (substTop (singScope Γ) u (weakenType (subBindDrop {y = x} subRefl) a)) a) ρ)
    (TyConv (TyLet t e)) eq λ cv _ ed → transport Certified ed (cast {t = TyLet t e} cv (formed p) c) ,
      M.cast cv p (M.let-in′ j mt me)

infer-using None ρ g h _ ()
infer-using (More {{fl}}) ρ g (lam _) _ ()
infer-using {u = TVar x} (More {{fl}}) ρ g var access refl =
  let p = g x access in p , attach TyTVar (formed p) 0 tt , M.variable′ x p
infer-using {u = TDef f} (More {{fl}}) (MkTCEnv (sing sig) _) g (def p) _ refl = p , attach TyDef (formed p) 0 tt , M.global f p
infer-using (More {{fl}}) ρ g base _ refl = lev , attach TyLZero (formed lev) 0 tt , (λ _ → I.zero-level)
infer-using (More {{fl}}) ρ g literal _ refl = prim , attach (TyLit _) (formed prim) 0 tt ,
  (λ _ → TyLit _ , attach (TyLit _) (formed prim) 0 tt)
infer-using (More {{fl}}) ρ g level _ refl = sort z , attach TyLevel (formed (sort z)) 0 tt , M.type-code lev
infer-using (More {{fl}}) ρ g prim-term _ refl = sort z , attach (TyPrimTy _) (formed (sort z)) 0 tt , M.type-code prim
infer-using {Γ = Γ} {u = TLSuc u} (More {{fl}}) ρ g (rise h) access eq
  with runTCM (checkTypeF {{fl = fl}} Γ u levelType) ρ in et
... | Left _ = case eq of λ ()
... | Right t =
  let (n , ht) , mt = check-using fl ρ g h access lev et
  in done (TyLSuc t) eq lev (attach (TyLSuc t) (formed lev) n ht) (λ cw → I.successor (mt cw))
infer-using {Γ = Γ} {u = TLMax u v} (More {{fl}}) ρ g (join h k) (left , right) eq
  with runTCM (checkTypeF {{fl = fl}} Γ u levelType) ρ in et
... | Left _ = case eq of λ ()
... | Right t with runTCM (checkTypeF {{fl = fl}} Γ v levelType) ρ in es
...   | Left _ = case eq of λ ()
...   | Right e =
  let ht , mt = check-using fl ρ g h left lev et
      he , me = check-using fl ρ g k right lev es
      n , p = C.join t e ht he
  in done (TyLMax t e) eq lev (attach (TyLMax t e) (formed lev) n p) (λ cw → I.maximum-level (mt cw) (me cw))
infer-using {Γ = Γ} {u = TSort (STyp l)} (More {{fl}}) ρ g (universe h) _ eq
  with runTCM (checkTypeF {{fl = fl}} Γ l levelType) ρ in et
... | Left _ = case eq of λ ()
... | Right t =
  let (n , ht) , mt = check-using fl ρ g (numeric h) (A.heights _ h) lev et
  in done (TyType t) eq (sort (s′ h)) (attach (TyType t) (formed (sort (s′ h))) n ht) (M.type-code (sort h))
infer-using {Γ = Γ} {u = TPi q x a@(El s u) b@(El k v)} (More {{fl}}) ρ g (pi p r) _ eq
  with runTCM (checkTypeF {{fl = fl}} Γ (annotationLevel s) levelType) ρ in el
... | Left _ = case eq of λ ()
... | Right l with runTCM (checkTypeF {{fl = fl}} (Γ , x ∶ a) (annotationLevel k) levelType) ρ in ej
...   | Left _ = case eq of λ ()
...   | Right j with runTCM (checkTypeF {{fl = fl}} Γ u (sortType s)) ρ in et
...     | Left _ = case eq of λ ()
...     | Right t with runTCM (checkTypeF {{fl = fl}} (Γ , x ∶ a) v (sortType k)) ρ in ee
...       | Left _ = case eq of λ ()
...       | Right e =
  let h = finite p
      f = finite r
      g′ = A.under {Γ = Γ} {x = x} g p
      c = attach-pi {q = q} l j t e
        (fst (check-using fl ρ g (level-code h) (A.levels _ h) lev el))
        (fst (check-using fl ρ g′ (level-code f) (A.levels _ f) lev ej))
        (fst (check-using fl ρ g (code p) (A.codes _ p) (higher h) et))
        (fst (check-using fl ρ g′ (code r) (A.codes _ r) (higher f) ee))
        (kind (pi-finite h f))
  in done (TyPi l j t e) eq (higher (pi-finite h f)) c (M.type-code (arr {q = q} p r))
infer-using {Γ = Γ} {u = TApp u v} (More {{fl}}) ρ g (app p r) (left , right) eq
  with runTCM (inferTypeF {{fl = fl}} Γ u) ρ in et
... | Left _ = case eq of λ ()
... | Right (El s f , t) with runTCM (reduceToPi Γ f "couldn't reduce term to a pi type") ρ
...   | Left _ = case eq of λ ()
...   | Right (q , (⟨ x ⟩ ((a , b) ⟨ red ⟩)))
  with runTCM (checkTypeF {{fl = fl}} Γ (TPi q x a b) (sortType s)) ρ
...     | Left _ = case eq of λ ()
...     | Right _ with runTCM (checkTypeF {{fl = fl}} Γ v a) ρ in ee
...       | Left _ = case eq of λ ()
...       | Right e =
  let sf , ht , mt = infer-using fl ρ g p left et
      sa , sb = expose sf red
      he , me = check-using fl ρ g r right sa ee
      cv = CType CSortRefl (CTRedL red CTRefl)
      w = transport (λ z → Simple (El s z)) (ReducesTo-det (fixed sf) red) sf
      t′ = TyConv {b = El s (TPi q x a b)} t cv
      n , z₁ = C.join t′ e (cast {t = t} cv (formed w) ht) he
      j = substitute (idSubst (singScope Γ) ▹ x ↦ v) sb
  in done (TyApp t′ e) eq j (attach (TyApp t′ e) (formed j) n z₁) (M.apply j (M.cast cv w mt) me)
infer-using {Γ = Γ} {u = TAnn u a} (More {{fl}}) ρ g (ann h p) access eq
  with runTCM (checkTypeF {{fl = fl}} Γ (annotationLevel (typeSort a)) levelType) ρ in el
... | Left _ = case eq of λ ()
... | Right l with runTCM (checkTypeF {{fl = fl}} Γ (unType a) (sortType (typeSort a))) ρ in ew
...   | Left _ = case eq of λ ()
...   | Right w with runTCM (checkTypeF {{fl = fl}} Γ u a) ρ in et
...     | Left _ = case eq of λ ()
...     | Right t =
  let k = finite p
      (n , hl) , _ = check-using fl ρ g (level-code k) (A.levels _ k) lev el
      ct , mt = check-using fl ρ g h access p et
      j , hw , ht = C.join w t (fst (check-using fl ρ g (code p) (A.codes _ p) (higher k) ew)) ct
      i , d , e = H.merge n j
  in done (TyAnn l w t) eq p (attach (TyAnn l w t) (formed p) i
       (H.inspect d l hl , H.inspect e w hw , H.inspect e t ht)) (M.annotation p mt)
infer-using {Γ = Γ} {u = TLet x u v} (More {{fl}}) ρ g (let-in p r) (left , right) eq
  with runTCM (inferTypeF {{fl = fl}} Γ u) ρ in et
... | Left _ = case eq of λ ()
... | Right (a , t) with runTCM (checkTypeF {{fl = fl}} Γ (unType a) (sortType (typeSort a))) ρ
...   | Left _ = case eq of λ ()
...   | Right _ with runTCM (inferTypeF {{fl = fl}} (CtxLet Γ x u a) v) ρ in ee
...     | Left _ = case eq of λ ()
...     | Right (b , e) with runTCM (checkTypeF {{fl = fl}} (CtxLet Γ x u a) (unType b) (sortType (typeSort b))) ρ
...       | Left _ = case eq of λ ()
...       | Right _ =
  let sa , ht , mt = infer-using fl ρ g p left et
      sb , he , me = infer-using fl ρ (A.under-let {Γ = Γ} {x = x} {v = u} g sa) r right ee
      n , c = C.join t e ht he
      j = substitute (idSubst (singScope Γ) ▹ x ↦ u) sb
  in done (TyLet t e) eq j (attach (TyLet t e) (formed j) n c) (M.let-in′ j mt me)

@0 check-input : ∀ {Γ : Context α} {u a} (fl : Fuel) (ρ : TCEnv) → A.Input Γ u → Simple a →
  ∀ {d} → runTCM (checkTypeF {{fl = fl}} Γ u a) ρ ≡ Right d → Certified d × M.Mobile Γ u a
check-input {Γ = Γ} fl ρ (h , r) = check-using fl ρ (A.direct {Γ = Γ}) h r

@0 infer-input : ∀ {Γ : Context α} {u} (fl : Fuel) (ρ : TCEnv) → A.Input Γ u →
  ∀ {r} → runTCM (inferTypeF {{fl = fl}} Γ u) ρ ≡ Right r → Strong r
infer-input {Γ = Γ} fl ρ (h , r) = infer-using fl ρ (A.direct {Γ = Γ}) h r

-- The original whole-context interface is a special case.
@0 check-mobile : ∀ {Γ : Context α} {u a} (fl : Fuel) (ρ : TCEnv) → Local Γ → Fragment u → Simple a →
  ∀ {d} → runTCM (checkTypeF {{fl = fl}} Γ u a) ρ ≡ Right d → Certified d × M.Mobile Γ u a
@0 infer-mobile : ∀ {Γ : Context α} {u} (fl : Fuel) (ρ : TCEnv) → Local Γ → Fragment u →
  ∀ {r} → runTCM (inferTypeF {{fl = fl}} Γ u) ρ ≡ Right r → Strong r

check-mobile fl ρ g h = check-input fl ρ (A.local-input g h)
infer-mobile fl ρ g h = infer-input fl ρ (A.local-input g h)

@0 Result : ∀ {Γ : Context α} {u} → (Σ[ a ∈ Type α ] Γ ⊢ u ∶ a) → Set
Result (a , d) = Simple a × Certified d

@0 check : ∀ {Γ : Context α} {u a} (fl : Fuel) (ρ : TCEnv) → Local Γ → Fragment u → Simple a →
  ∀ {d} → runTCM (checkTypeF {{fl = fl}} Γ u a) ρ ≡ Right d → Certified d
@0 infer : ∀ {Γ : Context α} {u} (fl : Fuel) (ρ : TCEnv) → Local Γ → Fragment u →
  ∀ {r} → runTCM (inferTypeF {{fl = fl}} Γ u) ρ ≡ Right r → Result r

check fl ρ g h p eq = fst (check-mobile fl ρ g h p eq)
infer fl ρ g h eq = let p , t , _ = infer-mobile fl ρ g h eq in p , t

-- No separate depth budget or reference derivation. The result names
-- the exact proof produced at the supplied environment and fuel.
import Agda.Core.Metatheory.WorkerFormation as W
import Agda.Core.Metatheory.CheckPath as P
import Agda.Core.Metatheory.RecursiveValidity as V

@0 checked-input : ∀ {Γ : Context α} {u a} (ρ : TCEnv) → A.Input Γ u → Simple a →
  ∀ {d} → runTCM (checkType Γ u a) ρ ≡ Right d → Certified d
checked-input ρ h p eq = fst (check-input (tcFuel ρ) ρ h p (check-worker ρ eq))

@0 inferred-input : ∀ {Γ : Context α} {u} (ρ : TCEnv) → A.Input Γ u →
  ∀ {r} → runTCM (inferType Γ u) ρ ≡ Right r → Result r
inferred-input {Γ = Γ} {u} ρ h eq =
  let p , c , _ = infer-input (tcFuel ρ) ρ h (infer-worker {Γ = Γ} {u} ρ eq)
  in p , c

@0 checked : ∀ {Γ : Context α} {u a} (ρ : TCEnv) → Local Γ → Fragment u → Simple a →
  ∀ {d} → runTCM (checkType Γ u a) ρ ≡ Right d → Certified d
checked ρ g h = checked-input ρ (A.local-input g h)

@0 inferred : ∀ {Γ : Context α} {u} (ρ : TCEnv) → Local Γ → Fragment u →
  ∀ {r} → runTCM (inferType Γ u) ρ ≡ Right r → Result r
inferred {Γ = Γ} ρ g h = inferred-input {Γ = Γ} ρ (A.local-input g h)

-- Simple annotations are closed with respect to the ambient context.
@0 supports-simple : ∀ {Γ : Context α} {a} → Simple a → W.Supports Γ a
supports-simple {Γ = Γ} p =
  (λ fl ρ eq → fst (check-input fl ρ (level-code (finite p) , A.levels (A.Entry Γ) (finite p)) lev eq)) ,
  (λ _ fl ρ eq → fst (check-input fl ρ (code p , A.codes (A.Entry Γ) p) (higher (finite p)) eq))

@0 supports : ∀ {Γ : Context α} {a} → Local Γ → Simple a → W.Supports Γ a
supports _ = supports-simple

@0 discharge : ∀ {Γ : Context α} {u a} (ρ : TCEnv) → Local Γ → Fragment u → Simple a →
  ∀ {d} (eq : runTCM (checkType Γ u a) ρ ≡ Right d) → P.Below (P.path ρ eq)
discharge ρ g h p eq = snd (P.necessary (P.path ρ eq) (checked ρ g h p eq))

@0 premises : ∀ {Γ : Context α} {u a} (ρ : TCEnv) → Local Γ → Fragment u → Simple a →
  ∀ {d} → runTCM (checkType Γ u a) ρ ≡ Right d → V.Every V.Local d
premises ρ g h p {d} eq = V.necessary d (checked ρ g h p eq)

@0 inferred-premises : ∀ {Γ : Context α} {u} (ρ : TCEnv) → Local Γ → Fragment u →
  ∀ {r} → runTCM (inferType Γ u) ρ ≡ Right r → V.Every V.Local (snd r)
inferred-premises ρ g h {r} eq = V.necessary (snd r) (snd (inferred ρ g h eq))

-- The regular entry points retain the formation witness. Certify the
-- exact witness selected there, including its final conversion.
open import Agda.Core.Rules.WellFormed using (WfType)

@0 regular-check-input : ∀ {Γ : Context α} {u a} (ρ : TCEnv) → A.Input Γ u → Simple a →
  ∀ {d : Γ ⊢ u ∶ a} {w : WfType Γ a} →
  runTCM (checkRegular Γ u a) ρ ≡ Right (d , w) → Certified d × Certified w
regular-check-input {Γ = Γ} {u} {a} ρ h p eq
  with runTCM (checkFormationF {{fl = tcFuel ρ}} Γ a) ρ in ew
... | Left _ = case eq of λ ()
... | Right w with runTCM (checkTypeF {{fl = tcFuel ρ}} Γ u a) ρ in ed
...   | Left _ = case eq of λ ()
...   | Right d with eq
...     | refl = fst (check-input (tcFuel ρ) ρ h p ed) ,
  W.expand a w (snd (W.validate (tcFuel ρ) ρ Γ a (supports-simple p) ew))

@0 regular-infer-input : ∀ {Γ : Context α} {u} (ρ : TCEnv) → A.Input Γ u →
  ∀ {a} {d : Γ ⊢ u ∶ a} {w : WfType Γ a} →
  runTCM (inferRegular Γ u) ρ ≡ Right (a , d , w) → Simple a × (Certified d × Certified w)
regular-infer-input {Γ = Γ} {u} ρ h eq
  with runTCM (inferTypeF {{fl = tcFuel ρ}} Γ u) ρ in ed
... | Left _ = case eq of λ ()
... | Right (a , d) with runTCM (checkFormationF {{fl = tcFuel ρ}} Γ a) ρ in ew
...   | Left _ = case eq of λ ()
...   | Right w with eq
...     | refl =
  let p , c , _ = infer-input (tcFuel ρ) ρ h ed
  in p , c , W.expand a w (snd (W.validate (tcFuel ρ) ρ Γ a (supports-simple p) ew))

@0 regular-check : ∀ {Γ : Context α} {u a} (ρ : TCEnv) → Local Γ → Fragment u → Simple a →
  ∀ {d : Γ ⊢ u ∶ a} {w : WfType Γ a} →
  runTCM (checkRegular Γ u a) ρ ≡ Right (d , w) → Certified d × Certified w
regular-check ρ g h = regular-check-input ρ (A.local-input g h)

@0 regular-infer : ∀ {Γ : Context α} {u} (ρ : TCEnv) → Local Γ → Fragment u →
  ∀ {a} {d : Γ ⊢ u ∶ a} {w : WfType Γ a} →
  runTCM (inferRegular Γ u) ρ ≡ Right (a , d , w) → Simple a × (Certified d × Certified w)
regular-infer {Γ = Γ} ρ g h = regular-infer-input {Γ = Γ} ρ (A.local-input g h)

-- Select a premise even across a scope change. Its result has a
-- certified formation derivation in the actual context of that node.
@0 at-check : ∀ {@0 β} {Γ : Context α} {Δ : Context β} {u a v b}
  (ρ : TCEnv) → Local Γ → Fragment u → Simple a →
  ∀ {d : Γ ⊢ u ∶ a} {t : Δ ⊢ v ∶ b} →
  runTCM (checkType Γ u a) ρ ≡ Right d → V.Select d t → V.ValidType Δ b
at-check ρ g h p eq sel = V.at-premise sel (checked ρ g h p eq)

@0 at-inference : ∀ {@0 β} {Γ : Context α} {Δ : Context β} {u a v b}
  (ρ : TCEnv) → Local Γ → Fragment u →
  ∀ {d : Γ ⊢ u ∶ a} {t : Δ ⊢ v ∶ b} →
  runTCM (inferType Γ u) ρ ≡ Right (a , d) → V.Select d t → V.ValidType Δ b
at-inference ρ g h eq sel = V.at-premise sel (snd (inferred ρ g h eq))
