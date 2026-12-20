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
@0 check-mobile : ∀ {Γ : Context α} {u a} (fl : Fuel) (ρ : TCEnv) → Local Γ → Fragment u → Simple a →
  ∀ {d} → runTCM (checkTypeF {{fl = fl}} Γ u a) ρ ≡ Right d → Certified d × M.Mobile Γ u a
@0 infer-mobile : ∀ {Γ : Context α} {u} (fl : Fuel) (ρ : TCEnv) → Local Γ → Fragment u →
  ∀ {r} → runTCM (inferTypeF {{fl = fl}} Γ u) ρ ≡ Right r → Strong r

check-mobile None ρ g h a ()
check-mobile (More {{fl}}) ρ g h@var a = ordinary fl ρ tt a (infer-mobile (More {{fl}}) ρ g h)
check-mobile (More {{fl}}) ρ g h@(def _) a = ordinary fl ρ tt a (infer-mobile (More {{fl}}) ρ g h)
check-mobile (More {{fl}}) ρ g h@base a = ordinary fl ρ tt a (infer-mobile (More {{fl}}) ρ g h)
check-mobile (More {{fl}}) ρ g h@(rise _) a = ordinary fl ρ tt a (infer-mobile (More {{fl}}) ρ g h)
check-mobile (More {{fl}}) ρ g h@(join _ _) a = ordinary fl ρ tt a (infer-mobile (More {{fl}}) ρ g h)
check-mobile (More {{fl}}) ρ g h@literal a = ordinary fl ρ tt a (infer-mobile (More {{fl}}) ρ g h)
check-mobile (More {{fl}}) ρ g h@level a = ordinary fl ρ tt a (infer-mobile (More {{fl}}) ρ g h)
check-mobile (More {{fl}}) ρ g h@prim-term a = ordinary fl ρ tt a (infer-mobile (More {{fl}}) ρ g h)
check-mobile (More {{fl}}) ρ g h@(universe _) a = ordinary fl ρ tt a (infer-mobile (More {{fl}}) ρ g h)
check-mobile (More {{fl}}) ρ g h@(pi _ _) a = ordinary fl ρ tt a (infer-mobile (More {{fl}}) ρ g h)
check-mobile (More {{fl}}) ρ g h@(app _ _) a = ordinary fl ρ tt a (infer-mobile (More {{fl}}) ρ g h)
check-mobile (More {{fl}}) ρ g h@(ann _ _) a = ordinary fl ρ tt a (infer-mobile (More {{fl}}) ρ g h)
check-mobile {Γ = Γ} {u = TLam x v} {a = El s u} (More {{fl}}) ρ g (lam h) a eq
  with lambda-success fl ρ Γ x v (El s u) eq
... | lambda-intro {q = q} {dom = dom} {b = b} red _ _ _ _ t et cv =
  let p , r = expose a red
      j = substitute (liftBindSubst (idSubst (singScope Γ))) r
      (n , z₁) , mv = check-mobile fl ρ (extend g p) h j et
      k , w = formed {Γ = Γ} p
      i , l , o = H.merge n k
  in cast {t = TyLam {q = q} t} cv (formed a)
    (attach (TyLam t) (formed (arr p j)) i (H.form o Γ dom w , H.inspect l t z₁)) ,
    M.cast cv a (M.lambda {q = q} p j mv)
check-mobile {Γ = Γ} {u = TLet x u v} {a} (More {{fl}}) ρ g (let-in h k) p eq
  with runTCM (inferTypeF {{fl = fl}} Γ u) ρ in et
... | Left _ = case eq of λ ()
... | Right (b , t) with runTCM (checkTypeF {{fl = fl}} Γ (unType b) (sortType (typeSort b))) ρ
...   | Left _ = case eq of λ ()
...   | Right _ with runTCM (checkTypeF {{fl = fl}} (CtxLet Γ x u b) v (weakenType (subBindDrop subRefl) a)) ρ in es
...     | Left _ = case eq of λ ()
...     | Right e =
  let sb , ht , mt = infer-mobile fl ρ g h et
      w = wk-simple (subBindDrop {y = x} subRefl) p
      he , me = check-mobile fl ρ (define g sb) k w es
      n , r = C.join t e ht he
      j = substitute (idSubst (singScope Γ) ▹ x ↦ u) w
      c = attach (TyLet t e) (formed j) n r
  in map-ok (runTCM (convertType Γ (substTop (singScope Γ) u (weakenType (subBindDrop {y = x} subRefl) a)) a) ρ)
    (TyConv (TyLet t e)) eq λ cv _ ed → transport Certified ed (cast {t = TyLet t e} cv (formed p) c) ,
      M.cast cv p (M.let-in′ j mt me)

infer-mobile None ρ g h ()
infer-mobile (More {{fl}}) ρ g (lam _) ()
infer-mobile {u = TVar x} (More {{fl}}) ρ g var refl =
  let p = lookup-simple g x in p , attach TyTVar (formed p) 0 tt , M.variable′ x p
infer-mobile {u = TDef f} (More {{fl}}) (MkTCEnv (sing sig) _) g (def p) refl = p , attach TyDef (formed p) 0 tt , M.global f p
infer-mobile (More {{fl}}) ρ g base refl = lev , attach TyLZero (formed lev) 0 tt , (λ _ → I.zero-level)
infer-mobile (More {{fl}}) ρ g literal refl = prim , attach (TyLit _) (formed prim) 0 tt ,
  (λ _ → TyLit _ , attach (TyLit _) (formed prim) 0 tt)
infer-mobile (More {{fl}}) ρ g level refl = sort z , attach TyLevel (formed (sort z)) 0 tt , M.type-code lev
infer-mobile (More {{fl}}) ρ g prim-term refl = sort z , attach (TyPrimTy _) (formed (sort z)) 0 tt , M.type-code prim
infer-mobile {Γ = Γ} {u = TLSuc u} (More {{fl}}) ρ g (rise h) eq
  with runTCM (checkTypeF {{fl = fl}} Γ u levelType) ρ in et
... | Left _ = case eq of λ ()
... | Right t =
  let (n , ht) , mt = check-mobile fl ρ g h lev et
  in done (TyLSuc t) eq lev (attach (TyLSuc t) (formed lev) n ht) (λ cw → I.successor (mt cw))
infer-mobile {Γ = Γ} {u = TLMax u v} (More {{fl}}) ρ g (join h k) eq
  with runTCM (checkTypeF {{fl = fl}} Γ u levelType) ρ in et
... | Left _ = case eq of λ ()
... | Right t with runTCM (checkTypeF {{fl = fl}} Γ v levelType) ρ in es
...   | Left _ = case eq of λ ()
...   | Right e =
  let ht , mt = check-mobile fl ρ g h lev et
      he , me = check-mobile fl ρ g k lev es
      n , p = C.join t e ht he
  in done (TyLMax t e) eq lev (attach (TyLMax t e) (formed lev) n p) (λ cw → I.maximum-level (mt cw) (me cw))
infer-mobile {Γ = Γ} {u = TSort (STyp l)} (More {{fl}}) ρ g (universe h) eq
  with runTCM (checkTypeF {{fl = fl}} Γ l levelType) ρ in et
... | Left _ = case eq of λ ()
... | Right t =
  let (n , ht) , mt = check-mobile fl ρ g (numeric h) lev et
  in done (TyType t) eq (sort (s′ h)) (attach (TyType t) (formed (sort (s′ h))) n ht) (M.type-code (sort h))
infer-mobile {Γ = Γ} {u = TPi q x a@(El s u) b@(El k v)} (More {{fl}}) ρ g (pi p r) eq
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
      g′ = extend {x = x} g p
      c = attach-pi {q = q} l j t e
        (fst (check-mobile fl ρ g (level-code h) lev el))
        (fst (check-mobile fl ρ g′ (level-code f) lev ej))
        (fst (check-mobile fl ρ g (code p) (higher h) et))
        (fst (check-mobile fl ρ g′ (code r) (higher f) ee))
        (kind (pi-finite h f))
  in done (TyPi l j t e) eq (higher (pi-finite h f)) c (M.type-code (arr {q = q} p r))
infer-mobile {Γ = Γ} {u = TApp u v} (More {{fl}}) ρ g (app p r) eq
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
  let sf , ht , mt = infer-mobile fl ρ g p et
      sa , sb = expose sf red
      he , me = check-mobile fl ρ g r sa ee
      cv = CType CSortRefl (CTRedL red CTRefl)
      w = transport (λ z → Simple (El s z)) (ReducesTo-det (fixed sf) red) sf
      t′ = TyConv {b = El s (TPi q x a b)} t cv
      n , z₁ = C.join t′ e (cast {t = t} cv (formed w) ht) he
      j = substitute (idSubst (singScope Γ) ▹ x ↦ v) sb
  in done (TyApp t′ e) eq j (attach (TyApp t′ e) (formed j) n z₁) (M.apply j (M.cast cv w mt) me)
infer-mobile {Γ = Γ} {u = TAnn u a} (More {{fl}}) ρ g (ann h p) eq
  with runTCM (checkTypeF {{fl = fl}} Γ (annotationLevel (typeSort a)) levelType) ρ in el
... | Left _ = case eq of λ ()
... | Right l with runTCM (checkTypeF {{fl = fl}} Γ (unType a) (sortType (typeSort a))) ρ in ew
...   | Left _ = case eq of λ ()
...   | Right w with runTCM (checkTypeF {{fl = fl}} Γ u a) ρ in et
...     | Left _ = case eq of λ ()
...     | Right t =
  let k = finite p
      (n , hl) , _ = check-mobile fl ρ g (level-code k) lev el
      ct , mt = check-mobile fl ρ g h p et
      j , hw , ht = C.join w t (fst (check-mobile fl ρ g (code p) (higher k) ew)) ct
      i , d , e = H.merge n j
  in done (TyAnn l w t) eq p (attach (TyAnn l w t) (formed p) i
       (H.inspect d l hl , H.inspect e w hw , H.inspect e t ht)) (M.annotation p mt)
infer-mobile {Γ = Γ} {u = TLet x u v} (More {{fl}}) ρ g (let-in p r) eq
  with runTCM (inferTypeF {{fl = fl}} Γ u) ρ in et
... | Left _ = case eq of λ ()
... | Right (a , t) with runTCM (checkTypeF {{fl = fl}} Γ (unType a) (sortType (typeSort a))) ρ
...   | Left _ = case eq of λ ()
...   | Right _ with runTCM (inferTypeF {{fl = fl}} (CtxLet Γ x u a) v) ρ in ee
...     | Left _ = case eq of λ ()
...     | Right (b , e) with runTCM (checkTypeF {{fl = fl}} (CtxLet Γ x u a) (unType b) (sortType (typeSort b))) ρ
...       | Left _ = case eq of λ ()
...       | Right _ =
  let sa , ht , mt = infer-mobile fl ρ g p et
      sb , he , me = infer-mobile fl ρ (define g sa) r ee
      n , c = C.join t e ht he
      j = substitute (idSubst (singScope Γ) ▹ x ↦ u) sb
  in done (TyLet t e) eq j (attach (TyLet t e) (formed j) n c) (M.let-in′ j mt me)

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

@0 checked : ∀ {Γ : Context α} {u a} (ρ : TCEnv) → Local Γ → Fragment u → Simple a →
  ∀ {d} → runTCM (checkType Γ u a) ρ ≡ Right d → Certified d
checked ρ g h p eq = check (tcFuel ρ) ρ g h p (check-worker ρ eq)

@0 inferred : ∀ {Γ : Context α} {u} (ρ : TCEnv) → Local Γ → Fragment u →
  ∀ {r} → runTCM (inferType Γ u) ρ ≡ Right r → Result r
inferred {Γ = Γ} {u} ρ g h eq =
  infer (tcFuel ρ) ρ g h (infer-worker {Γ = Γ} {u} ρ eq)

@0 supports : ∀ {Γ : Context α} {a} → Local Γ → Simple a → W.Supports Γ a
supports g p =
  (λ fl ρ → check fl ρ g (level-code (finite p)) lev) ,
  (λ _ fl ρ → check fl ρ g (code p) (higher (finite p)))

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

@0 regular-check : ∀ {Γ : Context α} {u a} (ρ : TCEnv) → Local Γ → Fragment u → Simple a →
  ∀ {d : Γ ⊢ u ∶ a} {w : WfType Γ a} →
  runTCM (checkRegular Γ u a) ρ ≡ Right (d , w) → Certified d × Certified w
regular-check {Γ = Γ} {u} {a} ρ g h p eq
  with runTCM (checkFormationF {{fl = tcFuel ρ}} Γ a) ρ in ew
... | Left _ = case eq of λ ()
... | Right w with runTCM (checkTypeF {{fl = tcFuel ρ}} Γ u a) ρ in ed
...   | Left _ = case eq of λ ()
...   | Right d with eq
...     | refl = check (tcFuel ρ) ρ g h p ed ,
  W.expand a w (snd (W.validate (tcFuel ρ) ρ Γ a (supports g p) ew))

@0 regular-infer : ∀ {Γ : Context α} {u} (ρ : TCEnv) → Local Γ → Fragment u →
  ∀ {a} {d : Γ ⊢ u ∶ a} {w : WfType Γ a} →
  runTCM (inferRegular Γ u) ρ ≡ Right (a , d , w) → Simple a × (Certified d × Certified w)
regular-infer {Γ = Γ} {u} ρ g h eq
  with runTCM (inferTypeF {{fl = tcFuel ρ}} Γ u) ρ in ed
... | Left _ = case eq of λ ()
... | Right (a , d) with runTCM (checkFormationF {{fl = tcFuel ρ}} Γ a) ρ in ew
...   | Left _ = case eq of λ ()
...   | Right w with eq
...     | refl =
  let p , c = infer (tcFuel ρ) ρ g h ed
  in p , c , W.expand a w (snd (W.validate (tcFuel ρ) ρ Γ a (supports g p) ew))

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
