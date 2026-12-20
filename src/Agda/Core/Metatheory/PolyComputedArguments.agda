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
open import Agda.Core.Checkers.Converter using (convertType)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (ConvType-wk)
open import Agda.Core.Metatheory.IntrinsicUniverses using (level-kind; level-type; sort-formed; next-kind)
open import Agda.Core.Metatheory.CheckerTransfer using (bind-ok; map-ok)
open import Agda.Core.Metatheory.CheckerAgreement using (Ordinary; factor)
open import Agda.Core.Metatheory.IntroductionCoverage using (cast)
open import Agda.Core.Metatheory.SimpleWeakening using (Mobile)
open import Agda.Core.Metatheory.PolyChecking using (Argument; Chain; step-chain)
open import Agda.Core.Metatheory.PolyFamilies using (more; advance)
open import Agda.Core.Metatheory.PolyImages using (Image; here)
import Agda.Core.Metatheory.CheckerCoverage as C
import Agda.Core.Metatheory.IntrinsicSubstitution as I
import Agda.Core.Metatheory.SimpleFormation as S
open import Agda.Core.Metatheory.SimpleAccess using (Input; local-input)
import Agda.Core.Metatheory.PolyImages as Images
import Agda.Core.Metatheory.SimpleValidity as V
import Agda.Core.Metatheory.IntrinsicDepth as H

module Agda.Core.Metatheory.PolyComputedArguments
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 v l : Term α
  @0 a b : Type α

-- Only two uses of a substituted argument are possible in the family
-- grammar. In each case its use site supplies the target formation.
@0 Plain : Term α → Set
Plain {α} v = ∀ {@0 β} (p : α ⊆ β) (l : Term β) → boundary (El (STyp l) (weakenTerm p v)) ≡ descend

@0 converted : ∀ {Γ : Context α} {v b a} → Plain v → Mobile Γ v b → Γ ⊢ b ≅ᵀ a → Image Γ v a
converted {Γ = Γ} {v = v} {b = b} {a = a} plain h cv {Δ = Δ} {p} cw = lo , hi
  where
  @0 lo : weakenType p a ≡ levelType → Δ ⊢ⁱ weakenTerm p v ∶ levelType
  lo e = I.cast (h cw) (transport (λ t → Δ ⊢ weakenType p b ≅ᵀ t) e (ConvType-wk cw cv)) level-type

  @0 hi : ∀ l → weakenType p a ≡ sortType (STyp l) → Δ ⊢ⁱ l ∶ levelType →
    I.Formed Δ (El (STyp l) (weakenTerm p v))
  hi l e (d , n , z) =
    let c = transport (λ t → Δ ⊢ weakenType p b ≅ᵀ t) e (ConvType-wk cw cv)
        t , m , r = I.cast (h cw) c (sort-formed {s = STyp l} (n , d , z))
    in m , t , transport (λ z → Extra z m Δ (El (STyp l) (weakenTerm p v)) t) (sym (plain p l)) r

@0 Offer : (Γ : Context α) → Term α → Type α → Set
Offer Γ v a = I.Formed Γ a → Argument Γ v a

-- A successful level check supplies both the actual certificate and
-- a typing stable under weakening. Different grammars can provide it.
@0 LevelCheck : Context α → Term α → Set
LevelCheck Γ v = (fl : Fuel) (ρ : TCEnv) → ∀ {d} →
  runTCM (checkTypeF {{fl = fl}} Γ v levelType) ρ ≡ Right d →
  Certified d × Mobile Γ v levelType

@0 simple-level : Input Γ v → LevelCheck Γ v
simple-level p fl ρ = V.check-input fl ρ p S.lev

@0 offer-computation : LevelCheck Γ v → Offer Γ v levelType
offer-computation p _ fl ρ eq = let c , m = p fl ρ eq in c , Images.level m

@0 computed-level : Input Γ v → Offer Γ v levelType
computed-level p = offer-computation (simple-level p)

@0 ordinary-input : Input Γ v → Ordinary v → Plain v → Offer Γ v a
ordinary-input p o plain w None ρ ()
ordinary-input {Γ = Γ} {v = v} {a = a} p o plain w (More {{fl}}) ρ eq =
  bind-ok (runTCM (inferTypeF {{fl = More {{fl}}}} Γ v) ρ)
    {f = λ r → runTCM (checkCoerce Γ v r a) ρ}
    (trans (sym (factor Γ v o fl ρ a)) eq) λ r er ec →
  map-ok (runTCM (convertType Γ (fst r) a) ρ) (TyConv (snd r)) ec λ cv _ ed →
    let _ , c , h = V.infer-input (More {{fl}}) ρ p er
    in transport Certified ed (cast {t = snd r} cv w c) , converted plain h cv

-- Universe and Level codes have additional formation obligations.
private
  @0 level-cert : ∀ {Γ : Context α} → Certified (TyLevel {Γ = Γ})
  level-cert = C.attach TyLevel (sort-formed {s = levelSort} level-kind) 0 tt

  @0 level-extra : ∀ {Γ : Context α} {l n} {cv : Γ ⊢ sortType levelSort ≅ᵀ sortType (STyp l)} →
    (h : Head (El (STyp l) TLevel)) → Tree n (TyConv TyLevel cv) → Extra (tag h) n Γ (El (STyp l) TLevel) (TyConv TyLevel cv)
  level-extra level-head t = tt
  level-extra other-head t = t

  @0 level-image : Γ ⊢ sortType levelSort ≅ᵀ a → Image Γ TLevel a
  level-image {a = a} cv {Δ = Δ} {p} cw = lo , hi
    where
    @0 lo : weakenType p a ≡ levelType → Δ ⊢ⁱ TLevel ∶ levelType
    lo e = I.cast (TyLevel , level-cert)
      (transport (λ t → Δ ⊢ sortType levelSort ≅ᵀ t) e (ConvType-wk cw cv)) level-type

    @0 hi : ∀ l → weakenType p a ≡ sortType (STyp l) → Δ ⊢ⁱ l ∶ levelType → I.Formed Δ (El (STyp l) TLevel)
    hi l e (d , n , z) =
      let c = transport (λ t → Δ ⊢ sortType levelSort ≅ᵀ t) e (ConvType-wk cw cv)
          t = TyConv TyLevel c
          m , r = cast {t = TyLevel} c (sort-formed {s = STyp l} (n , d , z)) level-cert
      in m , t , level-extra {cv = c} (classify _) r

  @0 set-image : Mobile Γ l levelType → Γ ⊢ sortType (STyp (TLSuc l)) ≅ᵀ a → Image Γ (TSort (STyp l)) a
  set-image {l = l} {a = a} h cv {Δ = Δ} {p} cw = lo , hi
    where
    k = weakenTerm p l
    @0 lo : weakenType p a ≡ levelType → Δ ⊢ⁱ TSort (STyp k) ∶ levelType
    lo e = I.cast (I.set-at (h cw))
      (transport (λ t → Δ ⊢ sortType (STyp (TLSuc k)) ≅ᵀ t) e (ConvType-wk cw cv)) level-type

    @0 hi : ∀ j → weakenType p a ≡ sortType (STyp j) → Δ ⊢ⁱ j ∶ levelType →
      I.Formed Δ (El (STyp j) (TSort (STyp k)))
    hi j e (d , n , z) =
      let c = transport (λ t → Δ ⊢ sortType (STyp (TLSuc k)) ≅ᵀ t) e (ConvType-wk cw cv)
          t , m , r = h cw
          i , left , right = H.merge n m
          rt = H.inspect right t r
      in i , TyConv (TyType t) c , rt , (d , H.inspect left d z) , (t , rt)

@0 offer-level : Offer Γ TLevel a
offer-level w None ρ ()
offer-level {Γ = Γ} {a} w (More {{fl}}) ρ eq =
  map-ok (runTCM (convertType Γ (sortType levelSort) a) ρ) (TyConv TyLevel) eq λ cv _ e →
    transport Certified e (cast {t = TyLevel} cv w level-cert) , level-image cv

-- The exact level may itself contain a let, so Set l need not be a
-- simple term even when l belongs to the simple fragment.
@0 offer-set-check : LevelCheck Γ l → Offer Γ (TSort (STyp l)) a
offer-set-check p w None ρ ()
offer-set-check {Γ = Γ} {l = l} {a = a} p w (More {{fl}}) ρ eq
  with runTCM (checkTypeF {{fl = fl}} Γ l levelType) ρ in et
... | Left _ = case eq of λ ()
... | Right t =
  let (n , c) , h = p fl ρ et
      b = sortType (STyp (TLSuc l))
      k = sort-formed {s = STyp (TLSuc l)} (next-kind {s = STyp l} (n , t , c))
      d = C.attach (TyType t) k n c
  in map-ok (runTCM (convertType Γ b a) ρ) (TyConv (TyType t)) eq λ cv _ e →
    transport Certified e (cast {t = TyType t} cv w d) ,
    set-image h cv

@0 resume : ∀ {Γ : Context α} {x q s u v a n} {b : Type (α ▸ x)} →
  Chain Γ u (El s (TPi q x a b)) (suc n) → Offer Γ v a →
  Chain Γ (TApp u v) (substTop (singScope Γ) v b) n
resume f arg = step-chain f λ where
  res@(more _ w _) fl ρ eq → let h , m = arg w fl ρ eq in h , advance res m

-- Public checking validates the stored level separately. Feed that
-- exact proof to the image of the checked type code. This also handles
-- levels which are convertible but have different syntax.
@0 public-target-check : ∀ {Γ : Context α} {l v u} → LevelCheck Γ l →
  Offer Γ v (sortType (STyp l)) → C.Covered Γ u → (ρ : TCEnv) → ∀ {d} →
  runTCM (checkType Γ u (El (STyp l) v)) ρ ≡ Right d → Certified d
public-target-check {Γ = Γ} {l} {v} {u} p arg h ρ eq
  with runTCM (checkTypeF {{fl = tcFuel ρ}} Γ l levelType) ρ in el
... | Left _ = case eq of λ ()
... | Right t with runTCM (checkTypeF {{fl = tcFuel ρ}} Γ v (sortType (STyp l))) ρ in ev
...   | Left _ = case eq of λ ()
...   | Right _ with runTCM (checkTypeF {{fl = tcFuel ρ}} Γ u (El (STyp l) v)) ρ in eu
...     | Left _ = case eq of λ ()
...     | Right _ with eq
...       | refl =
  let (n , c) , _ = p (tcFuel ρ) ρ el
      w = sort-formed {s = STyp l} (n , t , c)
      _ , m = arg w (tcFuel ρ) ρ ev
      f = snd (here m) l refl (t , n , c)
  in C.check-at h f (tcFuel ρ) ρ eu

@0 offer-set-input : Input Γ l → Offer Γ (TSort (STyp l)) a
offer-set-input p = offer-set-check (simple-level p)

@0 public-target-input : ∀ {Γ : Context α} {l v u} → Input Γ l →
  Offer Γ v (sortType (STyp l)) → C.Covered Γ u → (ρ : TCEnv) → ∀ {d} →
  runTCM (checkType Γ u (El (STyp l) v)) ρ ≡ Right d → Certified d
public-target-input p = public-target-check (simple-level p)

-- Existing clients can still supply whole-context evidence.
@0 ordinary : S.Local Γ → S.Fragment v → Ordinary v → Plain v → Offer Γ v a
ordinary g p = ordinary-input (local-input g p)

@0 offer-set : S.Local Γ → S.Fragment l → Offer Γ (TSort (STyp l)) a
offer-set g p = offer-set-input (local-input g p)

@0 public-target : ∀ {Γ : Context α} {l v u} → S.Local Γ → S.Fragment l →
  Offer Γ v (sortType (STyp l)) → C.Covered Γ u → (ρ : TCEnv) → ∀ {d} →
  runTCM (checkType Γ u (El (STyp l) v)) ρ ≡ Right d → Certified d
public-target g p = public-target-input (local-input g p)
