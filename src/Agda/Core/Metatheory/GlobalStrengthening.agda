{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Metatheory.RawSignatureExtension using (Prefix; embed)
import Agda.Core.Checkers.ScopeCheck as SC

import Agda.Core.Metatheory.ScopedSignatureExtension as ScopeMap

module Agda.Core.Metatheory.GlobalStrengthening
  {xs ys} (p : Prefix xs ys) (ds : List RawDataEntry) (rs : List RawRecEntry) where

private
  src = SC.buildGlobals (MkRawSignature xs ds rs)
  dst = SC.buildGlobals (MkRawSignature ys ds rs)
  open module @0 G = Globals src
  variable
    @0 α : Scope Name


open ScopeMap p ds rs

opaque
  unfolding term Globals.AllNameCon ScopeThings RScope extScope
  private variable
    @0 β : Scope Name

  -- Local split induction from CoreSubjectReduction, independent of any signature.
  @0 diffCase-fmap-gen : ∀ {A B : Set} (h : A → B) {@0 α' β' : Scope Name} (p : α' ⊆ β') {@0 w : Name} (k : w ∈ β')
                           (f : w ∈ α' → A) (g : w ∈ α' → B)
                       → (∀ k' → h (f k') ≡ g k')
                       → fmap {{iFunctorMaybe}} h (diffCase p k (λ k' → Just (f k')) (λ _ → Nothing))
                         ≡ diffCase p k (λ k' → Just (g k')) (λ _ → Nothing)
  diffCase-fmap-gen h (⟨ _ ⟩ sp) k f g eq = go sp k f g eq
    where
      @0 go : ∀ {@0 a b c : Scope Name} (s : ListSplit a b c) {@0 w : Name} (j : w ∈ c)
                (f' : w ∈ a → _) (g' : w ∈ a → _)
            → (∀ j' → h (f' j') ≡ g' j')
            → fmap {{iFunctorMaybe}} h (inSplitCase s j (λ j' → Just (f' j')) (λ _ → Nothing))
              ≡ inSplitCase s j (λ j' → Just (g' j')) (λ _ → Nothing)
      go EmptyL       (Zero  ⟨ IsZero refl ⟩) _  _  _   = refl
      go EmptyL       (Suc _ ⟨ IsSuc _ ⟩)     _  _  _   = refl
      go EmptyR       (Zero  ⟨ IsZero refl ⟩) _  _  eq' = cong Just (eq' inHere)
      go EmptyR       (Suc n ⟨ IsSuc j ⟩)     _  _  eq' = cong Just (eq' (inThere (n ⟨ j ⟩)))
      go (ConsL _ _)  (Zero  ⟨ IsZero refl ⟩) _  _  eq' = cong Just (eq' inHere)
      go (ConsL _ s') (Suc n ⟨ IsSuc j ⟩)     f' g' eq' =
        go s' (n ⟨ j ⟩) (λ q → f' (inThere q)) (λ q → g' (inThere q)) (λ q → eq' (inThere q))
      go (ConsR _ _)  (Zero  ⟨ IsZero refl ⟩) _  _  _   = refl
      go (ConsR _ s') (Suc n ⟨ IsSuc j ⟩)     f' g' eq' = go s' (n ⟨ j ⟩) f' g' eq'

  @0 str : (w : β ⊆ α) (u : Term {{src}} α) → fmap {{iFunctorMaybe}} term (strengthenTerm {{src}} w u) ≡ strengthenTerm {{dst}} w (term u)
  @0 str-ty : (w : β ⊆ α) (a : Type {{src}} α) → fmap {{iFunctorMaybe}} ty (strengthenType {{src}} w a) ≡ strengthenType {{dst}} w (ty a)
  @0 str-kind : (w : β ⊆ α) (s : Sort {{src}} α) → fmap {{iFunctorMaybe}} kind (strengthenSort {{src}} w s) ≡ strengthenSort {{dst}} w (kind s)
  @0 str-args : ∀ {@0 r} (w : β ⊆ α) (us : TermS {{src}} α r) →
    fmap {{iFunctorMaybe}} args (strengthenTermS {{src}} w us) ≡ strengthenTermS {{dst}} w (args us)
  @0 str-branch : ∀ {@0 d} {@0 c : NameDataCon d} (w : β ⊆ α) (b : Branch {{src}} α c) →
    fmap {{iFunctorMaybe}} branch (strengthenBranch {{src}} w b) ≡ strengthenBranch {{dst}} w (branch b)
  @0 str-branches : ∀ {@0 d cs} (w : β ⊆ α) (bs : Branches {{src}} α d cs) →
    fmap {{iFunctorMaybe}} branches (strengthenBranches {{src}} w bs) ≡ strengthenBranches {{dst}} w (branches bs)

  str w (TVar (⟨ x ⟩ i)) = diffCase-fmap-gen term w i
    (λ j → TVar (⟨ x ⟩ j)) (λ j → TVar (⟨ x ⟩ j)) (λ _ → refl)
  str w (TDef f) = refl
  str w (TData d ps is)
    with strengthenTermS {{src}} w ps | strengthenTermS {{dst}} w (args ps) | str-args w ps
       | strengthenTermS {{src}} w is | strengthenTermS {{dst}} w (args is) | str-args w is
  ... | Nothing | ._ | refl | _ | _ | _ = refl
  ... | Just _ | ._ | refl | Nothing | ._ | refl = refl
  ... | Just _ | ._ | refl | Just _ | ._ | refl = refl
  str w (TRec r ps)
    with strengthenTermS {{src}} w ps | strengthenTermS {{dst}} w (args ps) | str-args w ps
  ... | Nothing | ._ | refl = refl
  ... | Just _ | ._ | refl = refl
  str w (TDataCon c us)
    with strengthenTermS {{src}} w us | strengthenTermS {{dst}} w (args us) | str-args w us
  ... | Nothing | ._ | refl = refl
  ... | Just _ | ._ | refl = refl
  str w (TRecCon r us)
    with strengthenTermS {{src}} w us | strengthenTermS {{dst}} w (args us) | str-args w us
  ... | Nothing | ._ | refl = refl
  ... | Just _ | ._ | refl = refl
  str w (TLam x u)
    with strengthenTerm {{src}} (subBindKeep w) u | strengthenTerm {{dst}} (subBindKeep w) (term u) | str (subBindKeep w) u
  ... | Nothing | ._ | refl = refl
  ... | Just _ | ._ | refl = refl
  str w (TApp u v)
    with strengthenTerm {{src}} w u | strengthenTerm {{dst}} w (term u) | str w u
       | strengthenTerm {{src}} w v | strengthenTerm {{dst}} w (term v) | str w v
  ... | Nothing | ._ | refl | _ | _ | _ = refl
  ... | Just _ | ._ | refl | Nothing | ._ | refl = refl
  ... | Just _ | ._ | refl | Just _ | ._ | refl = refl
  str w (TProj u f)
    with strengthenTerm {{src}} w u | strengthenTerm {{dst}} w (term u) | str w u
  ... | Nothing | ._ | refl = refl
  ... | Just _ | ._ | refl = refl
  str w (TCase d r u bs a)
    with strengthenTerm {{src}} w u | strengthenTerm {{dst}} w (term u) | str w u
       | strengthenBranches {{src}} w bs | strengthenBranches {{dst}} w (branches bs) | str-branches w bs
       | strengthenType {{src}} (subBindKeep (subExtScopeKeep r w)) a | strengthenType {{dst}} (subBindKeep (subExtScopeKeep r w)) (ty a) | str-ty (subBindKeep (subExtScopeKeep r w)) a
  ... | Nothing | ._ | refl | _ | _ | _ | _ | _ | _ = refl
  ... | Just _ | ._ | refl | Nothing | ._ | refl | _ | _ | _ = refl
  ... | Just _ | ._ | refl | Just _ | ._ | refl | Nothing | ._ | refl = refl
  ... | Just _ | ._ | refl | Just _ | ._ | refl | Just _ | ._ | refl = refl
  str w (TPi q x a b)
    with strengthenType {{src}} w a | strengthenType {{dst}} w (ty a) | str-ty w a
       | strengthenType {{src}} (subBindKeep w) b | strengthenType {{dst}} (subBindKeep w) (ty b) | str-ty (subBindKeep w) b
  ... | Nothing | ._ | refl | _ | _ | _ = refl
  ... | Just _ | ._ | refl | Nothing | ._ | refl = refl
  ... | Just _ | ._ | refl | Just _ | ._ | refl = refl
  str w (TSort s)
    with strengthenSort {{src}} w s | strengthenSort {{dst}} w (kind s) | str-kind w s
  ... | Nothing | ._ | refl = refl
  ... | Just _ | ._ | refl = refl
  str w TLevel = refl
  str w TLZero = refl
  str w (TLSuc l)
    with strengthenTerm {{src}} w l | strengthenTerm {{dst}} w (term l) | str w l
  ... | Nothing | ._ | refl = refl
  ... | Just _ | ._ | refl = refl
  str w (TLMax l k)
    with strengthenTerm {{src}} w l | strengthenTerm {{dst}} w (term l) | str w l
       | strengthenTerm {{src}} w k | strengthenTerm {{dst}} w (term k) | str w k
  ... | Nothing | ._ | refl | _ | _ | _ = refl
  ... | Just _ | ._ | refl | Nothing | ._ | refl = refl
  ... | Just _ | ._ | refl | Just _ | ._ | refl = refl
  str w (TPrimTy t) = refl
  str w (TLit l) = refl
  str w (TLet x u v)
    with strengthenTerm {{src}} w u | strengthenTerm {{dst}} w (term u) | str w u
       | strengthenTerm {{src}} (subBindKeep w) v | strengthenTerm {{dst}} (subBindKeep w) (term v) | str (subBindKeep w) v
  ... | Nothing | ._ | refl | _ | _ | _ = refl
  ... | Just _ | ._ | refl | Nothing | ._ | refl = refl
  ... | Just _ | ._ | refl | Just _ | ._ | refl = refl
  str w (TAnn u a)
    with strengthenTerm {{src}} w u | strengthenTerm {{dst}} w (term u) | str w u
       | strengthenType {{src}} w a | strengthenType {{dst}} w (ty a) | str-ty w a
  ... | Nothing | ._ | refl | _ | _ | _ = refl
  ... | Just _ | ._ | refl | Nothing | ._ | refl = refl
  ... | Just _ | ._ | refl | Just _ | ._ | refl = refl
  str-ty w (El s u)
    with strengthenSort {{src}} w s | strengthenSort {{dst}} w (kind s) | str-kind w s
       | strengthenTerm {{src}} w u | strengthenTerm {{dst}} w (term u) | str w u
  ... | Nothing | ._ | refl | _ | _ | _ = refl
  ... | Just _ | ._ | refl | Nothing | ._ | refl = refl
  ... | Just _ | ._ | refl | Just _ | ._ | refl = refl
  str-kind w (STyp l)
    with strengthenTerm {{src}} w l | strengthenTerm {{dst}} w (term l) | str w l
  ... | Nothing | ._ | refl = refl
  ... | Just _ | ._ | refl = refl
  str-kind w (SProp l)
    with strengthenTerm {{src}} w l | strengthenTerm {{dst}} w (term l) | str w l
  ... | Nothing | ._ | refl = refl
  ... | Just _ | ._ | refl = refl
  str-kind w (SSSet l)
    with strengthenTerm {{src}} w l | strengthenTerm {{dst}} w (term l) | str w l
  ... | Nothing | ._ | refl = refl
  ... | Just _ | ._ | refl = refl
  str-kind w (SInf n) = refl
  str-kind w (SPropInf n) = refl
  str-kind w (SSSetInf n) = refl
  str-args w TSNil = refl
  str-args w (TSCons u us)
    with strengthenTerm {{src}} w u | strengthenTerm {{dst}} w (term u) | str w u
       | strengthenTermS {{src}} w us | strengthenTermS {{dst}} w (args us) | str-args w us
  ... | Nothing | ._ | refl | _ | _ | _ = refl
  ... | Just _ | ._ | refl | Nothing | ._ | refl = refl
  ... | Just _ | ._ | refl | Just _ | ._ | refl = refl
  str-branch w (BBranch c r u)
    with strengthenTerm {{src}} (subExtScopeKeep r w) u | strengthenTerm {{dst}} (subExtScopeKeep r w) (term u) | str (subExtScopeKeep r w) u
  ... | Nothing | ._ | refl = refl
  ... | Just _ | ._ | refl = refl
  str-branch w (BAbsurd c r) = refl
  str-branches w BsNil = refl
  str-branches w (BsCons b bs)
    with strengthenBranch {{src}} w b | strengthenBranch {{dst}} w (branch b) | str-branch w b
       | strengthenBranches {{src}} w bs | strengthenBranches {{dst}} w (branches bs) | str-branches w bs
  ... | Nothing | ._ | refl | _ | _ | _ = refl
  ... | Just _ | ._ | refl | Nothing | ._ | refl = refl
  ... | Just _ | ._ | refl | Just _ | ._ | refl = refl

  @0 fun-sort : (s t : Sort {{src}} α) →
    kind (funSort {{src}} s t) ≡ funSort {{dst}} (kind s) (kind t)
  fun-sort (STyp l1)     (STyp l2)     = refl
  fun-sort (SProp l1)    (STyp l2)     = refl
  fun-sort (STyp l1)     (SProp l2)    = refl
  fun-sort (SProp l1)    (SProp l2)    = refl
  fun-sort (SSSet l1)    (STyp l2)     = refl
  fun-sort (SSSet l1)    (SProp l2)    = refl
  fun-sort (SSSet l1)    (SSSet l2)    = refl
  fun-sort (STyp l1)     (SSSet l2)    = refl
  fun-sort (SProp l1)    (SSSet l2)    = refl
  fun-sort (SInf m)      (SInf n)      = refl
  fun-sort (SPropInf m)  (SInf n)      = refl
  fun-sort (SInf m)      (SPropInf n)  = refl
  fun-sort (SPropInf m)  (SPropInf n)  = refl
  fun-sort (SSSetInf m)  (SInf n)      = refl
  fun-sort (SSSetInf m)  (SPropInf n)  = refl
  fun-sort (SSSetInf m)  (SSSetInf n)  = refl
  fun-sort (SInf m)      (SSSetInf n)  = refl
  fun-sort (SPropInf m)  (SSSetInf n)  = refl
  fun-sort (SInf m)      (STyp _)      = refl
  fun-sort (SInf m)      (SProp _)     = refl
  fun-sort (SInf m)      (SSSet _)     = refl
  fun-sort (SPropInf m)  (STyp _)      = refl
  fun-sort (SPropInf m)  (SProp _)     = refl
  fun-sort (SPropInf m)  (SSSet _)     = refl
  fun-sort (SSSetInf m)  (STyp _)      = refl
  fun-sort (SSSetInf m)  (SProp _)     = refl
  fun-sort (SSSetInf m)  (SSSet _)     = refl
  fun-sort (STyp _)      (SInf n)      = refl
  fun-sort (SProp _)     (SInf n)      = refl
  fun-sort (SSSet _)     (SInf n)      = refl
  fun-sort (STyp _)      (SPropInf n)  = refl
  fun-sort (SProp _)     (SPropInf n)  = refl
  fun-sort (SSSet _)     (SPropInf n)  = refl
  fun-sort (STyp _)      (SSSetInf n)  = refl
  fun-sort (SProp _)     (SSSetInf n)  = refl
  fun-sort (SSSet _)     (SSSetInf n)  = refl

  -- The fallback distinguishes strict, propositional and ordinary sorts.
  @0 pi-aux : ∀ {@0 x} (s : Sort {{src}} α) (t : Sort {{src}} (α ▸ x))
    (m : Maybe (Sort {{src}} α)) →
    kind (piSortAux {{src}} s t m) ≡
      piSortAux {{dst}} (kind s) (kind t) (fmap {{iFunctorMaybe}} kind m)
  pi-aux s t (Just u) = fun-sort s u
  pi-aux s (STyp _) Nothing = fun-sort s (SInf 0)
  pi-aux s (SProp _) Nothing = fun-sort s (SPropInf 0)
  pi-aux s (SSSet _) Nothing = fun-sort s (SSSetInf 0)
  pi-aux s (SInf _) Nothing = fun-sort s (SInf 0)
  pi-aux s (SPropInf _) Nothing = fun-sort s (SPropInf 0)
  pi-aux s (SSSetInf _) Nothing = fun-sort s (SSSetInf 0)

  @0 pi-sort : ∀ {@0 x} (s : Sort {{src}} α) (t : Sort {{src}} (α ▸ x)) →
    kind (piSort {{src}} s t) ≡ piSort {{dst}} (kind s) (kind t)
  pi-sort s t rewrite sym (str-kind (subBindDrop subRefl) t) =
    pi-aux s t (strengthenSort {{src}} (subBindDrop subRefl) t)
