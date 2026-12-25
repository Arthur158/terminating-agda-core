{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.RawScopeCompleteness using (RawSignatureScoped; AllL)
open import Agda.Core.Metatheory.StructuralSignature using (scopedSigOf; scopedEqOf)
open import Agda.Core.Metatheory.RawElaborationCorrespondence
open import Agda.Core.Metatheory.RawAnnotationDependencyPreservation
  using (applyRawDefsPlan-names; applyRawDefsPlan-types)
open import Agda.Core.Metatheory.BinderAwareAnnotationPlan
import Agda.Core.Metatheory.RawScopedDependencyBridge as RSDB
open import Agda.Core.Metatheory.ScopedRawPlanCorrespondence
open import Agda.Core.Metatheory.SourceDefinitionTypingTransport using (SameDefTypes)

-- | Part V (2/2): Source Body Certification & Preserved Signature Types.
--
-- Bridges the original raw signature `rs = MkRawSignature defs datas recs`
-- and the elaborated raw signature `rs' = applyRawSigPlan ps rs`:
--
--   1. `scopeCheck-same-defNames`: when two raw signatures share `datas`, `recs`,
--      and `map rawDefName defs`, scope-checking any `RawSort`/`RawTerm`/`RawType`
--      produces identical results up to `applyRawSigPlan-globals-eq`.
--   2. `applyRawSigPlan-same-defTypes`: transporting `sig₀ = scopedSigOf sc`
--      along `sym (applyRawSigPlan-globals-eq ps rs)` satisfies
--      `SameDefTypes sig₀' sig₁` (every definition has the EXACT same scoped type
--      in the source and elaborated signatures!).
--   3. `applyRawSigPlan-defBody-eq`: for every definition `f` whose original
--      raw body `u` scope-checks to `t` and whose raw plan `p` is compatible
--      with `q : TermPlan t`, the elaborated signature's `getDefinition sig₁ f`
--      is provably `FunctionDef (applyTermPlan t q)` (no unverified target body
--      assumptions!).
module Agda.Core.Metatheory.SourceBodyCertification where

private
  @0 rew : ∀ {A : Set} (P : @0 A → Set) {@0 x y : A} → x ≡ y → P x → P y
  rew _ refl p = p

  @0 right-inj : ∀ {A B : Set} {x y : B} → Right {a = A} x ≡ Right y → x ≡ y
  right-inj refl = refl

  @0 bind-right-inv : ∀ {A B C : Set} (m : Either A B) {f : B → Either A C} {c : C} →
    (m >>= f) ≡ Right c →
    Σ[ b ∈ B ] ((m ≡ Right b) × (f b ≡ Right c))
  bind-right-inv (Left _)  ()
  bind-right-inv (Right b) eq = b , (refl , eq)

  @0 fmap-right-inv : ∀ {A B C : Set} {g : B → C} {m : Either A B} {c : C} →
    (g <$> m) ≡ Right c →
    Σ[ b ∈ B ] ((m ≡ Right b) × (g b ≡ c))
  fmap-right-inv {m = Left _}  ()
  fmap-right-inv {m = Right b} refl = b , (refl , refl)

-- Public scope/globals transport helpers
@0 listToScope-map : ∀ {A : Set} (f : A → Name) (xs ys : List A) →
  map f xs ≡ map f ys → SC.listToScope f xs ≡ SC.listToScope f ys
listToScope-map {A = A} f xs ys eq = go xs ys eq
  where
    opaque
      unfolding SC.listToScope

      @0 go : (as bs : List A) → map f as ≡ map f bs → SC.listToScope f as ≡ SC.listToScope f bs
      go []       []       _   = refl
      go []       (_ ∷ _)  ()
      go (_ ∷ _)  []       ()
      go (a ∷ as) (b ∷ bs) eqC =
        let h1 = cong (λ { [] → f a ; (z ∷ _) → z }) eqC
            h2 = cong (λ { [] → []  ; (_ ∷ zs) → zs }) eqC
        in cong₂ (λ n sc → Erased n ∷ sc) h1 (go as bs h2)

@0 trSig : ∀ {g₁ g₂ : Globals} → g₁ ≡ g₂ → Signature {{g₁}} → Signature {{g₂}}
trSig refl s = s

@0 trTerm : ∀ {g₁ g₂ : Globals} {@0 α : Scope Name} → g₁ ≡ g₂ → Term {{g₁}} α → Term {{g₂}} α
trTerm refl t = t

@0 trType : ∀ {g₁ g₂ : Globals} {@0 α : Scope Name} → g₁ ≡ g₂ → Type {{g₁}} α → Type {{g₂}} α
trType refl a = a

@0 trDef : ∀ {g₁ g₂ : Globals} → g₁ ≡ g₂ → SigDefinition {{g₁}} → SigDefinition {{g₂}}
trDef refl d = d

@0 trNameIn : ∀ {@0 α₁ α₂ : Scope Name} → α₁ ≡ α₂ → NameIn α₁ → NameIn α₂
trNameIn refl x = x

private
  @0 singleton-unique : ∀ {@0 A : Set} {@0 s : A} (r₁ r₂ : Singleton s) → r₁ ≡ r₂
  singleton-unique (_ ⟨ refl ⟩) (_ ⟨ refl ⟩) = refl

  @0 singListScope-map : ∀ {A : Set} (f : A → Name) (xs ys : List A)
    (eq : map f xs ≡ map f ys) →
    rew Singleton (listToScope-map f xs ys eq) (SC.singListScope f xs) ≡ SC.singListScope f ys
  singListScope-map _ _ _ _ = singleton-unique _ _

  @0 scopeCheckNatIn-sing-eq :
    ∀ {@0 α₁ α₂ : Scope Name} (eq : α₁ ≡ α₂) (n : Nat) (s₁ : Singleton α₁) (s₂ : Singleton α₂) →
    rew Singleton eq s₁ ≡ s₂ →
    rew (λ α → Either String (NameIn α)) eq (SC.scopeCheckNatIn n s₁) ≡ SC.scopeCheckNatIn n s₂
  scopeCheckNatIn-sing-eq refl _ _ _ refl = refl

  @0 trNameIn-uip : ∀ {@0 α₁ α₂ : Scope Name} (e₁ e₂ : α₁ ≡ α₂) (x : NameIn α₁) →
    trNameIn e₁ x ≡ trNameIn e₂ x
  trNameIn-uip refl refl _ = refl

  opaque
    unfolding ScopeThings

    @0 trNameIn-zero : ∀ {n₁ n₂ : Name} {@0 s₁ s₂ : Scope Name}
      (en : n₁ ≡ n₂) (es : s₁ ≡ s₂) →
      trNameIn (cong₂ (λ n sc → sc ▸ n) en es) (⟨ n₁ ⟩ (Zero ⟨ IsZero refl ⟩))
        ≡ (⟨ n₂ ⟩ (Zero ⟨ IsZero refl ⟩))
    trNameIn-zero refl refl = refl

    @0 trNameIn-suc : ∀ {n₁ n₂ : Name} {@0 s₁ s₂ : Scope Name}
      (en : n₁ ≡ n₂) (es : s₁ ≡ s₂) (u : NameIn s₁) →
      trNameIn (cong₂ (λ n sc → sc ▸ n) en es) (⟨ proj₁ u ⟩ (Suc (value (proj₂ u)) ⟨ IsSuc (proof (proj₂ u)) ⟩))
        ≡ (⟨ proj₁ (trNameIn es u) ⟩ (Suc (value (proj₂ (trNameIn es u))) ⟨ IsSuc (proof (proj₂ (trNameIn es u))) ⟩))
    trNameIn-suc refl refl _ = refl

  -- Lookup agreement on two lists with identical `map f` and `map g`
  @0 lookupList-map-eq : ∀ {A B : Set} (f : A → Name) (g : A → B) (xs ys : List A)
    (eqN : map f xs ≡ map f ys) (eqG : map g xs ≡ map g ys)
    (x : NameIn (SC.listToScope f xs)) →
    g (SC.lookupList {f = f} xs x)
      ≡ g (SC.lookupList {f = f} ys (trNameIn (listToScope-map f xs ys eqN) x))
  lookupList-map-eq {A = A} {B = B} f g xs ys eqN eqG x = go xs ys (listToScope-map f xs ys eqN) eqN eqG x
    where
      opaque
        unfolding SC.listToScope SC.lookupList ScopeThings

        @0 go : (as bs : List A) (eS : SC.listToScope f as ≡ SC.listToScope f bs)
          (eN : map f as ≡ map f bs) (eG : map g as ≡ map g bs)
          (v : NameIn (SC.listToScope f as)) →
          g (SC.lookupList {f = f} as v)
            ≡ g (SC.lookupList {f = f} bs (trNameIn eS v))
        go [] [] _ _ _ (⟨ _ ⟩ (_ ⟨ () ⟩))
        go [] (_ ∷ _) _ () _ _
        go (_ ∷ _) [] _ () _ _
        go (a ∷ as) (b ∷ bs) eS eN eG v@(⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) =
          let hN1 = cong (λ { [] → f a ; (z ∷ _) → z }) eN
              hN2 = cong (λ { [] → [] ; (_ ∷ zs) → zs }) eN
              hG1 = cong (λ { [] → g a ; (z ∷ _) → z }) eG
              eS' = cong₂ (λ n sc → sc ▸ n) hN1 (listToScope-map f as bs hN2)
              eqV : trNameIn eS v ≡ (⟨ f b ⟩ (Zero ⟨ IsZero refl ⟩))
              eqV = trans (trNameIn-uip eS eS' v) (trNameIn-zero hN1 (listToScope-map f as bs hN2))
          in trans hG1 (cong (λ z → g (SC.lookupList {f = f} (b ∷ bs) z)) (sym eqV))
        go (a ∷ as) (b ∷ bs) eS eN eG v@(⟨ y ⟩ (Suc k ⟨ IsSuc p ⟩)) =
          let hN1 = cong (λ { [] → f a ; (z ∷ _) → z }) eN
              hN2 = cong (λ { [] → [] ; (_ ∷ zs) → zs }) eN
              hG2 = cong (λ { [] → [] ; (_ ∷ zs) → zs }) eG
              es  = listToScope-map f as bs hN2
              eS' = cong₂ (λ n sc → sc ▸ n) hN1 es
              u   = ⟨ y ⟩ (k ⟨ p ⟩)
              eqV = trans (trNameIn-uip eS eS' v) (trNameIn-suc hN1 es u)
          in trans (go as bs es hN2 hG2 u)
                   (cong (λ z → g (SC.lookupList {f = f} (b ∷ bs) z)) (sym eqV))

-- =========================================================================
-- 1. Scope-Checking Congruence Across Signatures With Equal Def Names
-- =========================================================================

module ScopeCheckCong (defs₁ defs₂ : List RawDefEntry)
                      (datas : List RawDataEntry)
                      (recs  : List RawRecEntry)
                      (@0 eqNames : map rawDefName defs₁ ≡ map rawDefName defs₂) where

  rs₁ : RawSignature
  rs₁ = MkRawSignature defs₁ datas recs

  rs₂ : RawSignature
  rs₂ = MkRawSignature defs₂ datas recs

  @0 eqDefScope : SC.listToScope rawDefName defs₁ ≡ SC.listToScope rawDefName defs₂
  eqDefScope = listToScope-map rawDefName defs₁ defs₂ eqNames

  @0 gEq : SC.buildGlobals rs₁ ≡ SC.buildGlobals rs₂
  gEq = cong (λ ds → record
          { defScope         = ds
          ; dataScope        = Globals.dataScope        (SC.buildGlobals rs₁)
          ; dataParScope     = Globals.dataParScope     (SC.buildGlobals rs₁)
          ; dataIxScope      = Globals.dataIxScope      (SC.buildGlobals rs₁)
          ; dataConstructors = Globals.dataConstructors (SC.buildGlobals rs₁)
          ; dataFieldScope   = Globals.dataFieldScope   (SC.buildGlobals rs₁)
          ; recScope         = Globals.recScope         (SC.buildGlobals rs₁)
          ; recParScope      = Globals.recParScope      (SC.buildGlobals rs₁)
          ; recFieldScope    = Globals.recFieldScope    (SC.buildGlobals rs₁)
          ; recCon           = Globals.recCon           (SC.buildGlobals rs₁)
          }) eqDefScope

  private
    @0 eqSingDef : rew Singleton eqDefScope (SC.Scoped.singDefScope rs₁) ≡ SC.Scoped.singDefScope rs₂
    eqSingDef = singListScope-map rawDefName defs₁ defs₂ eqNames

    @0 mkG : (@0 ds : Scope Name) → Globals
    mkG ds = record
      { defScope         = ds
      ; dataScope        = Globals.dataScope        (SC.buildGlobals rs₁)
      ; dataParScope     = Globals.dataParScope     (SC.buildGlobals rs₁)
      ; dataIxScope      = Globals.dataIxScope      (SC.buildGlobals rs₁)
      ; dataConstructors = Globals.dataConstructors (SC.buildGlobals rs₁)
      ; dataFieldScope   = Globals.dataFieldScope   (SC.buildGlobals rs₁)
      ; recScope         = Globals.recScope         (SC.buildGlobals rs₁)
      ; recParScope      = Globals.recParScope      (SC.buildGlobals rs₁)
      ; recFieldScope    = Globals.recFieldScope    (SC.buildGlobals rs₁)
      ; recCon           = Globals.recCon           (SC.buildGlobals rs₁)
      }

    -- Generalize over the defScope `ds₁ ≡ ds₂` so `gEq` is simply `cong mkG eqDS`!
    @0 fmap-tr : ∀ {@0 ds₁ ds₂ : Scope Name} {A B : @0 Scope Name → Set}
      (eqDS : ds₁ ≡ ds₂)
      (f : ∀ {@0 ds : Scope Name} → A ds → B ds)
      {m₁ : Either String (A ds₁)} {m₂ : Either String (A ds₂)} →
      rew (λ ds → Either String (A ds)) eqDS m₁ ≡ m₂ →
      rew (λ ds → Either String (B ds)) eqDS (f <$> m₁) ≡ (f <$> m₂)
    fmap-tr refl _ refl = refl

    @0 ap-tr : ∀ {@0 ds₁ ds₂ : Scope Name} {A B : @0 Scope Name → Set}
      (eqDS : ds₁ ≡ ds₂)
      {mf₁ : Either String (A ds₁ → B ds₁)} {mf₂ : Either String (A ds₂ → B ds₂)}
      {ma₁ : Either String (A ds₁)} {ma₂ : Either String (A ds₂)} →
      rew (λ ds → Either String (A ds → B ds)) eqDS mf₁ ≡ mf₂ →
      rew (λ ds → Either String (A ds)) eqDS ma₁ ≡ ma₂ →
      rew (λ ds → Either String (B ds)) eqDS (mf₁ <*> ma₁) ≡ (mf₂ <*> ma₂)
    ap-tr refl refl refl = refl

    @0 bind-tr : ∀ {@0 ds₁ ds₂ : Scope Name} {A : Set} {B : @0 Scope Name → Set}
      (eqDS : ds₁ ≡ ds₂) (m : Either String A)
      (k₁ : A → Either String (B ds₁)) (k₂ : A → Either String (B ds₂)) →
      (∀ a → rew (λ ds → Either String (B ds)) eqDS (k₁ a) ≡ k₂ a) →
      rew (λ ds → Either String (B ds)) eqDS (m >>= k₁) ≡ (m >>= k₂)
    bind-tr refl (Left _)  _  _  _ = refl
    bind-tr refl (Right a) k₁ k₂ h = h a

    @0 bind-tr-dep : ∀ {@0 ds₁ ds₂ : Scope Name} {A B : @0 Scope Name → Set}
      (eqDS : ds₁ ≡ ds₂)
      {m₁ : Either String (A ds₁)} {m₂ : Either String (A ds₂)}
      (k₁ : A ds₁ → Either String (B ds₁)) (k₂ : A ds₂ → Either String (B ds₂)) →
      rew (λ ds → Either String (A ds)) eqDS m₁ ≡ m₂ →
      (∀ (a : A ds₁) → rew (λ ds → Either String (B ds)) eqDS (k₁ a) ≡ k₂ (rew A eqDS a)) →
      rew (λ ds → Either String (B ds)) eqDS (m₁ >>= k₁) ≡ (m₂ >>= k₂)
    bind-tr-dep refl {m₁ = Left _}  _ _ refl _ = refl
    bind-tr-dep refl {m₁ = Right a} _ _ refl h = h a

    @0 right-g : ∀ {@0 ds₁ ds₂ : Scope Name} {A : @0 Scope Name → Set}
      (eqDS : ds₁ ≡ ds₂) (x : ∀ {@0 ds : Scope Name} → A ds) →
      rew (λ ds → Either String (A ds)) eqDS (Right x) ≡ Right x
    right-g refl _ = refl

    @0 ret1 : ∀ {@0 ds₁ ds₂ : Scope Name} {A C : @0 Scope Name → Set}
      (eqDS : ds₁ ≡ ds₂) (f : ∀ {@0 ds : Scope Name} → A ds → C ds) (a : A ds₁) →
      rew (λ ds → Either String (C ds)) eqDS (Right (f a))
        ≡ Right (f (rew A eqDS a))
    ret1 refl _ _ = refl

    @0 ret2 : ∀ {@0 ds₁ ds₂ : Scope Name} {A B C : @0 Scope Name → Set}
      (eqDS : ds₁ ≡ ds₂) (f : ∀ {@0 ds : Scope Name} → A ds → B ds → C ds)
      (a : A ds₁) (b : B ds₁) →
      rew (λ ds → Either String (C ds)) eqDS (Right (f a b))
        ≡ Right (f (rew A eqDS a) (rew B eqDS b))
    ret2 refl _ _ _ = refl

    @0 ret3 : ∀ {@0 ds₁ ds₂ : Scope Name} {A B C D : @0 Scope Name → Set}
      (eqDS : ds₁ ≡ ds₂) (f : ∀ {@0 ds : Scope Name} → A ds → B ds → C ds → D ds)
      (a : A ds₁) (b : B ds₁) (c : C ds₁) →
      rew (λ ds → Either String (D ds)) eqDS (Right (f a b c))
        ≡ Right (f (rew A eqDS a) (rew B eqDS b) (rew C eqDS c))
    ret3 refl _ _ _ _ = refl

    @0 left-tr : ∀ {@0 ds₁ ds₂ : Scope Name} {A : @0 Scope Name → Set}
      (eqDS : ds₁ ≡ ds₂) (e : String) →
      rew (λ ds → Either String (A ds)) eqDS (Left e) ≡ Left e
    left-tr refl _ = refl

    @0 ifEqR-tr : ∀ {@0 ds₁ ds₂ : Scope Name} {@0 rβ : RScope Name} {A : @0 Scope Name → Set}
      (eqDS : ds₁ ≡ ds₂) (x y : NameInR rβ)
      (t₁ : ⦃ @0 _ : x ≡ y ⦄ → Either String (A ds₁))
      (t₂ : ⦃ @0 _ : x ≡ y ⦄ → Either String (A ds₂))
      (e : String) →
      ((@0 p : x ≡ y) → rew (λ ds → Either String (A ds)) eqDS (t₁ ⦃ p ⦄) ≡ t₂ ⦃ p ⦄) →
      rew (λ ds → Either String (A ds)) eqDS (ifEqualNamesInR x y (λ ⦃ p ⦄ → t₁ ⦃ p ⦄) (Left e))
        ≡ ifEqualNamesInR x y (λ ⦃ p ⦄ → t₂ ⦃ p ⦄) (Left e)
    ifEqR-tr eqDS x y _ _ e h with decNamesInR x y
    ... | False ⟨ _ ⟩    = left-tr eqDS e
    ... | True  ⟨ refl ⟩ = h refl

  -- Mutual structural proof: scope-checking agrees across `rs₁` and `rs₂`!
  opaque
    unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings

    @0 scopeCheckSort-cong : ∀ {@0 α : Scope Name} (rα : Singleton α) (s : RawSort) →
      rew (λ ds → Either String (Sort {{mkG ds}} α)) eqDefScope (SC.Scoped.scopeCheckSort rs₁ rα s)
        ≡ SC.Scoped.scopeCheckSort rs₂ rα s
    @0 scopeCheckTerm-cong : ∀ {@0 α : Scope Name} (rα : Singleton α) (u : RawTerm) →
      rew (λ ds → Either String (Term {{mkG ds}} α)) eqDefScope (SC.Scoped.scopeCheckTerm rs₁ rα u)
        ≡ SC.Scoped.scopeCheckTerm rs₂ rα u
    @0 scopeCheckType-cong : ∀ {@0 α : Scope Name} (rα : Singleton α) (a : RawType) →
      rew (λ ds → Either String (Type {{mkG ds}} α)) eqDefScope (SC.Scoped.scopeCheckType rs₁ rα a)
        ≡ SC.Scoped.scopeCheckType rs₂ rα a
    @0 scopeCheckTermS-cong : ∀ {@0 α : Scope Name} {@0 rβ : RScope Name}
      (rα : Singleton α) (srβ : Singleton rβ) (us : List RawTerm) →
      rew (λ ds → Either String (TermS {{mkG ds}} α rβ)) eqDefScope (SC.Scoped.scopeCheckTermS rs₁ rα srβ us)
        ≡ SC.Scoped.scopeCheckTermS rs₂ rα srβ us
    @0 scopeCheckBranches-cong : ∀ {@0 α : Scope Name} (rα : Singleton α)
      (d : Globals.NameData (SC.buildGlobals rs₁))
      {@0 cs : RScope (Globals.NameDataCon (SC.buildGlobals rs₁) d)}
      (rcs : SC.RList (Globals.NameDataCon (SC.buildGlobals rs₁) d) cs) (bs : List RawBranch) →
      rew (λ ds → Either String (Branches {{mkG ds}} α d cs)) eqDefScope
          (SC.Scoped.scopeCheckBranches rs₁ rα d rcs bs)
        ≡ SC.Scoped.scopeCheckBranches rs₂ rα d rcs bs

    scopeCheckSort-cong rα (RSTyp l)     = fmap-tr eqDefScope (λ {ds} → STyp ⦃ mkG ds ⦄) (scopeCheckTerm-cong rα l)
    scopeCheckSort-cong rα (RSProp l)    = fmap-tr eqDefScope (λ {ds} → SProp ⦃ mkG ds ⦄) (scopeCheckTerm-cong rα l)
    scopeCheckSort-cong rα (RSSSet l)    = fmap-tr eqDefScope (λ {ds} → SSSet ⦃ mkG ds ⦄) (scopeCheckTerm-cong rα l)
    scopeCheckSort-cong _  (RSInf n)     = right-g eqDefScope (λ {ds} → SInf ⦃ mkG ds ⦄ n)
    scopeCheckSort-cong _  (RSPropInf n) = right-g eqDefScope (λ {ds} → SPropInf ⦃ mkG ds ⦄ n)
    scopeCheckSort-cong _  (RSSSetInf n) = right-g eqDefScope (λ {ds} → SSSetInf ⦃ mkG ds ⦄ n)

    scopeCheckType-cong rα (REl s t) =
      ap-tr eqDefScope (fmap-tr eqDefScope (λ {ds} → El ⦃ mkG ds ⦄) (scopeCheckSort-cong rα s)) (scopeCheckTerm-cong rα t)

    scopeCheckTermS-cong _ ([] ⟨ refl ⟩) [] = right-g eqDefScope (λ {ds} → TSNil ⦃ mkG ds ⦄)
    scopeCheckTermS-cong _ ([] ⟨ refl ⟩) (_ ∷ _) = left-tr eqDefScope _
    scopeCheckTermS-cong _ ((Erased _ ∷ _) ⟨ refl ⟩) [] = left-tr eqDefScope _
    scopeCheckTermS-cong rα ((Erased x ∷ s) ⟨ refl ⟩) (t ∷ ts) =
      ap-tr eqDefScope (fmap-tr eqDefScope (λ {ds} → TSCons ⦃ mkG ds ⦄ {x = x}) (scopeCheckTerm-cong rα t))
                       (scopeCheckTermS-cong rα (s ⟨ refl ⟩) ts)

    scopeCheckBranches-cong _ _ SC.RLNil [] = right-g eqDefScope (λ {ds} → BsNil ⦃ mkG ds ⦄)
    scopeCheckBranches-cong _ _ SC.RLNil (_ ∷ _) = left-tr eqDefScope _
    scopeCheckBranches-cong _ _ (SC.RLCons _ _) [] = left-tr eqDefScope _
    scopeCheckBranches-cong rα d (SC.RLCons c cs) (RBBranch conNat body ∷ bs)
      with SC.scopeCheckNatInR conNat (SC.Scoped.singDataCons rs₁ d)
    ... | Left e   = left-tr eqDefScope e
    ... | Right c' with decNamesInR c c'
    ... | False ⟨ _ ⟩    = left-tr eqDefScope _
    ... | True  ⟨ refl ⟩ =
      bind-tr-dep eqDefScope _ _
        (scopeCheckTerm-cong (singExtScope rα (SC.Scoped.singDataFieldScope rs₁ c)) body)
        λ b' →
          bind-tr-dep eqDefScope _ _
            (scopeCheckBranches-cong rα d cs bs)
            λ rest' → ret2 eqDefScope (λ {ds} b r → BsCons ⦃ mkG ds ⦄ (BBranch ⦃ mkG ds ⦄ (sing c) (SC.Scoped.singDataFieldScope rs₁ c) b) r) b' rest'
    scopeCheckBranches-cong rα d (SC.RLCons c cs) (RBAbsurd conNat ∷ bs)
      with SC.scopeCheckNatInR conNat (SC.Scoped.singDataCons rs₁ d)
    ... | Left e   = left-tr eqDefScope e
    ... | Right c' with decNamesInR c c'
    ... | False ⟨ _ ⟩    = left-tr eqDefScope _
    ... | True  ⟨ refl ⟩ =
      bind-tr-dep eqDefScope _ _
        (scopeCheckBranches-cong rα d cs bs)
        λ rest' → ret1 eqDefScope (λ {ds} r → BsCons ⦃ mkG ds ⦄ (BAbsurd ⦃ mkG ds ⦄ (sing c) (SC.Scoped.singDataFieldScope rs₁ c)) r) rest'

    scopeCheckTerm-cong {α = α} rα (RVar n) =
      fmap-tr eqDefScope (λ {ds} → TVar ⦃ mkG ds ⦄) (go eqDefScope)
      where @0 go : ∀ {@0 ds₁ ds₂ : Scope Name} (e : ds₁ ≡ ds₂) →
              rew (λ _ → Either String (NameIn α)) e (SC.scopeCheckNatIn n rα) ≡ SC.scopeCheckNatIn n rα
            go refl = refl
    scopeCheckTerm-cong _ (RDef n) =
      fmap-tr eqDefScope (λ {ds} → TDef ⦃ mkG ds ⦄) (scopeCheckNatIn-sing-eq eqDefScope n (SC.Scoped.singDefScope rs₁) (SC.Scoped.singDefScope rs₂) eqSingDef)
    scopeCheckTerm-cong rα (RData dNat ps is) =
      bind-tr eqDefScope (SC.scopeCheckNatIn dNat (SC.Scoped.singDataScope rs₁)) _ _ λ d →
        bind-tr-dep eqDefScope _ _ (scopeCheckTermS-cong rα (SC.Scoped.singDataParScope rs₁ d) ps) λ ps' →
          bind-tr-dep eqDefScope _ _ (scopeCheckTermS-cong rα (SC.Scoped.singDataIxScope rs₁ d) is) λ is' →
            ret2 eqDefScope (λ {ds} p i → TData ⦃ mkG ds ⦄ d p i) ps' is'
    scopeCheckTerm-cong rα (RRec rNat ps) =
      bind-tr eqDefScope (SC.scopeCheckNatIn rNat (SC.Scoped.singRecScope rs₁)) _ _ λ rn →
        bind-tr-dep eqDefScope _ _ (scopeCheckTermS-cong rα (SC.Scoped.singRecParScope rs₁ rn) ps) λ ps' →
          ret1 eqDefScope (λ {ds} p → TRec ⦃ mkG ds ⦄ rn p) ps'
    scopeCheckTerm-cong rα (RDataCon dNat cNat fs) =
      bind-tr eqDefScope (SC.scopeCheckNatIn dNat (SC.Scoped.singDataScope rs₁)) _ _ λ d →
        bind-tr eqDefScope (SC.scopeCheckNatInR cNat (SC.Scoped.singDataCons rs₁ d)) _ _ λ c →
          bind-tr-dep eqDefScope _ _ (scopeCheckTermS-cong rα (SC.Scoped.singDataFieldScope rs₁ c) fs) λ fs' →
            ret1 eqDefScope (λ {ds} f → TDataCon ⦃ mkG ds ⦄ {d = d} c f) fs'
    scopeCheckTerm-cong rα (RRecCon rNat fs) =
      bind-tr eqDefScope (SC.scopeCheckNatIn rNat (SC.Scoped.singRecScope rs₁)) _ _ λ rn →
        bind-tr-dep eqDefScope _ _ (scopeCheckTermS-cong rα (SC.Scoped.singRecFieldScope rs₁ rn) fs) λ fs' →
          ret1 eqDefScope (λ {ds} f → TRecCon ⦃ mkG ds ⦄ rn f) fs'
    scopeCheckTerm-cong rα (RLam body) = fmap-tr eqDefScope (λ {ds} → TLam ⦃ mkG ds ⦄ "x") (scopeCheckTerm-cong (singBind rα) body)
    scopeCheckTerm-cong rα (RApp u v)  = ap-tr eqDefScope (fmap-tr eqDefScope (λ {ds} → TApp ⦃ mkG ds ⦄) (scopeCheckTerm-cong rα u)) (scopeCheckTerm-cong rα v)
    scopeCheckTerm-cong rα (RProj rNat u fNat) =
      bind-tr eqDefScope (SC.scopeCheckNatIn rNat (SC.Scoped.singRecScope rs₁)) _ _ λ rn →
        bind-tr eqDefScope (SC.scopeCheckNatInR fNat (SC.Scoped.singRecFieldScope rs₁ rn)) _ _ λ f →
          bind-tr-dep eqDefScope _ _ (scopeCheckTerm-cong rα u) λ u' →
            ret1 eqDefScope (λ {ds} x → TProj ⦃ mkG ds ⦄ {rn = rn} x f) u'
    scopeCheckTerm-cong rα (RCase dNat scrut bs m) =
      bind-tr eqDefScope (SC.scopeCheckNatIn dNat (SC.Scoped.singDataScope rs₁)) _ _ λ d →
        bind-tr-dep eqDefScope _ _ (scopeCheckTerm-cong rα scrut) λ scrut' →
          bind-tr-dep eqDefScope _ _ (scopeCheckBranches-cong rα d (SC.Scoped.allConRun rs₁ d) bs) λ bs' →
            bind-tr-dep eqDefScope _ _ (scopeCheckType-cong (singBind (singExtScope rα (SC.Scoped.singDataIxScope rs₁ d))) m) λ m' →
              ret3 eqDefScope (λ {ds} sc b mt → TCase ⦃ mkG ds ⦄ {x = 'x' ∷ []} d (SC.Scoped.singDataIxScope rs₁ d) sc b mt) scrut' bs' m'
    scopeCheckTerm-cong rα (RPi q a b) =
      ap-tr eqDefScope (fmap-tr eqDefScope (λ {ds} → TPi ⦃ mkG ds ⦄ q "x") (scopeCheckType-cong rα a)) (scopeCheckType-cong (singBind rα) b)
    scopeCheckTerm-cong rα (RSort s) = fmap-tr eqDefScope (λ {ds} → TSort ⦃ mkG ds ⦄) (scopeCheckSort-cong rα s)
    scopeCheckTerm-cong _ RLevel     = right-g eqDefScope (λ {ds} → TLevel ⦃ mkG ds ⦄)
    scopeCheckTerm-cong _ RLZero     = right-g eqDefScope (λ {ds} → TLZero ⦃ mkG ds ⦄)
    scopeCheckTerm-cong rα (RLSuc l) = fmap-tr eqDefScope (λ {ds} → TLSuc ⦃ mkG ds ⦄) (scopeCheckTerm-cong rα l)
    scopeCheckTerm-cong rα (RLMax l₁ l₂) = ap-tr eqDefScope (fmap-tr eqDefScope (λ {ds} → TLMax ⦃ mkG ds ⦄) (scopeCheckTerm-cong rα l₁)) (scopeCheckTerm-cong rα l₂)
    scopeCheckTerm-cong _ (RPrimTy pt) = right-g eqDefScope (λ {ds} → TPrimTy ⦃ mkG ds ⦄ pt)
    scopeCheckTerm-cong _ (RLit lit) = right-g eqDefScope (λ {ds} → TLit ⦃ mkG ds ⦄ lit)
    scopeCheckTerm-cong rα (RLet u v) = ap-tr eqDefScope (fmap-tr eqDefScope (λ {ds} → TLet ⦃ mkG ds ⦄ "x") (scopeCheckTerm-cong rα u)) (scopeCheckTerm-cong (singBind rα) v)
    scopeCheckTerm-cong rα (RAnn u a) = ap-tr eqDefScope (fmap-tr eqDefScope (λ {ds} → TAnn ⦃ mkG ds ⦄) (scopeCheckTerm-cong rα u)) (scopeCheckType-cong rα a)

-- =========================================================================
-- 2. Main Part V (2/2) Theorems: `SameDefTypes` & Verified Source Body!
-- =========================================================================

-- Transporting the source signature `sig₀` to the elaborated signature's `Globals`
-- yields `SameDefTypes` with the elaborated signature `sig₁`!
@0 applyRawSigPlan-same-defTypes :
  ∀ (ps : List RawAnnotationPlan)
    (defs : List RawDefEntry) (datas : List RawDataEntry) (recs : List RawRecEntry)
    (sc : RawSignatureScoped (MkRawSignature defs datas recs))
    (pok : AllL (RawPlanScoped (MkRawSignature defs datas recs) 0) ps) →
  let rs   = MkRawSignature defs datas recs
      rs'  = applyRawSigPlan ps rs
      sc'  = applyRawSigPlan-scoped ps sc pok
      gEq  = ScopeCheckCong.gEq defs (applyRawDefsPlan ps defs) datas recs
               (sym (applyRawDefsPlan-names ps defs))
      sig₀' = trSig gEq (scopedSigOf sc)
      sig₁  = scopedSigOf sc'
  in SameDefTypes {{SC.buildGlobals rs'}} sig₀' sig₁
applyRawSigPlan-same-defTypes ps defs datas recs sc pok f' =
  let rs  = MkRawSignature defs datas recs
      rs' = applyRawSigPlan ps rs
      sc' = applyRawSigPlan-scoped ps sc pok
      eqNames = sym (applyRawDefsPlan-names ps defs)
      eqTypes = sym (applyRawDefsPlan-types ps defs)
      eqDS    = listToScope-map rawDefName defs (applyRawDefsPlan ps defs) eqNames
      gEq     = ScopeCheckCong.gEq defs (applyRawDefsPlan ps defs) datas recs eqNames
      f       = trNameIn (sym eqDS) f'
      -- Step 1: source signature def entry
      eqE0 = RSDB.ScopedBridge.scopeCheckSignature-defEntry rs (scopedSigOf sc) (scopedEqOf sc) f
      ty0 , eqTy0 , eqR0 = bind-right-inv (SC.Scoped.scopeCheckType rs (sing (Monoid.mempty iMonoidScope)) (rawDefType (SC.lookupList defs f))) eqE0
      _   , _     , eqR0' = bind-right-inv (SC.Scoped.scopeCheckDefBody rs (rawDefBody (SC.lookupList defs f))) eqR0
      eqFst0 : ty0 ≡ fst (sigDefs {{SC.buildGlobals rs}} (scopedSigOf sc) f)
      eqFst0 = cong fst (right-inj eqR0')
      -- Step 2: target signature def entry
      eqE1 = RSDB.ScopedBridge.scopeCheckSignature-defEntry rs' (scopedSigOf sc') (scopedEqOf sc') f'
      ty1 , eqTy1 , eqR1 = bind-right-inv (SC.Scoped.scopeCheckType rs' (sing (Monoid.mempty iMonoidScope)) (rawDefType (SC.lookupList (applyRawDefsPlan ps defs) f'))) eqE1
      _   , _     , eqR1' = bind-right-inv (SC.Scoped.scopeCheckDefBody rs' (rawDefBody (SC.lookupList (applyRawDefsPlan ps defs) f'))) eqR1
      eqFst1 : ty1 ≡ fst (sigDefs {{SC.buildGlobals rs'}} (scopedSigOf sc') f')
      eqFst1 = cong fst (right-inj eqR1')
      -- Step 3: rawDefType equality
      eqRawTy : rawDefType (SC.lookupList defs f) ≡ rawDefType (SC.lookupList (applyRawDefsPlan ps defs) f')
      eqRawTy = trans (lookupList-map-eq rawDefName rawDefType defs (applyRawDefsPlan ps defs) eqNames eqTypes f)
                      (cong (λ z → rawDefType (SC.lookupList (applyRawDefsPlan ps defs) z)) (trNameIn-inv eqDS f'))
      -- Step 4: scopeCheckType congruence across `rs` and `rs'`
      eqCong = ScopeCheckCong.scopeCheckType-cong defs (applyRawDefsPlan ps defs) datas recs eqNames
                 (sing (Monoid.mempty iMonoidScope)) (rawDefType (SC.lookupList defs f))
      eqRight : Right (trType gEq ty0) ≡ Right ty1
      eqRight = trans (sym (trRight eqDS ty0))
                  (trans (cong (rew (λ ds → Either String (Type {{mkG ds}} (Monoid.mempty iMonoidScope))) eqDS) (sym eqTy0))
                    (trans eqCong (trans (cong (SC.Scoped.scopeCheckType rs' (sing (Monoid.mempty iMonoidScope))) eqRawTy) eqTy1)))
  in trans (sym (fst-trSig eqDS (scopedSigOf sc) f'))
           (trans (cong (trType gEq) (sym eqFst0)) (trans (right-inj eqRight) eqFst1))
  where
    mkG : Scope Name → Globals
    mkG ds = record
      { defScope         = ds
      ; dataScope        = Globals.dataScope        (SC.buildGlobals (MkRawSignature defs datas recs))
      ; dataParScope     = Globals.dataParScope     (SC.buildGlobals (MkRawSignature defs datas recs))
      ; dataIxScope      = Globals.dataIxScope      (SC.buildGlobals (MkRawSignature defs datas recs))
      ; dataConstructors = Globals.dataConstructors (SC.buildGlobals (MkRawSignature defs datas recs))
      ; dataFieldScope   = Globals.dataFieldScope   (SC.buildGlobals (MkRawSignature defs datas recs))
      ; recScope         = Globals.recScope         (SC.buildGlobals (MkRawSignature defs datas recs))
      ; recParScope      = Globals.recParScope      (SC.buildGlobals (MkRawSignature defs datas recs))
      ; recFieldScope    = Globals.recFieldScope    (SC.buildGlobals (MkRawSignature defs datas recs))
      ; recCon           = Globals.recCon           (SC.buildGlobals (MkRawSignature defs datas recs))
      }

    @0 trNameIn-inv : ∀ {@0 α₁ α₂ : Scope Name} (e : α₁ ≡ α₂) (x : NameIn α₂) →
      trNameIn e (trNameIn (sym e) x) ≡ x
    trNameIn-inv refl _ = refl

    @0 trRight : ∀ {@0 ds₁ ds₂ : Scope Name} (e : ds₁ ≡ ds₂) (t : Type {{mkG ds₁}} (Monoid.mempty iMonoidScope)) →
      rew (λ ds → Either String (Type {{mkG ds}} (Monoid.mempty iMonoidScope))) e (Right t)
        ≡ Right (trType (cong mkG e) t)
    trRight refl _ = refl

    @0 fst-trSig : ∀ {@0 ds₁ ds₂ : Scope Name} (e : ds₁ ≡ ds₂) (s : Signature {{mkG ds₁}}) (x : NameIn ds₂) →
      trType (cong mkG e) (fst (sigDefs {{mkG ds₁}} s (trNameIn (sym e) x))) ≡ fst (sigDefs {{mkG ds₂}} (trSig (cong mkG e) s) x)
    fst-trSig refl _ _ = refl

-- Helper: `nthRawPlan` exported cleanly
nthRawPlan : List RawAnnotationPlan → Nat → RawAnnotationPlan
nthRawPlan []       _       = rpKeep
nthRawPlan (p ∷ _)  zero    = p
nthRawPlan (_ ∷ ps) (suc k) = nthRawPlan ps k

private
  nameInIdxNat : ∀ {@0 α : Scope Name} → NameIn α → Nat
  nameInIdxNat (⟨ _ ⟩ (i ⟨ _ ⟩)) = indexToNat i

  @0 lookupList-body-applyRawDefsPlan :
    ∀ (ps : List RawAnnotationPlan) (defs : List RawDefEntry)
      (f : NameIn (SC.listToScope rawDefName defs)) →
    let eqDS = listToScope-map rawDefName defs (applyRawDefsPlan ps defs) (sym (applyRawDefsPlan-names ps defs))
    in rawDefBody (SC.lookupList (applyRawDefsPlan ps defs) (trNameIn eqDS f))
         ≡ applyRawSigDefPlan (nthRawPlan ps (nameInIdxNat f)) (rawDefBody (SC.lookupList defs f))
  lookupList-body-applyRawDefsPlan ps defs f =
    go ps defs (listToScope-map rawDefName defs (applyRawDefsPlan ps defs) (sym (applyRawDefsPlan-names ps defs))) f
    where
      opaque
        unfolding SC.listToScope SC.lookupList ScopeThings

        @0 go : (qs : List RawAnnotationPlan) (ds : List RawDefEntry)
          (eS : SC.listToScope rawDefName ds ≡ SC.listToScope rawDefName (applyRawDefsPlan qs ds))
          (v : NameIn (SC.listToScope rawDefName ds)) →
          rawDefBody (SC.lookupList (applyRawDefsPlan qs ds) (trNameIn eS v))
            ≡ applyRawSigDefPlan (nthRawPlan qs (nameInIdxNat v)) (rawDefBody (SC.lookupList ds v))
        go _ [] _ (⟨ _ ⟩ (_ ⟨ () ⟩))
        go [] (MkRawDefEntry n q ty RAxiomDef ∷ ds) eS v@(⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) =
          let es  = listToScope-map rawDefName ds (applyRawDefsPlan [] ds) (sym (applyRawDefsPlan-names [] ds))
              eS' = cong₂ (λ m sc → sc ▸ m) (refl {x = n}) es
              eqV = trans (trNameIn-uip eS eS' v) (trNameIn-zero refl es)
          in cong (λ z → rawDefBody (SC.lookupList (MkRawDefEntry n q ty RAxiomDef ∷ applyRawDefsPlan [] ds) z)) eqV
        go [] (MkRawDefEntry n q ty (RFunctionDef u) ∷ ds) eS v@(⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) =
          let es  = listToScope-map rawDefName ds (applyRawDefsPlan [] ds) (sym (applyRawDefsPlan-names [] ds))
              eS' = cong₂ (λ m sc → sc ▸ m) (refl {x = n}) es
              eqV = trans (trNameIn-uip eS eS' v) (trNameIn-zero refl es)
          in cong (λ z → rawDefBody (SC.lookupList (MkRawDefEntry n q ty (RFunctionDef u) ∷ applyRawDefsPlan [] ds) z)) eqV
        go [] (MkRawDefEntry n q ty bd ∷ ds) eS v@(⟨ y ⟩ (Suc k ⟨ IsSuc p ⟩)) =
          let es  = listToScope-map rawDefName ds (applyRawDefsPlan [] ds) (sym (applyRawDefsPlan-names [] ds))
              eS' = cong₂ (λ m sc → sc ▸ m) (refl {x = n}) es
              u   = ⟨ y ⟩ (k ⟨ p ⟩)
              eqV = trans (trNameIn-uip eS eS' v) (trNameIn-suc refl es u)
          in trans (cong (λ z → rawDefBody (SC.lookupList (MkRawDefEntry n q ty bd ∷ applyRawDefsPlan [] ds) z)) eqV)
                   (go [] ds es u)
        go (p₀ ∷ qs) (MkRawDefEntry n q ty bd ∷ ds) eS v@(⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) =
          let es  = listToScope-map rawDefName ds (applyRawDefsPlan qs ds) (sym (applyRawDefsPlan-names qs ds))
              eS' = cong₂ (λ m sc → sc ▸ m) (refl {x = n}) es
              eqV = trans (trNameIn-uip eS eS' v) (trNameIn-zero refl es)
          in cong (λ z → rawDefBody (SC.lookupList (MkRawDefEntry n q ty (applyRawSigDefPlan p₀ bd) ∷ applyRawDefsPlan qs ds) z)) eqV
        go (p₀ ∷ qs) (MkRawDefEntry n q ty bd ∷ ds) eS v@(⟨ y ⟩ (Suc k ⟨ IsSuc p ⟩)) =
          let es  = listToScope-map rawDefName ds (applyRawDefsPlan qs ds) (sym (applyRawDefsPlan-names qs ds))
              eS' = cong₂ (λ m sc → sc ▸ m) (refl {x = n}) es
              u   = ⟨ y ⟩ (k ⟨ p ⟩)
              eqV = trans (trNameIn-uip eS eS' v) (trNameIn-suc refl es u)
          in trans (cong (λ z → rawDefBody (SC.lookupList (MkRawDefEntry n q ty (applyRawSigDefPlan p₀ bd) ∷ applyRawDefsPlan qs ds) z)) eqV)
                   (go qs ds es u)

-- MAIN PART V (2/2) SOURCE BODY CERTIFICATION THEOREM:
-- Connects a definition's original raw body `u`, its scope-checked source term `t`,
-- its raw annotation plan `p = nthRawPlan ps (nameInIdxNat f)`, and a compatible
-- scoped plan `q : TermPlan t`, proving that the elaborated signature's actual
-- `getDefinition sig₁ f'` is EQUAL to `FunctionDef (applyTermPlan t' q')`!
@0 applyRawSigPlan-defBody-eq :
  ∀ (ps : List RawAnnotationPlan)
    (defs : List RawDefEntry) (datas : List RawDataEntry) (recs : List RawRecEntry)
    (sc : RawSignatureScoped (MkRawSignature defs datas recs))
    (pok : AllL (RawPlanScoped (MkRawSignature defs datas recs) 0) ps)
    (f : NameIn (Globals.defScope (SC.buildGlobals (MkRawSignature defs datas recs)))) →
  let rs   = MkRawSignature defs datas recs
      rs'  = applyRawSigPlan ps rs
      sc'  = applyRawSigPlan-scoped ps sc pok
      eqNames = sym (applyRawDefsPlan-names ps defs)
      eqDS = listToScope-map rawDefName defs (applyRawDefsPlan ps defs) eqNames
      gEq  = ScopeCheckCong.gEq defs (applyRawDefsPlan ps defs) datas recs eqNames
      f'   = trNameIn eqDS f
      p    = nthRawPlan ps (nameInIdxNat f)
      r0   = sing (Monoid.mempty iMonoidScope)
  in ∀ {u : RawTerm} {t : Term {{SC.buildGlobals rs}} (Monoid.mempty iMonoidScope)}
       {q : TermPlan {{SC.buildGlobals rs}} {{scopedSigOf sc}} t} →
     rawDefBody (SC.lookupList defs f) ≡ RFunctionDef u →
     SC.Scoped.scopeCheckTerm rs r0 u ≡ Right t →
     RawPlanCommute.CompatiblePlan rs (scopedSigOf sc) r0 p u t q →
     getDefinition {{SC.buildGlobals rs'}} (scopedSigOf sc') f'
       ≡ FunctionDef {{SC.buildGlobals rs'}} (trTerm gEq (applyTermPlan {{SC.buildGlobals rs}} {{scopedSigOf sc}} t q))
applyRawSigPlan-defBody-eq ps defs datas recs sc pok f {u = u} {t = t} {q = q} eqRawBody eqScopeU compat =
  let rs      = MkRawSignature defs datas recs
      rs'     = applyRawSigPlan ps rs
      sc'     = applyRawSigPlan-scoped ps sc pok
      eqNames = sym (applyRawDefsPlan-names ps defs)
      eqDS    = listToScope-map rawDefName defs (applyRawDefsPlan ps defs) eqNames
      gEq     = ScopeCheckCong.gEq defs (applyRawDefsPlan ps defs) datas recs eqNames
      f'      = trNameIn eqDS f
      p       = nthRawPlan ps (nameInIdxNat f)
      r0      = sing (Monoid.mempty iMonoidScope)
      -- 1. Commuting diagram in `rs`: scopeCheckTerm rs r0 (applyRawPlan p u) ≡ Right (applyTermPlan t q)
      eqComm : SC.Scoped.scopeCheckTerm rs r0 (applyRawPlan p u) ≡ Right (applyTermPlan {{SC.buildGlobals rs}} {{scopedSigOf sc}} t q)
      eqComm = RawPlanCommute.scope-elaboration-commutes rs (scopedSigOf sc) eqScopeU compat
      -- 2. Congruence to `rs'`: scopeCheckTerm rs' r0 (applyRawPlan p u) ≡ Right (trTerm gEq (applyTermPlan t q))
      eqCong = ScopeCheckCong.scopeCheckTerm-cong defs (applyRawDefsPlan ps defs) datas recs eqNames r0 (applyRawPlan p u)
      eqScope1 : SC.Scoped.scopeCheckTerm rs' r0 (applyRawPlan p u) ≡ Right (trTerm gEq (applyTermPlan {{SC.buildGlobals rs}} {{scopedSigOf sc}} t q))
      eqScope1 = trans (sym eqCong)
                   (trans (cong (rew (λ ds → Either String (Term {{mkG ds}} (Monoid.mempty iMonoidScope))) eqDS) eqComm)
                          (trRightT eqDS (applyTermPlan {{SC.buildGlobals rs}} {{scopedSigOf sc}} t q)))
      -- 3. Raw body of `f'` in `rs'` is `RFunctionDef (applyRawPlan p u)`
      eqBody1 : rawDefBody (SC.lookupList (applyRawDefsPlan ps defs) f') ≡ RFunctionDef (applyRawPlan p u)
      eqBody1 = trans (lookupList-body-applyRawDefsPlan ps defs f) (cong (applyRawSigDefPlan p) eqRawBody)
      -- 4. Target signature def entry for `f'`
      eqE1 = RSDB.ScopedBridge.scopeCheckSignature-defEntry rs' (scopedSigOf sc') (scopedEqOf sc') f'
      _    , _     , eqR1  = bind-right-inv (SC.Scoped.scopeCheckType rs' r0 (rawDefType (SC.lookupList (applyRawDefsPlan ps defs) f'))) eqE1
      defn , eqDef , eqR1' = bind-right-inv (SC.Scoped.scopeCheckDefBody rs' (rawDefBody (SC.lookupList (applyRawDefsPlan ps defs) f'))) eqR1
      eqSnd1 : defn ≡ getDefinition {{SC.buildGlobals rs'}} (scopedSigOf sc') f'
      eqSnd1 = cong snd (right-inj eqR1')
      eqDef' : SC.Scoped.scopeCheckDefBody rs' (RFunctionDef (applyRawPlan p u)) ≡ Right defn
      eqDef' = trans (cong (SC.Scoped.scopeCheckDefBody rs') (sym eqBody1)) eqDef
      eqRight : Right defn ≡ Right (FunctionDef {{SC.buildGlobals rs'}} (trTerm gEq (applyTermPlan {{SC.buildGlobals rs}} {{scopedSigOf sc}} t q)))
      eqRight = trans (sym eqDef') (cong (Functor.fmap iFunctorEither (FunctionDef {{SC.buildGlobals rs'}})) eqScope1)
  in trans (sym eqSnd1) (right-inj eqRight)
  where
    mkG : Scope Name → Globals
    mkG ds = record
      { defScope         = ds
      ; dataScope        = Globals.dataScope        (SC.buildGlobals (MkRawSignature defs datas recs))
      ; dataParScope     = Globals.dataParScope     (SC.buildGlobals (MkRawSignature defs datas recs))
      ; dataIxScope      = Globals.dataIxScope      (SC.buildGlobals (MkRawSignature defs datas recs))
      ; dataConstructors = Globals.dataConstructors (SC.buildGlobals (MkRawSignature defs datas recs))
      ; dataFieldScope   = Globals.dataFieldScope   (SC.buildGlobals (MkRawSignature defs datas recs))
      ; recScope         = Globals.recScope         (SC.buildGlobals (MkRawSignature defs datas recs))
      ; recParScope      = Globals.recParScope      (SC.buildGlobals (MkRawSignature defs datas recs))
      ; recFieldScope    = Globals.recFieldScope    (SC.buildGlobals (MkRawSignature defs datas recs))
      ; recCon           = Globals.recCon           (SC.buildGlobals (MkRawSignature defs datas recs))
      }

    @0 trRightT : ∀ {@0 ds₁ ds₂ : Scope Name} (e : ds₁ ≡ ds₂) (x : Term {{mkG ds₁}} (Monoid.mempty iMonoidScope)) →
      rew (λ ds → Either String (Term {{mkG ds}} (Monoid.mempty iMonoidScope))) e (Right x)
        ≡ Right (trTerm (cong mkG e) x)
    trRightT refl _ = refl

-- Also for axioms: an axiom in `rs` remains `AxiomDef` in `rs'`!
@0 applyRawSigPlan-defAxiom-eq :
  ∀ (ps : List RawAnnotationPlan)
    (defs : List RawDefEntry) (datas : List RawDataEntry) (recs : List RawRecEntry)
    (sc : RawSignatureScoped (MkRawSignature defs datas recs))
    (pok : AllL (RawPlanScoped (MkRawSignature defs datas recs) 0) ps)
    (f : NameIn (Globals.defScope (SC.buildGlobals (MkRawSignature defs datas recs)))) →
  let rs   = MkRawSignature defs datas recs
      rs'  = applyRawSigPlan ps rs
      sc'  = applyRawSigPlan-scoped ps sc pok
      eqDS = listToScope-map rawDefName defs (applyRawDefsPlan ps defs) (sym (applyRawDefsPlan-names ps defs))
      f'   = trNameIn eqDS f
  in rawDefBody (SC.lookupList defs f) ≡ RAxiomDef →
     getDefinition {{SC.buildGlobals rs'}} (scopedSigOf sc') f' ≡ AxiomDef {{SC.buildGlobals rs'}}
applyRawSigPlan-defAxiom-eq ps defs datas recs sc pok f eqAx =
  let rs   = MkRawSignature defs datas recs
      rs'  = applyRawSigPlan ps rs
      sc'  = applyRawSigPlan-scoped ps sc pok
      eqDS = listToScope-map rawDefName defs (applyRawDefsPlan ps defs) (sym (applyRawDefsPlan-names ps defs))
      f'   = trNameIn eqDS f
      p    = nthRawPlan ps (nameInIdxNat f)
      r0   = sing (Monoid.mempty iMonoidScope)
      eqBody1 : rawDefBody (SC.lookupList (applyRawDefsPlan ps defs) f') ≡ RAxiomDef
      eqBody1 = trans (lookupList-body-applyRawDefsPlan ps defs f) (cong (applyRawSigDefPlan p) eqAx)
      eqE1 = RSDB.ScopedBridge.scopeCheckSignature-defEntry rs' (scopedSigOf sc') (scopedEqOf sc') f'
      _    , _     , eqR1  = bind-right-inv (SC.Scoped.scopeCheckType rs' r0 (rawDefType (SC.lookupList (applyRawDefsPlan ps defs) f'))) eqE1
      defn , eqDef , eqR1' = bind-right-inv (SC.Scoped.scopeCheckDefBody rs' (rawDefBody (SC.lookupList (applyRawDefsPlan ps defs) f'))) eqR1
      eqSnd1 : defn ≡ getDefinition {{SC.buildGlobals rs'}} (scopedSigOf sc') f'
      eqSnd1 = cong snd (right-inj eqR1')
      eqDef' : Right (AxiomDef {{SC.buildGlobals rs'}}) ≡ Right defn
      eqDef' = trans (cong (SC.Scoped.scopeCheckDefBody rs') (sym eqBody1)) eqDef
  in trans (sym eqSnd1) (sym (right-inj eqDef'))
