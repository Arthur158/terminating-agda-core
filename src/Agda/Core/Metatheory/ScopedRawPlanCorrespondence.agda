{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.RawElaborationCorrespondence
open import Agda.Core.Metatheory.RawAnnotationDependencyPreservation
  using (applyRawDefsPlan-names)
open import Agda.Core.Metatheory.BinderAwareAnnotationPlan

-- | Part V (1/2): Raw/Scoped Elaboration Commuting Diagram (`ScopedRawPlanCorrespondence`).
--
-- Establishes:
--   1. `applyRawSigPlan-globals-eq`: `SC.buildGlobals (applyRawSigPlan ps rs) ≡ SC.buildGlobals rs`
--      (because raw body elaboration preserves definition names, datatypes, and records!).
--   2. `CompatiblePlan rα p u t q`: structural correspondence between a raw
--      `RawAnnotationPlan` `p` on raw term `u` and a binder-aware `TermPlan t` `q`
--      on scoped term `t`.
--   3. `scope-elaboration-commutes`:
--        `scopeCheckTerm rα u ≡ Right t → CompatiblePlan rα p u t q →
--         scopeCheckTerm rα (applyRawPlan p u) ≡ Right (applyTermPlan t q)`
--   4. Executable `scopeCheckPlan` converting a `RawAnnotationPlan` into a
--      `TermPlan t`, together with its soundness theorem `scopeCheckPlan-sound`!
module Agda.Core.Metatheory.ScopedRawPlanCorrespondence where

-- =========================================================================
-- 1. Global Scope Equality Across Raw Signature Elaboration
-- =========================================================================

private
  @0 listToScope-map : ∀ {A : Set} (f : A → Name) (xs ys : List A) →
    map f xs ≡ map f ys → SC.listToScope f xs ≡ SC.listToScope f ys
  listToScope-map {A = A} f xs ys eq = go xs ys eq
    where
      opaque
        unfolding SC.listToScope

        @0 go : (as bs : List A) → map f as ≡ map f bs → SC.listToScope f as ≡ SC.listToScope f bs
        go []       []       _    = refl
        go []       (_ ∷ _)  ()
        go (_ ∷ _)  []       ()
        go (a ∷ as) (b ∷ bs) eqC  =
          let h1 = cong (λ { [] → f a ; (z ∷ _) → z }) eqC
              h2 = cong (λ { [] → []  ; (_ ∷ zs) → zs }) eqC
          in cong₂ (λ n sc → Erased n ∷ sc) h1 (go as bs h2)

@0 applyRawSigPlan-defScope-eq : ∀ (ps : List RawAnnotationPlan) (rs : RawSignature) →
  Globals.defScope (SC.buildGlobals (applyRawSigPlan ps rs)) ≡ Globals.defScope (SC.buildGlobals rs)
applyRawSigPlan-defScope-eq ps (MkRawSignature defs _ _) =
  listToScope-map rawDefName (applyRawDefsPlan ps defs) defs (applyRawDefsPlan-names ps defs)

@0 applyRawSigPlan-globals-eq : ∀ (ps : List RawAnnotationPlan) (rs : RawSignature) →
  SC.buildGlobals (applyRawSigPlan ps rs) ≡ SC.buildGlobals rs
applyRawSigPlan-globals-eq ps rs@(MkRawSignature defs datas recs) =
  let eqDef : SC.listToScope rawDefName (applyRawDefsPlan ps defs) ≡ SC.listToScope rawDefName defs
      eqDef = listToScope-map rawDefName (applyRawDefsPlan ps defs) defs (applyRawDefsPlan-names ps defs)
  in cong (λ ds → record
       { defScope         = ds
       ; dataScope        = Globals.dataScope        (SC.buildGlobals rs)
       ; dataParScope     = Globals.dataParScope     (SC.buildGlobals rs)
       ; dataIxScope      = Globals.dataIxScope      (SC.buildGlobals rs)
       ; dataConstructors = Globals.dataConstructors (SC.buildGlobals rs)
       ; dataFieldScope   = Globals.dataFieldScope   (SC.buildGlobals rs)
       ; recScope         = Globals.recScope         (SC.buildGlobals rs)
       ; recParScope      = Globals.recParScope      (SC.buildGlobals rs)
       ; recFieldScope    = Globals.recFieldScope    (SC.buildGlobals rs)
       ; recCon           = Globals.recCon           (SC.buildGlobals rs)
       }) eqDef

-- =========================================================================
-- 2. Commuting Diagram Between `applyRawPlan` and `applyTermPlan`
-- =========================================================================

private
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

  @0 ap-right-inv : ∀ {A B C : Set} {mf : Either A (B → C)} {mb : Either A B} {c : C} →
    (mf <*> mb) ≡ Right c →
    Σ[ f ∈ (B → C) ] (Σ[ b ∈ B ] ((mf ≡ Right f) × ((mb ≡ Right b) × (f b ≡ c))))
  ap-right-inv {mf = Left _}  ()
  ap-right-inv {mf = Right _} {mb = Left _}  ()
  ap-right-inv {mf = Right f} {mb = Right b} refl = f , (b , (refl , (refl , refl)))

  @0 right-inj : ∀ {A B : Set} {x y : B} → Right {a = A} x ≡ Right y → x ≡ y
  right-inj refl = refl

  @0 rew : ∀ {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y
  rew _ refl p = p

module RawPlanCommute (rs : RawSignature) (sig : Signature {{SC.buildGlobals rs}}) where
  open SC.Scoped rs
  private
    instance
      @0 iGlob : Globals
      iGlob = SC.buildGlobals rs
      iSig : Signature
      iSig = sig
    open module @0 G = Globals iGlob

  -- Structural compatibility between raw plan `p` on raw term `u` and
  -- scoped plan `q : TermPlan t` on scoped term `t`!
  data CompatiblePlan : ∀ {@0 α : Scope Name} (rα : Singleton α) →
      RawAnnotationPlan → RawTerm → (t : Term α) → TermPlan t → Set where
    cpKeep : ∀ {@0 α} (rα : Singleton α) (u : RawTerm) (t : Term α) →
             CompatiblePlan rα rpKeep u t tpKeep
    cpWrap : ∀ {@0 α} (rα : Singleton α) {rty : RawType} {sty : Type α}
               {p : RawAnnotationPlan} {u : RawTerm} {t : Term α} {q : TermPlan t} →
             scopeCheckType rα rty ≡ Right sty →
             CompatiblePlan rα p u t q →
             CompatiblePlan rα (rpWrap rty p) u t (tpWrap sty q)
    cpApp  : ∀ {@0 α} (rα : Singleton α) {p₁ p₂ : RawAnnotationPlan} {u₁ u₂ : RawTerm}
               {t₁ t₂ : Term α} {q₁ : TermPlan t₁} {q₂ : TermPlan t₂} →
             CompatiblePlan rα p₁ u₁ t₁ q₁ →
             CompatiblePlan rα p₂ u₂ t₂ q₂ →
             CompatiblePlan rα (rpApp p₁ p₂) (RApp u₁ u₂) (TApp t₁ t₂) (tpApp q₁ q₂)
    cpLam  : ∀ {@0 α} (rα : Singleton α) {@0 x : Name} {p : RawAnnotationPlan} {u : RawTerm}
               {t : Term (α ▸ x)} {q : TermPlan t} →
             CompatiblePlan (singBind {x = x} rα) p u t q →
             CompatiblePlan rα (rpLam p) (RLam u) (TLam x t) (tpLam q)
    cpLet  : ∀ {@0 α} (rα : Singleton α) {@0 x : Name} {p₁ p₂ : RawAnnotationPlan} {u₁ u₂ : RawTerm}
               {t₁ : Term α} {t₂ : Term (α ▸ x)} {q₁ : TermPlan t₁} {q₂ : TermPlan t₂} →
             CompatiblePlan rα p₁ u₁ t₁ q₁ →
             CompatiblePlan (singBind {x = x} rα) p₂ u₂ t₂ q₂ →
             CompatiblePlan rα (rpLet p₁ p₂) (RLet u₁ u₂) (TLet x t₁ t₂) (tpLet q₁ q₂)
    cpProj : ∀ {@0 α} (rα : Singleton α) {rNat fNat : Nat} {rn : NameRec} {f : NameProj rn}
               {p : RawAnnotationPlan} {u : RawTerm} {t : Term α} {q : TermPlan t} →
             CompatiblePlan rα p u t q →
             CompatiblePlan rα (rpProj p) (RProj rNat u fNat) (TProj {rn = rn} t f) (tpProj q)
    cpLSuc : ∀ {@0 α} (rα : Singleton α) {p : RawAnnotationPlan} {u : RawTerm}
               {t : Term α} {q : TermPlan t} →
             CompatiblePlan rα p u t q →
             CompatiblePlan rα (rpLSuc p) (RLSuc u) (TLSuc t) (tpLSuc q)
    cpLMax : ∀ {@0 α} (rα : Singleton α) {p₁ p₂ : RawAnnotationPlan} {u₁ u₂ : RawTerm}
               {t₁ t₂ : Term α} {q₁ : TermPlan t₁} {q₂ : TermPlan t₂} →
             CompatiblePlan rα p₁ u₁ t₁ q₁ →
             CompatiblePlan rα p₂ u₂ t₂ q₂ →
             CompatiblePlan rα (rpLMax p₁ p₂) (RLMax u₁ u₂) (TLMax t₁ t₂) (tpLMax q₁ q₂)

  -- MAIN PART V COMMUTING DIAGRAM THEOREM:
  --   scopeCheckTerm (applyRawPlan p u) ≡ Right (applyTermPlan t q)
  opaque
    unfolding ScopeThings RScope ScopeCheckThings

    @0 scope-elaboration-commutes :
      ∀ {@0 α : Scope Name} {rα : Singleton α} {p : RawAnnotationPlan}
        {u : RawTerm} {t : Term α} {q : TermPlan t} →
      scopeCheckTerm rα u ≡ Right t →
      CompatiblePlan rα p u t q →
      scopeCheckTerm rα (applyRawPlan p u) ≡ Right (applyTermPlan t q)
    scope-elaboration-commutes eqU (cpKeep _ _ _) = eqU
    scope-elaboration-commutes {rα = rα} eqU (cpWrap _ eqTy cp)
      rewrite scope-elaboration-commutes eqU cp | eqTy = refl
    scope-elaboration-commutes {rα = rα} eqU (cpApp _ cp₁ cp₂) =
      let f , t₂' , eq1 , eq2 , eq3 = ap-right-inv eqU
          t₁' , eqT1 , eqF = fmap-right-inv eq1
          eqPair : TApp t₁' t₂' ≡ TApp _ _
          eqPair = trans (cong (λ g → g t₂') eqF) eq3
          eq1' : t₁' ≡ _
          eq1' = cong (λ { (TApp a _) → a ; _ → t₁' }) eqPair
          eq2' : t₂' ≡ _
          eq2' = cong (λ { (TApp _ b) → b ; _ → t₂' }) eqPair
          ih1 = scope-elaboration-commutes (trans eqT1 (cong Right eq1')) cp₁
          ih2 = scope-elaboration-commutes (trans eq2 (cong Right eq2')) cp₂
      in trans (cong₂ _<*>_ (cong (TApp <$>_) ih1) ih2) refl
    scope-elaboration-commutes {rα = rα} eqU (cpLam _ {x = x} {p = p} {u = u} {t = t} {q = q} cp) =
      let b' , eqB , eqLam = fmap-right-inv eqU
      in go x t q eqB eqLam cp
      where
        @0 go : ∀ (@0 x' : Name) (t' : Term (bind _ x')) (q' : TermPlan t') {b' : Term (bind _ "x")} →
          scopeCheckTerm (singBind rα) u ≡ Right b' →
          TLam "x" b' ≡ TLam x' t' →
          CompatiblePlan (singBind {x = x'} rα) p u t' q' →
          (TLam "x" <$> scopeCheckTerm (singBind rα) (applyRawPlan p u)) ≡ Right (TLam x' (applyTermPlan t' q'))
        go _ _ _ eqB refl cp' = cong (TLam "x" <$>_) (scope-elaboration-commutes eqB cp')
    scope-elaboration-commutes {rα = rα} eqU (cpLet _ {x = x} {p₁ = p₁} {p₂ = p₂} {u₁ = u₁} {u₂ = u₂} {t₁ = t₁} {t₂ = t₂} {q₁ = q₁} {q₂ = q₂} cp₁ cp₂) =
      let f , t₂' , eq1 , eq2 , eq3 = ap-right-inv eqU
          t₁' , eqT1 , eqF = fmap-right-inv eq1
          eqPair = trans (cong (λ g → g t₂') eqF) eq3
      in go x t₁ t₂ q₁ q₂ eqT1 eq2 eqPair cp₁ cp₂
      where
        @0 go : ∀ (@0 x' : Name) (t₁' : Term _) (t₂' : Term (bind _ x')) (q₁' : TermPlan t₁') (q₂' : TermPlan t₂')
          {a' : Term _} {b' : Term (bind _ "x")} →
          scopeCheckTerm rα u₁ ≡ Right a' →
          scopeCheckTerm (singBind rα) u₂ ≡ Right b' →
          TLet "x" a' b' ≡ TLet x' t₁' t₂' →
          CompatiblePlan rα p₁ u₁ t₁' q₁' →
          CompatiblePlan (singBind {x = x'} rα) p₂ u₂ t₂' q₂' →
          ((TLet "x" <$> scopeCheckTerm rα (applyRawPlan p₁ u₁)) <*> scopeCheckTerm (singBind rα) (applyRawPlan p₂ u₂))
            ≡ Right (TLet x' (applyTermPlan t₁' q₁') (applyTermPlan t₂' q₂'))
        go _ _ _ _ _ eqT1 eq2 refl cp₁' cp₂' =
          trans (cong₂ _<*>_ (cong (TLet "x" <$>_) (scope-elaboration-commutes eqT1 cp₁'))
                             (scope-elaboration-commutes eq2 cp₂')) refl
    scope-elaboration-commutes {rα = rα} eqU (cpProj _ {rNat = rNat} {fNat = fNat} {rn = rn₁} {f = f₁} {p = p} {u = u} {t = t} {q = q} cp) =
      let rn , eqR , eq1 = bind-right-inv (SC.scopeCheckNatIn rNat singRecScope) eqU
          f  , eqF , eq2 = bind-right-inv (SC.scopeCheckNatInR fNat (singRecFieldScope rn)) eq1
          u' , eqU' , eq3 = bind-right-inv (scopeCheckTerm rα u) eq2
          eqP : TProj {rn = rn} u' f ≡ TProj {rn = rn₁} t f₁
          eqP = right-inj eq3
      in go rn f eqR eqF eqU' eqP
      where
        @0 go : (rn : NameRec) (f : NameProj rn) →
          SC.scopeCheckNatIn rNat singRecScope ≡ Right rn →
          SC.scopeCheckNatInR fNat (singRecFieldScope rn) ≡ Right f →
          ∀ {u'} → scopeCheckTerm rα u ≡ Right u' →
          TProj {rn = rn} u' f ≡ TProj {rn = rn₁} t f₁ →
          scopeCheckTerm rα (RProj rNat (applyRawPlan p u) fNat) ≡ Right (TProj {rn = rn₁} (applyTermPlan t q) f₁)
        go rn f eqR eqF eqU' refl
          rewrite eqR | eqF | scope-elaboration-commutes eqU' cp = refl
    scope-elaboration-commutes {rα = rα} eqU (cpLSuc _ cp) =
      let u' , eqU' , eqS = fmap-right-inv eqU
          eqU'' : u' ≡ _
          eqU'' = cong (λ { (TLSuc x) → x ; _ → u' }) eqS
          ih = scope-elaboration-commutes (trans eqU' (cong Right eqU'')) cp
      in cong (TLSuc <$>_) ih
    scope-elaboration-commutes {rα = rα} eqU (cpLMax _ cp₁ cp₂) =
      let f , t₂' , eq1 , eq2 , eq3 = ap-right-inv eqU
          t₁' , eqT1 , eqF = fmap-right-inv eq1
          eqPair : TLMax t₁' t₂' ≡ TLMax _ _
          eqPair = trans (cong (λ g → g t₂') eqF) eq3
          eq1' : t₁' ≡ _
          eq1' = cong (λ { (TLMax a _) → a ; _ → t₁' }) eqPair
          eq2' : t₂' ≡ _
          eq2' = cong (λ { (TLMax _ b) → b ; _ → t₂' }) eqPair
          ih1 = scope-elaboration-commutes (trans eqT1 (cong Right eq1')) cp₁
          ih2 = scope-elaboration-commutes (trans eq2 (cong Right eq2')) cp₂
      in trans (cong₂ _<*>_ (cong (TLMax <$>_) ih1) ih2) refl

  -- =========================================================================
  -- 3. Executable `scopeCheckPlan` (converts `RawAnnotationPlan` → `TermPlan t`)
  -- =========================================================================

  scopeCheckPlan : ∀ {@0 α : Scope Name} (rα : Singleton α) →
    RawAnnotationPlan → RawTerm → (t : Term α) → Either String (TermPlan t)
  scopeCheckPlan _ rpKeep _ _ = Right tpKeep
  scopeCheckPlan rα (rpWrap rty p) u t =
    tpWrap <$> scopeCheckType rα rty <*> scopeCheckPlan rα p u t
  scopeCheckPlan rα (rpApp p₁ p₂) (RApp u₁ u₂) (TApp t₁ t₂) =
    tpApp <$> scopeCheckPlan rα p₁ u₁ t₁ <*> scopeCheckPlan rα p₂ u₂ t₂
  scopeCheckPlan _ (rpApp _ _) _ _ = Left "plan/term mismatch on app"
  scopeCheckPlan rα (rpLam p) (RLam u) (TLam x t) =
    tpLam <$> scopeCheckPlan (singBind {x = x} rα) p u t
  scopeCheckPlan _ (rpLam _) _ _ = Left "plan/term mismatch on lam"
  scopeCheckPlan rα (rpLet p₁ p₂) (RLet u₁ u₂) (TLet x t₁ t₂) =
    tpLet <$> scopeCheckPlan rα p₁ u₁ t₁ <*> scopeCheckPlan (singBind {x = x} rα) p₂ u₂ t₂
  scopeCheckPlan _ (rpLet _ _) _ _ = Left "plan/term mismatch on let"
  scopeCheckPlan rα (rpProj p) (RProj _ u _) (TProj t _) =
    tpProj <$> scopeCheckPlan rα p u t
  scopeCheckPlan _ (rpProj _) _ _ = Left "plan/term mismatch on proj"
  scopeCheckPlan rα (rpLSuc p) (RLSuc u) (TLSuc t) =
    tpLSuc <$> scopeCheckPlan rα p u t
  scopeCheckPlan _ (rpLSuc _) _ _ = Left "plan/term mismatch on lsuc"
  scopeCheckPlan rα (rpLMax p₁ p₂) (RLMax u₁ u₂) (TLMax t₁ t₂) =
    tpLMax <$> scopeCheckPlan rα p₁ u₁ t₁ <*> scopeCheckPlan rα p₂ u₂ t₂
  scopeCheckPlan _ (rpLMax _ _) _ _ = Left "plan/term mismatch on lmax"

  @0 scopeCheckPlan-sound : ∀ {@0 α : Scope Name} (rα : Singleton α)
    (p : RawAnnotationPlan) (u : RawTerm) (t : Term α) {q : TermPlan t} →
    scopeCheckPlan rα p u t ≡ Right q →
    CompatiblePlan rα p u t q
  scopeCheckPlan-sound rα rpKeep u t refl = cpKeep rα u t
  scopeCheckPlan-sound rα (rpWrap rty p) u t eq =
    let f , q' , eq1 , eq2 , eq3 = ap-right-inv eq
        sty , eqTy , eqF = fmap-right-inv eq1
    in rew (CompatiblePlan rα (rpWrap rty p) u t) (trans (cong (λ g → g q') eqF) eq3)
         (cpWrap rα eqTy (scopeCheckPlan-sound rα p u t eq2))
  scopeCheckPlan-sound rα (rpApp p₁ p₂) (RApp u₁ u₂) (TApp t₁ t₂) eq =
    let f , q₂ , eq1 , eq2 , eq3 = ap-right-inv eq
        q₁ , eqQ1 , eqF = fmap-right-inv eq1
    in rew (CompatiblePlan rα (rpApp p₁ p₂) (RApp u₁ u₂) (TApp t₁ t₂))
         (trans (cong (λ g → g q₂) eqF) eq3)
         (cpApp rα (scopeCheckPlan-sound rα p₁ u₁ t₁ eqQ1) (scopeCheckPlan-sound rα p₂ u₂ t₂ eq2))
  scopeCheckPlan-sound rα (rpLam p) (RLam u) (TLam x t) eq =
    let q' , eqQ , eqL = fmap-right-inv eq
    in rew (CompatiblePlan rα (rpLam p) (RLam u) (TLam x t)) eqL
         (cpLam rα (scopeCheckPlan-sound (singBind {x = x} rα) p u t eqQ))
  scopeCheckPlan-sound rα (rpLet p₁ p₂) (RLet u₁ u₂) (TLet x t₁ t₂) eq =
    let f , q₂ , eq1 , eq2 , eq3 = ap-right-inv eq
        q₁ , eqQ1 , eqF = fmap-right-inv eq1
    in rew (CompatiblePlan rα (rpLet p₁ p₂) (RLet u₁ u₂) (TLet x t₁ t₂))
         (trans (cong (λ g → g q₂) eqF) eq3)
         (cpLet rα (scopeCheckPlan-sound rα p₁ u₁ t₁ eqQ1) (scopeCheckPlan-sound (singBind {x = x} rα) p₂ u₂ t₂ eq2))
  scopeCheckPlan-sound rα (rpProj p) (RProj _ u _) (TProj t _) eq =
    let q' , eqQ , eqP = fmap-right-inv eq
    in rew (CompatiblePlan rα (rpProj p) (RProj _ u _) (TProj t _)) eqP
         (cpProj rα (scopeCheckPlan-sound rα p u t eqQ))
  scopeCheckPlan-sound rα (rpLSuc p) (RLSuc u) (TLSuc t) eq =
    let q' , eqQ , eqS = fmap-right-inv eq
    in rew (CompatiblePlan rα (rpLSuc p) (RLSuc u) (TLSuc t)) eqS
         (cpLSuc rα (scopeCheckPlan-sound rα p u t eqQ))
  scopeCheckPlan-sound rα (rpLMax p₁ p₂) (RLMax u₁ u₂) (TLMax t₁ t₂) eq =
    let f , q₂ , eq1 , eq2 , eq3 = ap-right-inv eq
        q₁ , eqQ1 , eqF = fmap-right-inv eq1
    in rew (CompatiblePlan rα (rpLMax p₁ p₂) (RLMax u₁ u₂) (TLMax t₁ t₂))
         (trans (cong (λ g → g q₂) eqF) eq3)
         (cpLMax rα (scopeCheckPlan-sound rα p₁ u₁ t₁ eqQ1) (scopeCheckPlan-sound rα p₂ u₂ t₂ eq2))
