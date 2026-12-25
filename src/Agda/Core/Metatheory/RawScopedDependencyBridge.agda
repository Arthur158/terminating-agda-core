{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination using (nameInNat)
import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.RawScopeCompleteness using (RawSignatureScoped; AllL)
open import Agda.Core.Metatheory.StructuralSignature using (scopedSigOf; scopedEqOf)
import Agda.Core.Metatheory.DefinitionDependencies as DD
open import Agda.Core.Metatheory.RawElaborationCorrespondence
open import Agda.Core.Metatheory.RawDefinitionDependencies
open import Agda.Core.Metatheory.RawAnnotationDependencyPreservation

-- | Part IV (P1): Raw-to-Scoped Acyclicity Transport (`RawScopedDependencyBridge`).
--
-- Proves that raw definition dependency ordering (`RawAcyclicDefinitions rs ord`)
-- survives successful scope checking (`SC.Scoped.scopeCheckSignature rs ≡ Right sig`),
-- constructively producing `DD.AcyclicDefinitions rs (scopedSigOf sc) ord`!
--
-- Key theorems:
--   1. `scopeCheckNatIn-index`: if `scopeCheckNatIn n s ≡ Right f`, then `nameInNat f ≡ n`.
--   2. `scopeCheckTerm-preserves-order`: if `scopeCheckTerm rα u ≡ Right t` and
--      `RawCallsRespectOrder ord caller u`, then `DD.CallsRespectOrder rs sig ord caller t`.
--   3. `scopeCheckSignature-defEntry`: if `scopeCheckSignature rs ≡ Right sig`, then
--      for every `f : NameIn defScope`, `scopeCheckDefEntry f ≡ Right (sigDefs sig f)`.
--   4. `raw-acyclic-to-scoped`: `RawAcyclicDefinitions rs ord → DD.AcyclicDefinitions rs (scopedSigOf sc) ord`.
--   5. `elaborated-signature-acyclic`: composes Parts II–IV to construct
--      `DD.AcyclicDefinitions (applyRawSigPlan ps rs) (scopedSigOf sc') ord`
--      PURELY from source-side `RawAcyclicDefinitions rs ord` + `RawPlansRespectOrder ord 0 ps`!
--      (COMPLETELY ELIMINATING `sdcAcyc` as a target-side assumption!)
module Agda.Core.Metatheory.RawScopedDependencyBridge where

-- =========================================================================
-- 1. Core Index Correspondence: `scopeCheckNatIn n s ≡ Right f → nameInNat f ≡ n`
-- =========================================================================

private
  @0 eqNat-sound : ∀ (a b : Nat) → (a == b) ≡ True → a ≡ b
  eqNat-sound zero    zero    _  = refl
  eqNat-sound zero    (suc _) ()
  eqNat-sound (suc _) zero    ()
  eqNat-sound (suc a) (suc b) eq = cong suc (eqNat-sound a b eq)

  @0 plusZeroR : ∀ (k : Nat) → (k + 0) ≡ k
  plusZeroR zero    = refl
  plusZeroR (suc k) = cong suc (plusZeroR k)

  @0 plusOneR : ∀ (k : Nat) → (k + 1) ≡ suc k
  plusOneR zero    = refl
  plusOneR (suc k) = cong suc (plusOneR k)

  @0 plusSucR : ∀ (a b : Nat) → (a + suc b) ≡ suc (a + b)
  plusSucR zero    _ = refl
  plusSucR (suc a) b = cong suc (plusSucR a b)

  @0 right-inj : ∀ {A B : Set} {x y : B} → Right {a = A} x ≡ Right y → x ≡ y
  right-inj refl = refl

  @0 rew : ∀ {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y
  rew _ refl p = p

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

-- =========================================================================
-- 1. Raw-to-Scoped Order Preservation for `scopeCheckTerm` & `scopeCheckSignature`
-- =========================================================================

module ScopedBridge (rs : RawSignature) (sig : Signature {{SC.buildGlobals rs}}) where
  open SC.Scoped rs
  private
    instance
      @0 iGlob : Globals
      iGlob = SC.buildGlobals rs
      iSig : Signature
      iSig = sig
    open module @0 G = Globals iGlob

  open DD rs sig

  opaque
    unfolding ScopeThings SC.scopeCheckNatIn SC.scopeCheckNatInGo

    @0 scopeCheckNatInGo-index : ∀ {@0 β : Scope Name} (target cur : Nat)
      (s : Singleton β) {f : NameIn β} →
      SC.scopeCheckNatInGo target cur s ≡ Right f →
      cur + nameInNat f ≡ target
    scopeCheckNatInGo-index _ _ ([] ⟨ refl ⟩) ()
    scopeCheckNatInGo-index target cur ((Erased x ∷ s) ⟨ refl ⟩) {f} eq =
      go (cur == target) refl eq
      where
        @0 go : (b : Bool) → (cur == target) ≡ b →
          (if b then Right (⟨ x ⟩ (Zero ⟨ IsZero refl ⟩))
           else either Left (λ where (⟨ y ⟩ (k ⟨ p ⟩)) → Right (⟨ y ⟩ (Suc k ⟨ IsSuc p ⟩)))
                  (SC.scopeCheckNatInGo target (cur + 1) (s ⟨ refl ⟩))) ≡ Right f →
          cur + nameInNat f ≡ target
        go True eqT refl = trans (plusZeroR cur) (eqNat-sound cur target eqT)
        go False _ eqF = goRec (SC.scopeCheckNatInGo target (cur + 1) (s ⟨ refl ⟩)) refl eqF
          where
            @0 goRec : (r : Either String (NameIn _)) →
              SC.scopeCheckNatInGo target (cur + 1) (s ⟨ refl ⟩) ≡ r →
              either Left (λ where (⟨ y ⟩ (k ⟨ p ⟩)) → Right (⟨ y ⟩ (Suc k ⟨ IsSuc p ⟩))) r ≡ Right f →
              cur + nameInNat f ≡ target
            goRec (Left _) _ ()
            goRec (Right (⟨ y ⟩ (k ⟨ p ⟩))) eqR refl =
              let ih = scopeCheckNatInGo-index target (cur + 1) (s ⟨ refl ⟩) eqR
              in trans (plusSucR cur (nameInNat (⟨ y ⟩ (k ⟨ p ⟩))))
                       (trans (cong (_+ nameInNat (⟨ y ⟩ (k ⟨ p ⟩))) (sym (plusOneR cur))) ih)

    @0 scopeCheckNatIn-index : ∀ {@0 β : Scope Name} (target : Nat)
      (s : Singleton β) {f : NameIn β} →
      SC.scopeCheckNatIn target s ≡ Right f →
      nameInNat f ≡ target
    scopeCheckNatIn-index target s eq = scopeCheckNatInGo-index target 0 s eq

  opaque
    unfolding ScopeThings RScope ScopeCheckThings

    @0 scopeCheckSort-preserves-order :
      ∀ {@0 α : Scope Name} {ord caller} (rα : Singleton α) {s : RawSort} {s' : Sort α} →
      scopeCheckSort rα s ≡ Right s' →
      RawSortCallsRespectOrder ord caller s →
      SortCallsRespectOrder ord caller s'
    @0 scopeCheckTerm-preserves-order :
      ∀ {@0 α : Scope Name} {ord caller} (rα : Singleton α) {u : RawTerm} {t : Term α} →
      scopeCheckTerm rα u ≡ Right t →
      RawCallsRespectOrder ord caller u →
      CallsRespectOrder ord caller t
    @0 scopeCheckType-preserves-order :
      ∀ {@0 α : Scope Name} {ord caller} (rα : Singleton α) {ty : RawType} {a : Type α} →
      scopeCheckType rα ty ≡ Right a →
      RawTypeCallsRespectOrder ord caller ty →
      TypeCallsRespectOrder ord caller a
    @0 scopeCheckTermS-preserves-order :
      ∀ {@0 α : Scope Name} {@0 rβ : RScope Name} {ord caller}
        (rα : Singleton α) (rr : Singleton rβ) {us : List RawTerm} {ts : TermS α rβ} →
      scopeCheckTermS rα rr us ≡ Right ts →
      RawTermSCallsRespectOrder ord caller us →
      TermSCallsRespectOrder ord caller ts
    @0 scopeCheckBranches-preserves-order :
      ∀ {@0 α : Scope Name} {d : NameData} {@0 cs : RScope (NameDataCon d)} {ord caller}
        (rα : Singleton α) (rcs : SC.RList (NameDataCon d) cs) {bs : List RawBranch} {bs' : Branches α d cs} →
      scopeCheckBranches rα d rcs bs ≡ Right bs' →
      RawBranchesCallsRespectOrder ord caller bs →
      BranchesCallsRespectOrder ord caller bs'

    scopeCheckSort-preserves-order rα {RSTyp l} eq (rscroTyp hl) =
      let l' , eqL , eqS = fmap-right-inv eq
      in rew (SortCallsRespectOrder _ _) eqS (scroTyp (scopeCheckTerm-preserves-order rα eqL hl))
    scopeCheckSort-preserves-order rα {RSProp l} eq (rscroProp hl) =
      let l' , eqL , eqS = fmap-right-inv eq
      in rew (SortCallsRespectOrder _ _) eqS (scroProp (scopeCheckTerm-preserves-order rα eqL hl))
    scopeCheckSort-preserves-order rα {RSSSet l} eq (rscroSSet hl) =
      let l' , eqL , eqS = fmap-right-inv eq
      in rew (SortCallsRespectOrder _ _) eqS (scroSSet (scopeCheckTerm-preserves-order rα eqL hl))
    scopeCheckSort-preserves-order _ {RSInf _}     refl rscroInf     = scroInf
    scopeCheckSort-preserves-order _ {RSPropInf _} refl rscroPropInf = scroPropInf
    scopeCheckSort-preserves-order _ {RSSSetInf _} refl rscroSSetInf = scroSSetInf

    scopeCheckType-preserves-order rα {REl s u} eq (rtcroEl hs hu) =
      let f , t , eq1 , eq2 , eq3 = ap-right-inv eq
          s' , eqS , eqF = fmap-right-inv eq1
          res = tcroEl (scopeCheckSort-preserves-order rα eqS hs)
                       (scopeCheckTerm-preserves-order rα eq2 hu)
      in rew (TypeCallsRespectOrder _ _) (trans (cong (λ g → g t) eqF) eq3) res

    scopeCheckTermS-preserves-order _ ([] ⟨ refl ⟩) {[]} refl rtscroNil = tscroNil
    scopeCheckTermS-preserves-order _ ([] ⟨ refl ⟩) {_ ∷ _} () _
    scopeCheckTermS-preserves-order _ ((Erased _ ∷ _) ⟨ refl ⟩) {[]} () _
    scopeCheckTermS-preserves-order rα ((Erased _ ∷ s) ⟨ refl ⟩) {u ∷ us} eq (rtscroCons hu hus) =
      let f , ts , eq1 , eq2 , eq3 = ap-right-inv eq
          t , eqT , eqF = fmap-right-inv eq1
          res = tscroCons (scopeCheckTerm-preserves-order rα eqT hu)
                          (scopeCheckTermS-preserves-order rα (s ⟨ refl ⟩) eq2 hus)
      in rew (TermSCallsRespectOrder _ _) (trans (cong (λ g → g ts) eqF) eq3) res

    scopeCheckBranches-preserves-order _ SC.RLNil {[]} refl rbscroNil = bscroNil
    scopeCheckBranches-preserves-order _ SC.RLNil {_ ∷ _} () _
    scopeCheckBranches-preserves-order _ (SC.RLCons _ _) {[]} () _
    scopeCheckBranches-preserves-order {d = d} rα (SC.RLCons c cs) {RBBranch conNat body ∷ bs} eq (rbscroBranch hb hbs)
      with SC.scopeCheckNatInR conNat (singDataCons d) | eq
    ... | Left _   | ()
    ... | Right c' | eq1 with decNamesInR c c' | eq1
    ... | False ⟨ _ ⟩    | ()
    ... | True  ⟨ refl ⟩ | eqT =
      let b' , eqB , eqRest = bind-right-inv (scopeCheckTerm (singExtScope rα (singDataFieldScope c)) body) eqT
          bs' , eqBs , eqRet = bind-right-inv (scopeCheckBranches rα d cs bs) eqRest
          res = bscroCons (bcroBranch (scopeCheckTerm-preserves-order (singExtScope rα (singDataFieldScope c)) eqB hb))
                          (scopeCheckBranches-preserves-order rα cs eqBs hbs)
      in rew (BranchesCallsRespectOrder _ _) (right-inj eqRet) res
    scopeCheckBranches-preserves-order {d = d} rα (SC.RLCons c cs) {RBAbsurd conNat ∷ bs} eq (rbscroAbsurd hbs)
      with SC.scopeCheckNatInR conNat (singDataCons d) | eq
    ... | Left _   | ()
    ... | Right c' | eq1 with decNamesInR c c' | eq1
    ... | False ⟨ _ ⟩    | ()
    ... | True  ⟨ refl ⟩ | eqT =
      let bs' , eqBs , eqRet = bind-right-inv (scopeCheckBranches rα d cs bs) eqT
          res = bscroCons bcroAbsurd (scopeCheckBranches-preserves-order rα cs eqBs hbs)
      in rew (BranchesCallsRespectOrder _ _) (right-inj eqRet) res

    scopeCheckTerm-preserves-order rα {RVar _} eq rcroVar =
      let v , _ , eqT = fmap-right-inv eq
      in rew (CallsRespectOrder _ _) eqT croVar
    scopeCheckTerm-preserves-order {ord = ord} {caller = caller} _ {RDef g} eq (rcroDef hOrd) =
      let h , eqH , eqT = fmap-right-inv eq
          idxEq : nameInNat h ≡ g
          idxEq = scopeCheckNatIn-index g singDefScope eqH
      in rew (CallsRespectOrder ord caller) eqT
           (croDef (λ _ _ → rew (λ k → (ord k < ord caller) ≡ True) (sym idxEq) hOrd))
    scopeCheckTerm-preserves-order rα {RData dNat ps is} eq (rcroData hp hi) =
      let d , _ , eq1 = bind-right-inv (SC.scopeCheckNatIn dNat singDataScope) eq
          ps' , eqP , eq2 = bind-right-inv (scopeCheckTermS rα (singDataParScope d) ps) eq1
          is' , eqI , eq3 = bind-right-inv (scopeCheckTermS rα (singDataIxScope d) is) eq2
          res = croData (scopeCheckTermS-preserves-order rα (singDataParScope d) eqP hp)
                        (scopeCheckTermS-preserves-order rα (singDataIxScope d) eqI hi)
      in rew (CallsRespectOrder _ _) (right-inj eq3) res
    scopeCheckTerm-preserves-order rα {RRec rNat ps} eq (rcroRec hp) =
      let rn , _ , eq1 = bind-right-inv (SC.scopeCheckNatIn rNat singRecScope) eq
          ps' , eqP , eq2 = bind-right-inv (scopeCheckTermS rα (singRecParScope rn) ps) eq1
      in rew (CallsRespectOrder _ _) (right-inj eq2)
           (croRec (scopeCheckTermS-preserves-order rα (singRecParScope rn) eqP hp))
    scopeCheckTerm-preserves-order rα {RDataCon dNat cNat us} eq (rcroDataCon hu) =
      let d , _ , eq1 = bind-right-inv (SC.scopeCheckNatIn dNat singDataScope) eq
          c , _ , eq2 = bind-right-inv (SC.scopeCheckNatInR cNat (singDataCons d)) eq1
          us' , eqU , eq3 = bind-right-inv (scopeCheckTermS rα (singDataFieldScope c) us) eq2
      in rew (CallsRespectOrder _ _) (right-inj eq3)
           (croDataCon (scopeCheckTermS-preserves-order rα (singDataFieldScope c) eqU hu))
    scopeCheckTerm-preserves-order rα {RRecCon rNat us} eq (rcroRecCon hu) =
      let rn , _ , eq1 = bind-right-inv (SC.scopeCheckNatIn rNat singRecScope) eq
          us' , eqU , eq2 = bind-right-inv (scopeCheckTermS rα (singRecFieldScope rn) us) eq1
      in rew (CallsRespectOrder _ _) (right-inj eq2)
           (croRecCon (scopeCheckTermS-preserves-order rα (singRecFieldScope rn) eqU hu))
    scopeCheckTerm-preserves-order rα {RLam b} eq (rcroLam hb) =
      let b' , eqB , eqT = fmap-right-inv eq
      in rew (CallsRespectOrder _ _) eqT
           (croLam (scopeCheckTerm-preserves-order (singBind rα) eqB hb))
    scopeCheckTerm-preserves-order rα {RApp u v} eq (rcroApp hu hv) =
      let f , v' , eq1 , eq2 , eq3 = ap-right-inv eq
          u' , eqU , eqF = fmap-right-inv eq1
          res = croApp (scopeCheckTerm-preserves-order rα eqU hu)
                       (scopeCheckTerm-preserves-order rα eq2 hv)
      in rew (CallsRespectOrder _ _) (trans (cong (λ g → g v') eqF) eq3) res
    scopeCheckTerm-preserves-order rα {RProj rNat u fNat} eq (rcroProj hu) =
      let rn , _ , eq1 = bind-right-inv (SC.scopeCheckNatIn rNat singRecScope) eq
          f  , _ , eq2 = bind-right-inv (SC.scopeCheckNatInR fNat (singRecFieldScope rn)) eq1
          u' , eqU , eq3 = bind-right-inv (scopeCheckTerm rα u) eq2
      in rew (CallsRespectOrder _ _) (right-inj eq3)
           (croProj (scopeCheckTerm-preserves-order rα eqU hu))
    scopeCheckTerm-preserves-order rα {RCase dNat u bs m} eq (rcroCase hu hbs hm) =
      let d , _ , eq1 = bind-right-inv (SC.scopeCheckNatIn dNat singDataScope) eq
          u' , eqU , eq2 = bind-right-inv (scopeCheckTerm rα u) eq1
          bs' , eqBs , eq3 = bind-right-inv (scopeCheckBranches rα d (allConRun d) bs) eq2
          m' , eqM , eq4 = bind-right-inv (scopeCheckType (singBind (singExtScope rα (singDataIxScope d))) m) eq3
          res = croCase (scopeCheckTerm-preserves-order rα eqU hu)
                        (scopeCheckBranches-preserves-order rα (allConRun d) eqBs hbs)
                        (scopeCheckType-preserves-order (singBind (singExtScope rα (singDataIxScope d))) eqM hm)
      in rew (CallsRespectOrder _ _) (right-inj eq4) res
    scopeCheckTerm-preserves-order rα {RPi _ a b} eq (rcroPi ha hb) =
      let f , b' , eq1 , eq2 , eq3 = ap-right-inv eq
          a' , eqA , eqF = fmap-right-inv eq1
          res = croPi (scopeCheckType-preserves-order rα eqA ha)
                      (scopeCheckType-preserves-order (singBind rα) eq2 hb)
      in rew (CallsRespectOrder _ _) (trans (cong (λ g → g b') eqF) eq3) res
    scopeCheckTerm-preserves-order rα {RSort s} eq (rcroSort hs) =
      let s' , eqS , eqT = fmap-right-inv eq
      in rew (CallsRespectOrder _ _) eqT (croSort (scopeCheckSort-preserves-order rα eqS hs))
    scopeCheckTerm-preserves-order _ {RLevel}    refl rcroLevel  = croLevel
    scopeCheckTerm-preserves-order _ {RLZero}    refl rcroLZero  = croLZero
    scopeCheckTerm-preserves-order rα {RLSuc u}  eq (rcroLSuc hu) =
      let u' , eqU , eqT = fmap-right-inv eq
      in rew (CallsRespectOrder _ _) eqT (croLSuc (scopeCheckTerm-preserves-order rα eqU hu))
    scopeCheckTerm-preserves-order rα {RLMax u v} eq (rcroLMax hu hv) =
      let f , v' , eq1 , eq2 , eq3 = ap-right-inv eq
          u' , eqU , eqF = fmap-right-inv eq1
          res = croLMax (scopeCheckTerm-preserves-order rα eqU hu)
                        (scopeCheckTerm-preserves-order rα eq2 hv)
      in rew (CallsRespectOrder _ _) (trans (cong (λ g → g v') eqF) eq3) res
    scopeCheckTerm-preserves-order _ {RPrimTy _} refl rcroPrimTy = croPrimTy
    scopeCheckTerm-preserves-order _ {RLit _}    refl rcroLit    = croLit
    scopeCheckTerm-preserves-order rα {RLet u v} eq (rcroLet hu hv) =
      let f , v' , eq1 , eq2 , eq3 = ap-right-inv eq
          u' , eqU , eqF = fmap-right-inv eq1
          res = croLet (scopeCheckTerm-preserves-order rα eqU hu)
                       (scopeCheckTerm-preserves-order (singBind rα) eq2 hv)
      in rew (CallsRespectOrder _ _) (trans (cong (λ g → g v') eqF) eq3) res
    scopeCheckTerm-preserves-order rα {RAnn u ty} eq (rcroAnn hu hty) =
      let f , ty' , eq1 , eq2 , eq3 = ap-right-inv eq
          u' , eqU , eqF = fmap-right-inv eq1
          res = croAnn (scopeCheckTerm-preserves-order rα eqU hu)
                       (scopeCheckType-preserves-order rα eq2 hty)
      in rew (CallsRespectOrder _ _) (trans (cong (λ g → g ty') eqF) eq3) res

  -- =========================================================================
  -- 3. `buildDefTab` & `scopeCheckSignature` Inversion!
  -- =========================================================================

  opaque
    unfolding ScopeThings RScope ScopeCheckThings SC.listToScope SC.singListScope SC.lookupList

    @0 buildDefTab-lookup :
      ∀ {@0 α : Scope Name} (s : Singleton α)
        (fn : NameIn α → Either String (Type mempty × SigDefinition))
        {tab : DefTab α} →
      buildDefTab s fn ≡ Right tab →
      ∀ (f : NameIn α) → fn f ≡ Right (lookupDefTab tab f)
    buildDefTab-lookup ([] ⟨ refl ⟩) _ _ (⟨ _ ⟩ (_ ⟨ () ⟩))
    buildDefTab-lookup ((Erased x ∷ s) ⟨ refl ⟩) fn eq (⟨ .x ⟩ (Zero ⟨ IsZero refl ⟩)) =
      let g , rest , eq1 , _ , eq3 = ap-right-inv eq
          e , eqE , eqG = fmap-right-inv eq1
      in trans eqE (cong (λ t → Right (lookupDefTab t (⟨ x ⟩ (Zero ⟨ IsZero refl ⟩))))
                         (trans (cong (λ h → h rest) eqG) eq3))
    buildDefTab-lookup ((Erased x ∷ s) ⟨ refl ⟩) fn eq (⟨ y ⟩ (Suc k ⟨ IsSuc p ⟩)) =
      let g , rest , eq1 , eq2 , eq3 = ap-right-inv eq
          e , _ , eqG = fmap-right-inv {g = DefTabCons} {m = fn (⟨ x ⟩ inHere)} eq1
          ih = buildDefTab-lookup (s ⟨ refl ⟩) (λ where (⟨ z ⟩ q) → fn (⟨ z ⟩ inThere q)) eq2 (⟨ y ⟩ (k ⟨ p ⟩))
      in trans ih (cong (λ t → Right (lookupDefTab t (⟨ y ⟩ (Suc k ⟨ IsSuc p ⟩))))
                        (trans (cong (λ h → h rest) eqG) eq3))

    @0 scopeCheckSignature-defEntry :
      scopeCheckSignature ≡ Right sig →
      ∀ (f : NameIn defScope) →
      scopeCheckDefEntry f ≡ Right (sigDefs sig f)
    scopeCheckSignature-defEntry eqSig f =
      let defTab , eqDef , eq1 = bind-right-inv (buildDefTab singDefScope scopeCheckDefEntry) eqSig
          _      , _     , eq2 = bind-right-inv (buildDataTab singDataScope id scopeCheckDataEntry) eq1
          _      , _     , eq3 = bind-right-inv (buildAllConTab singDataScope id) eq2
          _      , _     , eq4 = bind-right-inv (buildRecTab singRecScope id scopeCheckRecEntry) eq3
          eqSig' = right-inj eq4
      in trans (buildDefTab-lookup singDefScope scopeCheckDefEntry eqDef f)
               (cong (λ s → Right (sigDefs s f)) eqSig')

    @0 rawDefsOrdered-lookup :
      ∀ {ord} (idx : Nat) (ds : List RawDefEntry) →
      RawDefsOrdered ord idx ds →
      ∀ (f : NameIn (SC.listToScope rawDefName ds)) →
      RawSigDefOrdered ord (idx + nameInNat f) (rawDefBody (SC.lookupList ds f))
    rawDefsOrdered-lookup _ [] _ (⟨ _ ⟩ (_ ⟨ () ⟩))
    rawDefsOrdered-lookup idx (MkRawDefEntry _ _ _ _ ∷ _) (rdoCons h _) (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) =
      rew (λ k → RawSigDefOrdered _ k _) (sym (plusZeroR idx)) h
    rawDefsOrdered-lookup {ord = ord} idx (MkRawDefEntry _ _ _ _ ∷ ds) (rdoCons _ rest) (⟨ y ⟩ (Suc k ⟨ IsSuc p ⟩)) =
      rew (λ m → RawSigDefOrdered ord m (rawDefBody (SC.lookupList ds (⟨ y ⟩ (k ⟨ p ⟩)))))
        (sym (plusSucR idx (nameInNat (⟨ y ⟩ (k ⟨ p ⟩)))))
        (rawDefsOrdered-lookup (suc idx) ds rest (⟨ y ⟩ (k ⟨ p ⟩)))

    @0 scopeCheckSignature-acyclic :
      ∀ {ord : RawDefOrder} →
      scopeCheckSignature ≡ Right sig →
      RawAcyclicDefinitions rs ord →
      AcyclicDefinitions ord
    scopeCheckSignature-acyclic {ord = ord} eqSig hAcy f body eqBody =
      let eqEntry = scopeCheckSignature-defEntry eqSig f
          entry   = SC.lookupList (rawDefs rs) f
          _    , _     , eq1 = bind-right-inv (scopeCheckType (sing (Monoid.mempty iMonoidScope)) (rawDefType entry)) eqEntry
          defn , eqDef , eq2 = bind-right-inv (scopeCheckDefBody (rawDefBody entry)) eq1
          eqDefn : defn ≡ FunctionDef body
          eqDefn = trans (cong snd (right-inj eq2)) eqBody
          hRaw   = rawDefsOrdered-lookup 0 (rawDefs rs) hAcy f
      in go (rawDefBody (SC.lookupList (rawDefs rs) f)) hRaw (trans eqDef (cong Right eqDefn))
      where
        @0 go : (sd : RawSigDef) → RawSigDefOrdered ord (nameInNat f) sd →
          scopeCheckDefBody sd ≡ Right (FunctionDef body) →
          CallsRespectOrder ord (nameInNat f) body
        go RAxiomDef        _          ()
        go (RFunctionDef b) (rsdoFun h) eqB =
          let t , eqT , eqF = fmap-right-inv eqB
              eqTB : t ≡ body
              eqTB = cong (λ { (FunctionDef x) → x ; AxiomDef → t }) eqF
          in rew (CallsRespectOrder ord (nameInNat f)) eqTB
               (scopeCheckTerm-preserves-order (sing (Monoid.mempty iMonoidScope)) eqT h)

-- =========================================================================
-- 4. Public Part IV Theorems (`raw-acyclic-to-scoped`, `elaborated-signature-acyclic`)
-- =========================================================================

@0 raw-acyclic-to-scoped :
  ∀ (rs : RawSignature) (ord : RawDefOrder) (sc : RawSignatureScoped rs) →
  RawAcyclicDefinitions rs ord →
  DD.AcyclicDefinitions rs (scopedSigOf sc) ord
raw-acyclic-to-scoped rs ord sc hAcy =
  ScopedBridge.scopeCheckSignature-acyclic rs (scopedSigOf sc) (scopedEqOf sc) hAcy

-- MAIN COMPOSED PART IV THEOREM (Parts II + III + IV):
-- Constructively derives target `DD.AcyclicDefinitions` purely from source
-- `RawAcyclicDefinitions rs ord` + `RawPlansRespectOrder ord 0 ps`!
-- ZERO target-side `sdcAcyc` premise!
@0 elaborated-signature-acyclic :
  ∀ (rs : RawSignature) (ps : List RawAnnotationPlan) (ord : RawDefOrder)
    (sc : RawSignatureScoped rs) (pok : AllL (RawPlanScoped rs 0) ps) →
  RawAcyclicDefinitions rs ord →
  RawPlansRespectOrder ord 0 ps →
  DD.AcyclicDefinitions (applyRawSigPlan ps rs)
    (scopedSigOf (applyRawSigPlan-scoped ps sc pok)) ord
elaborated-signature-acyclic rs ps ord sc pok hAcy hPlans =
  raw-acyclic-to-scoped (applyRawSigPlan ps rs) ord
    (applyRawSigPlan-scoped ps sc pok)
    (raw-acyclicity-preserved {rs = rs} hAcy hPlans)
