{-# OPTIONS --erasure #-}

-- Production correctness for a certified erased table. The structural
-- checker inspects the actual erasure derivations. The second route
-- provides explicit usage evidence for erased applications and types.
-- The optimizer and both lowering stages require neither kind of evidence
-- beyond the observation established at the erasure boundary.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.GlobalScope using (Globals)
open import Agda.Core.Syntax
open import Agda.Core.Syntax.Erased
open import Agda.Core.Syntax.RuntimeIR using (lowerToR; lowerSig)
open import Agda.Core.Syntax.CoreHaskell using (HSig; HExpr; HGlobal; nameInIdx; lowerToH; lowerSigToH)
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.WellFormed using (WfDef; MkWfFunDef; MkWfAxiomDef)
open import Agda.Core.Rules.Erasure
  using ( QtyEnv; QEEmpty; QEExtend; lookupQtyEnv; extendQtyEnvR; extendQtyEnvList
        ; AllAbsurdBranches; AAbsNil; AAbsCons
        ; Erases; ErBoxProp; ErBoxType; ErBoxLevel; ErVar; ErDef; ErDataCon; ErRecCon
        ; ErLam; ErApp; ErApp0; ErProj; ErCase; ErCaseEmpty; ErCaseForced; ErLit; ErLet; ErLet0; ErAnn
        ; ErasesTermS; ErNil; ErCons; ErCons0
        ; ErasesBranch; ErBBranch; ErBAbsurd
        ; ErasesBranches; ErBsNil; ErBsCons
        ; ForcedBranchErased; FBHere; FBSkip
        ; DefErased; DEFun; DEFun0; DEAxiom )
open import Agda.Core.Checkers.OptimizeErased
open import Agda.Core.TCM.TCM using (MkTCEnv; runTCM)
open import Agda.Core.Checkers.TypeCheck using (checkTypeF)
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.ErasureCertificate
open import Agda.Core.Metatheory.ErasureCorrectness using (QDefErased; pureQttSpec)
open import Agda.Core.Metatheory.ErasedCorrectness
  using ( ⊥-elim; EvalE; OptRel; ORDef; OptRelMaybe; ORMNothing; ORMJust; optETerm-rel; optMaybe
        ; lookupESubst-cons-there )
open import Agda.Core.Metatheory.OptimizePassesCorrectness
  using ( _≤ℕ_; z≤n; s≤s
        ; StripRel; SRDef; StripRelMaybe; SRMNothing; SRMJust; stripFieldsE-rel; stripSigMaybe
        ; FieldsSafe; defMaskOf; StripLamSafe
        ; SpecRel; SpDefApp; SpNil; HasMaskLen; HMLNil; SatAt; applyMasksE-rel
        ; SpecRelDef; SpDefNone; SpDefJust; specSigMaybe; specSig; SpecRel-sim )
open import Agda.Core.Metatheory.OptimizerAnalysisCorrectness
  using ( finalizeMask-len; IdxInList; IILZero; IILSuc; MaskBoundBy; mkMaskBoundBy
        ; AccLeq-refl; collectMinAll-SatAt; lookupMaybeNat; lookupMaybeTerm
        ; computeRawMask-StripLamSafe; finalizeMask-StripLamSafe
        ; applyMasksE-preserves-StripLamSafe; applyMasksE-stripLamMask
        ; FieldsLeq-refl; computeTelFieldMask-len
        ; ConMaskCompat; ConMaskCompatList; ConMaskCompatBr; ConMaskCompatBrs
        ; ConMaskCompatBodies; FieldsSafeBodies; collectUsedFieldsAll-FieldsSafe
        ; ConMaskCompatSubst; ConMaskCompat-subst; optETerm-ConMaskCompat; rewriteDefsWithMasks-ConMaskCompat )
open import Agda.Core.Metatheory.TypedErasure
  using ( TErases; TEBoxProp; TEBoxType; TEBoxLevel; TEVar; TEDef; TEDataCon; TERecCon
        ; TELam; TEApp; TEApp0; TEProj; TECase; TECaseEmpty; TECaseForced
        ; TELit; TELet; TELet0; TEAnn; TEConv
        ; TErasesTermS; TENil; TECons; TECons0
        ; TErasesBranch; TEBBranch; TEBAbsurd; TEBAbsurdRed
        ; TErasesBrs; TEBsNil; TEBsCons
        ; TForcedBranch; TFBHere; TFBSkip
        ; TDefErased; TDEFun; TDEFun0; TDEAxiom; TDefErased-to-DefErased )
open import Agda.Core.Metatheory.ObservableCorrectness
  using ( ObsVal; maskObsVal; EvalCObs; EvalEObs
        ; OptRel-preserves-obs; SpecRel-preserves-obs; StripRel-preserves-obs
        )
open import Agda.Core.Metatheory.CoreHaskellCorrectness
  using ( EvalHObs; lowerObs; eTerm-to-core-haskell-preserves-obs )

module Agda.Core.Metatheory.ProductionCorrectness where

module WithRawSig (rs : RawSignature) where
  open SC.Scoped rs
  private
    instance
      @0 ig : Globals
      ig = buildGlobals rs
    open module @0 G = Globals ig

  -------------------------------------------------------------------------------------------------
               {- Part 1: Unconditional Extraction from `WfFullSignature` -}
  -------------------------------------------------------------------------------------------------

  opaque
    unfolding ScopeThings

    @0 lookupWfDefTab : ∀ {@0 sig : Signature} {@0 α : Scope Name} {@0 f : NameIn α → NameIn defScope}
                      → WfDefTab sig α f → (x : NameIn α) → WfDef {{sig = sig}} (f x)
    lookupWfDefTab WDFTNil            (⟨ _ ⟩ (_ ⟨ () ⟩))
    lookupWfDefTab (WDFTCons w _)     (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) = w
    lookupWfDefTab (WDFTCons _ rest)  (⟨ _ ⟩ (Suc n ⟨ IsSuc p ⟩))    = lookupWfDefTab rest (⟨ _ ⟩ (n ⟨ p ⟩))

    -- | Production `checkRawSignature` unconditionally yields `WfDef f` for every definition `f`!
    @0 wfFullSig-defs : ∀ {@0 sig : Signature} → WfFullSignature sig → (f : NameIn defScope) → WfDef {{sig = sig}} f
    wfFullSig-defs (MkWfFullSignature _ _ _ _ _ wDefs _) = lookupWfDefTab wDefs

  -------------------------------------------------------------------------------------------------
        {- Part 2: Unconditional Certification of Pass 1 (`erasedTabToOptList`) -}
  -------------------------------------------------------------------------------------------------

  @0 optMaybeLoc : Maybe (ETerm mempty) → Maybe (ETerm mempty)
  optMaybeLoc Nothing  = Nothing
  optMaybeLoc (Just e) = Just (optETerm e)

  @0 optRelMaybe-optMaybeLoc : (me : Maybe (ETerm mempty)) → OptRelMaybe me (optMaybeLoc me)
  optRelMaybe-optMaybeLoc Nothing  = ORMNothing
  optRelMaybe-optMaybeLoc (Just e) = ORMJust (optETerm-rel e)

  @0 optSpecMaybe : List (List Bool) → List Bool → Maybe (ETerm mempty) → Maybe (ETerm mempty)
  optSpecMaybe _        _ Nothing  = Nothing
  optSpecMaybe allMasks m (Just e) = Just (optETerm (stripLamMask m (applyMasksE allMasks e)))

  @0 optStripMaybe : List (List (List Bool)) → List (List Bool) → Maybe (ETerm mempty) → Maybe (ETerm mempty)
  optStripMaybe _  _  Nothing  = Nothing
  optStripMaybe cm rm (Just e) = Just (optETerm (stripFieldsE cm rm e))

  opaque
    unfolding Scope RScope ScopeThings ScopeCheckThings optMaybe

    @0 lookupOptList-eq-lookupMaybeTerm : (xs : List (Maybe (ETerm mempty))) (i : Index)
                                        → lookupOptList xs i ≡ lookupMaybeTerm xs i
    lookupOptList-eq-lookupMaybeTerm []       _       = refl
    lookupOptList-eq-lookupMaybeTerm (_ ∷ _)  Zero    = refl
    lookupOptList-eq-lookupMaybeTerm (_ ∷ xs) (Suc i) = lookupOptList-eq-lookupMaybeTerm xs i

    @0 lookupOptList-erasedTabToOptList :
        ∀ {@0 sig : Signature} {@0 α : Scope Name} {@0 f : NameIn α → NameIn defScope}
        (et : ErasedDefTab sig α f) (x : NameIn α)
      → lookupOptList (erasedTabToOptList et) (value (proj₂ x)) ≡ optMaybeLoc (lookupErasedTab et x)
    lookupOptList-erasedTabToOptList EDTNil                    (⟨ _ ⟩ (_ ⟨ () ⟩))
    lookupOptList-erasedTabToOptList (EDTCons Nothing  _ _)    (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) = refl
    lookupOptList-erasedTabToOptList (EDTCons (Just _) _ _)    (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) = refl
    lookupOptList-erasedTabToOptList (EDTCons Nothing  _ rest) (⟨ _ ⟩ (Suc n ⟨ IsSuc p ⟩))    =
      lookupOptList-erasedTabToOptList rest (⟨ _ ⟩ (n ⟨ p ⟩))
    lookupOptList-erasedTabToOptList (EDTCons (Just _) _ rest) (⟨ _ ⟩ (Suc n ⟨ IsSuc p ⟩))    =
      lookupOptList-erasedTabToOptList rest (⟨ _ ⟩ (n ⟨ p ⟩))

    -- | Pass 1 (`bodies1 = erasedTabToOptList etab`) unconditionally refines `esig₁` via `OptRelMaybe`!
    @0 pass1-sig-rel :
        ∀ {@0 sig : Signature} (etab : ErasedDefTab sig defScope id) (f : NameIn defScope)
      → OptRelMaybe (lookupErasedTab etab f) (lookupOptList (erasedTabToOptList etab) (value (proj₂ f)))
    pass1-sig-rel etab f =
      transport (λ rhs → OptRelMaybe (lookupErasedTab etab f) rhs) (sym (lookupOptList-erasedTabToOptList etab f))
                (optRelMaybe-optMaybeLoc (lookupErasedTab etab f))

  -------------------------------------------------------------------------------------------------
        {- Part 3: Unconditional Certification of Pass 2 (`computeAllDefMasks` + `rewriteDefsWithMasks`) -}
  -------------------------------------------------------------------------------------------------

  -- | List-length equality witness (for matching `bodies`, `mins`, `singDefScope`).
  data SameLen {A B : Set} : List A → List B → Set where
    SLNil  : SameLen [] []
    SLCons : ∀ {x y xs ys} → SameLen xs ys → SameLen (x ∷ xs) (y ∷ ys)

  opaque
    unfolding Scope RScope ScopeThings ScopeCheckThings optMaybe

    @0 initMinArities-sameLen : (bs : List (Maybe (ETerm mempty))) → SameLen bs (initMinArities bs)
    initMinArities-sameLen []       = SLNil
    initMinArities-sameLen (_ ∷ bs) = SLCons (initMinArities-sameLen bs)

    @0 updateMinArity-sameLen : ∀ {A : Set} (i : Index) (k : Nat) (xs : List A) (acc : List (Maybe Nat))
                              → SameLen xs acc → SameLen xs (updateMinArity i k acc)
    updateMinArity-sameLen _       _ []       []             SLNil         = SLNil
    updateMinArity-sameLen Zero    _ (_ ∷ _)  (Nothing ∷ _)  (SLCons sl)   = SLCons sl
    updateMinArity-sameLen Zero    _ (_ ∷ _)  (Just _  ∷ _)  (SLCons sl)   = SLCons sl
    updateMinArity-sameLen (Suc i) k (_ ∷ xs) (_ ∷ ys)       (SLCons sl)   = SLCons (updateMinArity-sameLen i k xs ys sl)

    @0 collectMinE-sameLen         : ∀ {A : Set} {@0 α : Scope Name} (xs : List A) acc (e : ETerm α) → SameLen xs acc → SameLen xs (collectMinE acc e)
    @0 collectMinApp-sameLen       : ∀ {A : Set} {@0 α : Scope Name} (xs : List A) acc (e : ETerm α) n → SameLen xs acc → SameLen xs (collectMinApp acc e n)
    @0 collectMinEList-sameLen     : ∀ {A : Set} {@0 α : Scope Name} (xs : List A) acc (es : List (ETerm α)) → SameLen xs acc → SameLen xs (collectMinEList acc es)
    @0 collectMinEBranch-sameLen   : ∀ {A : Set} {@0 α : Scope Name} {@0 d : NameData} {@0 c : NameDataCon d} (xs : List A) acc (b : EBranch α {d = d} c) → SameLen xs acc → SameLen xs (collectMinEBranch acc b)
    @0 collectMinEBranches-sameLen : ∀ {A : Set} {@0 α : Scope Name} {@0 d : NameData} {@0 cs : RScope (NameDataCon d)} (xs : List A) acc (bs : EBranches α d cs) → SameLen xs acc → SameLen xs (collectMinEBranches acc bs)

    collectMinApp-sameLen xs acc (EApp u v) n sl = collectMinApp-sameLen xs (collectMinE acc v) u (1 + n) (collectMinE-sameLen xs acc v sl)
    collectMinApp-sameLen xs acc (EDef f)   n sl = updateMinArity-sameLen (value (proj₂ f)) n xs acc sl
    collectMinApp-sameLen _  _   EBox       _ sl = sl
    collectMinApp-sameLen _  _   (EVar _)   _ sl = sl
    collectMinApp-sameLen xs acc (ECon _ _ us)  _ sl = collectMinEList-sameLen xs acc us sl
    collectMinApp-sameLen xs acc (ERecCon _ us) _ sl = collectMinEList-sameLen xs acc us sl
    collectMinApp-sameLen xs acc (ELam _ b)     _ sl = collectMinE-sameLen xs acc b sl
    collectMinApp-sameLen xs acc (EProj _ u _)  _ sl = collectMinE-sameLen xs acc u sl
    collectMinApp-sameLen xs acc (ECase _ u bs) _ sl = collectMinEBranches-sameLen xs (collectMinE acc u) bs (collectMinE-sameLen xs acc u sl)
    collectMinApp-sameLen _  _   (ELit _)       _ sl = sl
    collectMinApp-sameLen xs acc (ELet _ u v)   _ sl = collectMinE-sameLen xs (collectMinE acc u) v (collectMinE-sameLen xs acc u sl)

    collectMinE-sameLen _  _   EBox           sl = sl
    collectMinE-sameLen _  _   (EVar _)       sl = sl
    collectMinE-sameLen xs acc (EDef f)       sl = updateMinArity-sameLen (value (proj₂ f)) 0 xs acc sl
    collectMinE-sameLen xs acc (ECon _ _ us)  sl = collectMinEList-sameLen xs acc us sl
    collectMinE-sameLen xs acc (ERecCon _ us) sl = collectMinEList-sameLen xs acc us sl
    collectMinE-sameLen xs acc (ELam _ b)     sl = collectMinE-sameLen xs acc b sl
    collectMinE-sameLen xs acc (EApp u v)     sl = collectMinApp-sameLen xs (collectMinE acc v) u 1 (collectMinE-sameLen xs acc v sl)
    collectMinE-sameLen xs acc (EProj _ u _)  sl = collectMinE-sameLen xs acc u sl
    collectMinE-sameLen xs acc (ECase _ u bs) sl = collectMinEBranches-sameLen xs (collectMinE acc u) bs (collectMinE-sameLen xs acc u sl)
    collectMinE-sameLen _  _   (ELit _)       sl = sl
    collectMinE-sameLen xs acc (ELet _ u v)   sl = collectMinE-sameLen xs (collectMinE acc u) v (collectMinE-sameLen xs acc u sl)

    collectMinEList-sameLen _  _   []       sl = sl
    collectMinEList-sameLen xs acc (u ∷ us) sl = collectMinEList-sameLen xs (collectMinE acc u) us (collectMinE-sameLen xs acc u sl)

    collectMinEBranch-sameLen xs acc (EBBranch _ _ b) sl = collectMinE-sameLen xs acc b sl
    collectMinEBranch-sameLen _  _   (EBAbsurd _ _)   sl = sl

    collectMinEBranches-sameLen _  _   EBsNil         sl = sl
    collectMinEBranches-sameLen xs acc (EBsCons b bs) sl = collectMinEBranches-sameLen xs (collectMinEBranch acc b) bs (collectMinEBranch-sameLen xs acc b sl)

    @0 collectMinAll-sameLen : ∀ {A : Set} (xs : List A) acc bs → SameLen xs acc → SameLen xs (collectMinAll acc bs)
    collectMinAll-sameLen _  _   []             sl = sl
    collectMinAll-sameLen xs acc (Nothing ∷ bs) sl = collectMinAll-sameLen xs acc bs sl
    collectMinAll-sameLen xs acc (Just e  ∷ bs) sl = collectMinAll-sameLen xs (collectMinE acc e) bs (collectMinE-sameLen xs acc e sl)

    @0 initMinArities-inList :
        ∀ {@0 sig : Signature} {@0 α : Scope Name} {@0 f : NameIn α → NameIn defScope}
        (et : ErasedDefTab sig α f) (x : NameIn α)
      → IdxInList (value (proj₂ x)) (initMinArities (erasedTabToOptList et))
    initMinArities-inList EDTNil                    (⟨ _ ⟩ (_ ⟨ () ⟩))
    initMinArities-inList (EDTCons Nothing  _ _)    (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) = IILZero
    initMinArities-inList (EDTCons (Just _) _ _)    (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) = IILZero
    initMinArities-inList (EDTCons Nothing  _ rest) (⟨ _ ⟩ (Suc n ⟨ IsSuc p ⟩))    = IILSuc (initMinArities-inList rest (⟨ _ ⟩ (n ⟨ p ⟩)))
    initMinArities-inList (EDTCons (Just _) _ rest) (⟨ _ ⟩ (Suc n ⟨ IsSuc p ⟩))    = IILSuc (initMinArities-inList rest (⟨ _ ⟩ (n ⟨ p ⟩)))

    @0 ScopeSameLen : ∀ {A : Set} {@0 α : Scope Name} → Singleton α → List A → Set
    ScopeSameLen ([] ⟨ refl ⟩)             []       = ⊤
    ScopeSameLen ((Erased _ ∷ s) ⟨ refl ⟩) (_ ∷ ys) = ScopeSameLen (s ⟨ refl ⟩) ys
    ScopeSameLen ([] ⟨ refl ⟩)             (_ ∷ _)  = ⊥
    ScopeSameLen ((Erased _ ∷ _) ⟨ refl ⟩) []       = ⊥

    @0 erasedTab-sameLen :
        ∀ {@0 sig : Signature} {@0 α : Scope Name} {@0 f : NameIn α → NameIn defScope}
        (s : Singleton α) (et : ErasedDefTab sig α f)
      → ScopeSameLen s (erasedTabToOptList et)
    erasedTab-sameLen ([] ⟨ refl ⟩)             EDTNil                   = tt
    erasedTab-sameLen ((Erased _ ∷ s) ⟨ refl ⟩) (EDTCons Nothing  _ rest) = erasedTab-sameLen (s ⟨ refl ⟩) rest
    erasedTab-sameLen ((Erased _ ∷ s) ⟨ refl ⟩) (EDTCons (Just _) _ rest) = erasedTab-sameLen (s ⟨ refl ⟩) rest

    -- | Theorem 3.1: `computeAllDefMasks` unconditionally satisfies `MaskBoundBy masks mins`!
    @0 computeAllDefMasks-bound :
        (sig : Signature) (fl : Fuel) {@0 α : Scope Name} (s : Singleton α)
        (f : NameIn α → NameIn defScope)
        (bodies : List (Maybe (ETerm mempty))) (mins : List (Maybe Nat))
      → ScopeSameLen s bodies → SameLen bodies mins
      → MaskBoundBy (computeAllDefMasks sig fl s f bodies mins) mins
    computeAllDefMasks-bound sig fl s f bodies mins sl1 sl2 = mkMaskBoundBy (go s f bodies mins sl1 sl2)
      where
        @0 go : ∀ {@0 α'} (s' : Singleton α') (f' : NameIn α' → NameIn defScope)
                (bs : List (Maybe (ETerm []))) (ms : List (Maybe Nat))
              → ScopeSameLen s' bs → SameLen bs ms
              → ∀ (i : Index) (n : Nat) → lookupMaybeNat i ms ≡ Just n
              → Agda.Core.Metatheory.OptimizePassesCorrectness.listLenNat (lookupMask i (computeAllDefMasks sig fl s' f' bs ms)) ≤ℕ n
        go ([] ⟨ refl ⟩) _ [] [] _ SLNil _ _ ()
        go ((Erased _ ∷ s') ⟨ refl ⟩) f' (Nothing ∷ bs) (_ ∷ ms) sl1' (SLCons sl2') Zero    _ eq = z≤n
        go ((Erased _ ∷ s') ⟨ refl ⟩) f' (Nothing ∷ bs) (_ ∷ ms) sl1' (SLCons sl2') (Suc i) n eq =
          go (s' ⟨ refl ⟩) (λ y → f' (⟨ proj₁ y ⟩ inThere (proj₂ y))) bs ms sl1' sl2' i n eq
        go ((Erased x ∷ s') ⟨ refl ⟩) f' (Just e ∷ bs) (Nothing ∷ _) _ (SLCons _) Zero _ ()
        go ((Erased x ∷ s') ⟨ refl ⟩) f' (Just e ∷ bs) (Just m ∷ _) _ (SLCons _) Zero n eq with just-inj eq
          where
            @0 just-inj : ∀ {A : Set} {a b : A} → Just a ≡ Just b → a ≡ b
            just-inj refl = refl
        ... | refl = finalizeMask-len n (computeRawMask {{sig = sig}} (sig ⟨ refl ⟩) {{fl = fl}} CtxEmpty (fst (sigDefs sig (f' (⟨ x ⟩ inHere)))) e)
        go ((Erased _ ∷ s') ⟨ refl ⟩) f' (Just _ ∷ bs) (_ ∷ ms) sl1' (SLCons sl2') (Suc i) n eq =
          go (s' ⟨ refl ⟩) (λ y → f' (⟨ proj₁ y ⟩ inThere (proj₂ y))) bs ms sl1' sl2' i n eq

    -- | Theorem 3.2: `computeAllDefMasks` unconditionally produces `[]` for `Nothing` bodies
    --   and a `StripLamSafe` mask for every `Just e` body!
    @0 computeAllDefMasks-none :
        (sig : Signature) (fl : Fuel) {@0 α : Scope Name} (s : Singleton α)
        (f : NameIn α → NameIn defScope)
        (bodies : List (Maybe (ETerm mempty))) (mins : List (Maybe Nat))
      → ScopeSameLen s bodies → SameLen bodies mins
      → ∀ (i : Index) → lookupOptList bodies i ≡ Nothing
      → lookupMask i (computeAllDefMasks sig fl s f bodies mins) ≡ []
    computeAllDefMasks-none _ _ ([] ⟨ refl ⟩) _ [] [] _ SLNil _ _ = refl
    computeAllDefMasks-none _ _ ((Erased _ ∷ _) ⟨ refl ⟩) _ (Nothing ∷ _) (_ ∷ _) _ (SLCons _) Zero _ = refl
    computeAllDefMasks-none sig fl ((Erased _ ∷ s) ⟨ refl ⟩) f (Nothing ∷ bs) (_ ∷ ms) sl1 (SLCons sl2) (Suc i) eq =
      computeAllDefMasks-none sig fl (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y))) bs ms sl1 sl2 i eq
    computeAllDefMasks-none _ _ ((Erased _ ∷ _) ⟨ refl ⟩) _ (Just _ ∷ _) (_ ∷ _) _ (SLCons _) Zero ()
    computeAllDefMasks-none sig fl ((Erased _ ∷ s) ⟨ refl ⟩) f (Just _ ∷ bs) (_ ∷ ms) sl1 (SLCons sl2) (Suc i) eq =
      computeAllDefMasks-none sig fl (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y))) bs ms sl1 sl2 i eq

    @0 computeAllDefMasks-sls :
        (sig : Signature) (fl : Fuel) {@0 α : Scope Name} (s : Singleton α)
        (f : NameIn α → NameIn defScope)
        (bodies : List (Maybe (ETerm mempty))) (mins : List (Maybe Nat))
      → ScopeSameLen s bodies → SameLen bodies mins
      → ∀ (i : Index) {e : ETerm mempty} → lookupOptList bodies i ≡ Just e
      → StripLamSafe (lookupMask i (computeAllDefMasks sig fl s f bodies mins)) e
    computeAllDefMasks-sls _ _ ([] ⟨ refl ⟩) _ [] [] _ SLNil _ ()
    computeAllDefMasks-sls _ _ ((Erased _ ∷ _) ⟨ refl ⟩) _ (Nothing ∷ _) (_ ∷ _) _ (SLCons _) Zero ()
    computeAllDefMasks-sls sig fl ((Erased _ ∷ s) ⟨ refl ⟩) f (Nothing ∷ bs) (_ ∷ ms) sl1 (SLCons sl2) (Suc i) eq =
      computeAllDefMasks-sls sig fl (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y))) bs ms sl1 sl2 i eq
    computeAllDefMasks-sls sig fl ((Erased x ∷ _) ⟨ refl ⟩) f (Just e ∷ _) (m ∷ _) _ (SLCons _) Zero refl =
      finalizeMask-StripLamSafe m _ (computeRawMask-StripLamSafe {{sig = sig}} (sig ⟨ refl ⟩) {{fl = fl}} CtxEmpty (fst (sigDefs sig (f (⟨ x ⟩ inHere)))) e)
    computeAllDefMasks-sls sig fl ((Erased _ ∷ s) ⟨ refl ⟩) f (Just _ ∷ bs) (_ ∷ ms) sl1 (SLCons sl2) (Suc i) eq =
      computeAllDefMasks-sls sig fl (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y))) bs ms sl1 sl2 i eq

    -- | Theorem 3.3: `rewriteDefsWithMasks allMasks ms bodies` equals `optSpecMaybe`!
    --   (Bridges production `rewriteDefsWithMasks` directly to `SpecRel` followed by `OptRel`!)
    @0 lookupOptList-rewriteDefs :
        (allMasks ms : List (List Bool)) (bodies : List (Maybe (ETerm mempty))) (i : Index)
      → (∀ {e} → lookupOptList bodies i ≡ Just e → StripLamSafe (lookupMask i ms) e)
      → lookupOptList (rewriteDefsWithMasks allMasks ms bodies) i
        ≡ optSpecMaybe allMasks (lookupMask i ms) (lookupOptList bodies i)
    lookupOptList-rewriteDefs _ _ [] _ _ = refl
    lookupOptList-rewriteDefs _ [] (Nothing ∷ _) Zero _ = refl
    lookupOptList-rewriteDefs allMasks [] (Nothing ∷ bs) (Suc i) hsl = lookupOptList-rewriteDefs allMasks [] bs i hsl
    lookupOptList-rewriteDefs _ [] (Just _ ∷ _) Zero _ = refl
    lookupOptList-rewriteDefs allMasks [] (Just _ ∷ bs) (Suc i) hsl = lookupOptList-rewriteDefs allMasks [] bs i hsl
    lookupOptList-rewriteDefs _ (_ ∷ _) (Nothing ∷ _) Zero _ = refl
    lookupOptList-rewriteDefs allMasks (_ ∷ ms) (Nothing ∷ bs) (Suc i) hsl = lookupOptList-rewriteDefs allMasks ms bs i hsl
    lookupOptList-rewriteDefs allMasks (m ∷ _) (Just e ∷ _) Zero hsl =
      cong (λ t → Just (optETerm t)) (applyMasksE-stripLamMask allMasks m e (hsl refl))
    lookupOptList-rewriteDefs allMasks (_ ∷ ms) (Just _ ∷ bs) (Suc i) hsl = lookupOptList-rewriteDefs allMasks ms bs i hsl

    -- | Pass 2A + Pass 2B UNCONDITIONAL Certification for `optimizeErasedSignature`!
    @0 pass2A-sig-rel :
        (sig : Signature) (fl : Fuel) (etab : ErasedDefTab sig defScope id)
      → let bodies1 = erasedTabToOptList etab
            mins    = collectMinAll (initMinArities bodies1) bodies1
            masks   = computeAllDefMasks sig fl singDefScope id bodies1 mins
            esig₂   = λ g → lookupOptList bodies1 (value (proj₂ g))
        in (f : NameIn defScope) → SpecRelDef masks f (esig₂ f) (specSig masks esig₂ f)
    pass2A-sig-rel sig fl etab f =
      let bodies1 = erasedTabToOptList etab
          mins    = collectMinAll (initMinArities bodies1) bodies1
          masks   = computeAllDefMasks sig fl singDefScope id bodies1 mins
          sl1     = erasedTab-sameLen singDefScope etab
          sl2     = collectMinAll-sameLen bodies1 (initMinArities bodies1) bodies1 (initMinArities-sameLen bodies1)
          mb      = computeAllDefMasks-bound sig fl singDefScope id bodies1 mins sl1 sl2
          inB     = initMinArities-inList etab
      in go (lookupOptList bodies1 (value (proj₂ f))) refl sl1 sl2 mb inB
      where
        @0 go : (m : Maybe (ETerm []))
              → lookupOptList (erasedTabToOptList etab) (value (proj₂ f)) ≡ m
              → ScopeSameLen singDefScope (erasedTabToOptList etab)
              → SameLen (erasedTabToOptList etab) (collectMinAll (initMinArities (erasedTabToOptList etab)) (erasedTabToOptList etab))
              → MaskBoundBy (computeAllDefMasks sig fl singDefScope id (erasedTabToOptList etab) (collectMinAll (initMinArities (erasedTabToOptList etab)) (erasedTabToOptList etab)))
                            (collectMinAll (initMinArities (erasedTabToOptList etab)) (erasedTabToOptList etab))
              → ((g : NameIn defScope) → IdxInList (value (proj₂ g)) (initMinArities (erasedTabToOptList etab)))
              → SpecRelDef (computeAllDefMasks sig fl singDefScope id (erasedTabToOptList etab) (collectMinAll (initMinArities (erasedTabToOptList etab)) (erasedTabToOptList etab)))
                           f m (specSigMaybe (computeAllDefMasks sig fl singDefScope id (erasedTabToOptList etab) (collectMinAll (initMinArities (erasedTabToOptList etab)) (erasedTabToOptList etab))) f m)
        go Nothing  eq sl1 sl2 _  _   =
          SpDefNone (computeAllDefMasks-none sig fl singDefScope id _ _ sl1 sl2 (value (proj₂ f)) eq)
        go (Just e) eq sl1 sl2 mb inB =
          let eqM = trans (sym (lookupOptList-eq-lookupMaybeTerm (erasedTabToOptList etab) (value (proj₂ f)))) eq
              sat = collectMinAll-SatAt (initMinArities (erasedTabToOptList etab)) (erasedTabToOptList etab) inB AccLeq-refl mb (value (proj₂ f)) eqM
              sls = computeAllDefMasks-sls sig fl singDefScope id _ _ sl1 sl2 (value (proj₂ f)) eq
          in SpDefJust (applyMasksE-preserves-StripLamSafe _ _ sls) (applyMasksE-rel sat)

    @0 pass2B-sig-rel :
        (sig : Signature) (fl : Fuel) (etab : ErasedDefTab sig defScope id)
      → let bodies1 = erasedTabToOptList etab
            mins    = collectMinAll (initMinArities bodies1) bodies1
            masks   = computeAllDefMasks sig fl singDefScope id bodies1 mins
            bodies2 = rewriteDefsWithMasks masks masks bodies1
            esig₂   = λ g → lookupOptList bodies1 (value (proj₂ g))
        in (f : NameIn defScope) → OptRelMaybe (specSig masks esig₂ f) (lookupOptList bodies2 (value (proj₂ f)))
    pass2B-sig-rel sig fl etab f =
      let bodies1 = erasedTabToOptList etab
          mins    = collectMinAll (initMinArities bodies1) bodies1
          masks   = computeAllDefMasks sig fl singDefScope id bodies1 mins
          sl1     = erasedTab-sameLen singDefScope etab
          sl2     = collectMinAll-sameLen bodies1 (initMinArities bodies1) bodies1 (initMinArities-sameLen bodies1)
          eqRw    = lookupOptList-rewriteDefs masks masks bodies1 (value (proj₂ f))
                      (λ eq → computeAllDefMasks-sls sig fl singDefScope id bodies1 mins sl1 sl2 (value (proj₂ f)) eq)
      in go masks (lookupOptList bodies1 (value (proj₂ f))) refl eqRw
      where
        @0 go : (allMasks : List (List Bool)) {rhs : Maybe (ETerm [])} (m : Maybe (ETerm []))
              → lookupOptList (erasedTabToOptList etab) (value (proj₂ f)) ≡ m
              → rhs ≡ optSpecMaybe allMasks (lookupMask (value (proj₂ f)) allMasks) (lookupOptList (erasedTabToOptList etab) (value (proj₂ f)))
              → OptRelMaybe (specSigMaybe allMasks f m) rhs
        go allMasks Nothing  eq eqRw =
          transport (OptRelMaybe Nothing) (sym (trans eqRw (cong (optSpecMaybe allMasks (lookupMask (value (proj₂ f)) allMasks)) eq))) ORMNothing
        go allMasks (Just e) eq eqRw =
          transport (OptRelMaybe (Just (stripLamMask (defMaskOf allMasks f) (applyMasksE allMasks e))))
                    (sym (trans eqRw (cong (optSpecMaybe allMasks (lookupMask (value (proj₂ f)) allMasks)) eq)))
                    (ORMJust (optETerm-rel (stripLamMask (defMaskOf allMasks f) (applyMasksE allMasks e))))

  -------------------------------------------------------------------------------------------------
        {- Part 4: Unconditional Certification of Pass 3 (`stripFieldsDefs`) -}
  -------------------------------------------------------------------------------------------------

  opaque
    unfolding ScopeThings RScope ScopeCheckThings FieldsSafeBodies

    @0 lookupOptList-stripFieldsDefs :
        (cm : List (List (List Bool))) (rm : List (List Bool)) (bs : List (Maybe (ETerm mempty))) (i : Index)
      → lookupOptList (stripFieldsDefs cm rm bs) i ≡ optStripMaybe cm rm (lookupOptList bs i)
    lookupOptList-stripFieldsDefs _  _  []             _       = refl
    lookupOptList-stripFieldsDefs _  _  (Nothing ∷ _)  Zero    = refl
    lookupOptList-stripFieldsDefs cm rm (Nothing ∷ bs) (Suc i) = lookupOptList-stripFieldsDefs cm rm bs i
    lookupOptList-stripFieldsDefs _  _  (Just _  ∷ _)  Zero    = refl
    lookupOptList-stripFieldsDefs cm rm (Just _  ∷ bs) (Suc i) = lookupOptList-stripFieldsDefs cm rm bs i

    @0 fieldsSafeBodies-lookup :
        ∀ {cm rm} (bs : List (Maybe (ETerm mempty)))
      → FieldsSafeBodies cm rm bs
      → ∀ (i : Index) {e : ETerm mempty} → lookupOptList bs i ≡ Just e → FieldsSafe cm rm e
    fieldsSafeBodies-lookup []             _         _       ()
    fieldsSafeBodies-lookup (Nothing ∷ _)  _         Zero    ()
    fieldsSafeBodies-lookup (Nothing ∷ bs) fs        (Suc i) eq = fieldsSafeBodies-lookup bs fs i eq
    fieldsSafeBodies-lookup (Just _  ∷ _)  (fe , _)  Zero    refl = fe
    fieldsSafeBodies-lookup (Just _  ∷ bs) (_ , fs)  (Suc i) eq = fieldsSafeBodies-lookup bs fs i eq

    -- | Unconditional constructor-mask length theorem for `computeAllConMasks`:
    --   for EVERY datatype `d`, constructor `c`, and branch field scope `r : Singleton (dataFieldScope c)`,
    --   the initial constructor mask produced by `computeAllConMasks` has exact length `rScopeLenIdx r`!
    @0 lookupMask-computeDataConMasks :
        (sig : Signature) (fl : Fuel) (d : NameData) {@0 rα : RScope Name} (s : Singleton rα)
        (f : NameInR rα → NameDataCon d) (y : NameInR rα) (r : Singleton (dataFieldScope (f y)))
      → listLenIdx (lookupMask (value (proj₂ y)) (computeDataConMasks sig fl d s f)) ≡ rScopeLenIdx r
    lookupMask-computeDataConMasks _ _ _ ([] ⟨ refl ⟩) _ (⟨ _ ⟩ (_ ⟨ () ⟩)) _
    lookupMask-computeDataConMasks sig fl d ((Erased _ ∷ _) ⟨ refl ⟩) f (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) r =
      computeTelFieldMask-len sig fl (addContextTel CtxEmpty (dataParTel (sigData sig d)))
                              (conIndTel (sigCons sig d (f (⟨ _ ⟩ inRHere)))) r
    lookupMask-computeDataConMasks sig fl d ((Erased _ ∷ s) ⟨ refl ⟩) f (⟨ _ ⟩ (Suc n ⟨ IsSucR p ⟩)) r =
      lookupMask-computeDataConMasks sig fl d (s ⟨ refl ⟩) (λ z → f (⟨ proj₁ z ⟩ inRThere (proj₂ z))) (⟨ _ ⟩ (n ⟨ p ⟩)) r

    @0 lookupConMask-computeAllConMasks-go :
        (sig : Signature) (fl : Fuel) {@0 α : Scope Name} (s : Singleton α)
        (f : NameIn α → NameData) (x : NameIn α)
        (c : NameDataCon (f x)) (r : Singleton (dataFieldScope c))
      → listLenIdx (lookupConMask (value (proj₂ x)) (value (proj₂ c)) (computeAllConMasks sig fl s f)) ≡ rScopeLenIdx r
    lookupConMask-computeAllConMasks-go _ _ ([] ⟨ refl ⟩) _ (⟨ _ ⟩ (_ ⟨ () ⟩)) _ _
    lookupConMask-computeAllConMasks-go sig fl ((Erased _ ∷ _) ⟨ refl ⟩) f (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) c r =
      lookupMask-computeDataConMasks sig fl (f (⟨ _ ⟩ inHere)) (singDataCons (f (⟨ _ ⟩ inHere))) id c r
    lookupConMask-computeAllConMasks-go sig fl ((Erased _ ∷ s) ⟨ refl ⟩) f (⟨ _ ⟩ (Suc n ⟨ IsSuc p ⟩)) c r =
      lookupConMask-computeAllConMasks-go sig fl (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y))) (⟨ _ ⟩ (n ⟨ p ⟩)) c r

    @0 ConMaskCompatSubst-extBoxes :
        ∀ {cm} {@0 α β : Scope Name} {@0 rβ : RScope Name} (r : Singleton rβ) {σ : ESubst α β}
      → ConMaskCompatSubst cm σ → ConMaskCompatSubst cm (extESubstBoxes r σ)
    ConMaskCompatSubst-extBoxes ([] ⟨ refl ⟩)             h = h
    ConMaskCompatSubst-extBoxes {cm = cm} ((Erased _ ∷ s) ⟨ refl ⟩) {σ = σ} h =
      ConMaskCompatSubst-extBoxes (s ⟨ refl ⟩) λ where
        _ (Zero ⟨ IsZero refl ⟩) → tt
        w (Suc n ⟨ IsSuc p ⟩)    →
          transport (ConMaskCompat cm) (sym (lookupESubst-cons-there σ EBox w (n ⟨ p ⟩))) (h w (n ⟨ p ⟩))

    @0 ConMaskCompat-substEBoxes :
        ∀ {cm} {@0 α : Scope Name} {@0 rβ : RScope Name} (r : Singleton rβ) (e : ETerm (α ◂▸ rβ))
      → ConMaskCompat cm e → ConMaskCompat cm (substEBoxes r e)
    ConMaskCompat-substEBoxes r e he =
      ConMaskCompat-subst (ConMaskCompatSubst-extBoxes r (λ _ _ → tt)) e he

    @0 Erases-ConMaskCompat :
        (sig : Signature) (fl : Fuel) → ∀ {@0 α : Scope Name} {@0 Γ qenv u e}
      → Erases {{sig = sig}} {α = α} Γ qenv u e
      → ConMaskCompat (computeAllConMasks sig fl singDataScope id) e
    @0 ErasesTermS-ConMaskCompat :
        (sig : Signature) (fl : Fuel) → ∀ {@0 α : Scope Name} {@0 rβ : RScope Name} {@0 Γ qenv qs us es}
      → ErasesTermS {{sig = sig}} {α = α} Γ qenv {rβ = rβ} qs us es
      → ConMaskCompatList (computeAllConMasks sig fl singDataScope id) es
    @0 ErasesBranch-ConMaskCompat :
        (sig : Signature) (fl : Fuel) → ∀ {@0 α : Scope Name} {@0 d : NameData} {@0 c : NameDataCon d} {@0 Γ qenv dt ps b eb}
      → ErasesBranch {{sig = sig}} {α = α} Γ qenv {d = d} dt ps {c = c} b eb
      → ConMaskCompatBr (computeAllConMasks sig fl singDataScope id) eb
    @0 ErasesBranches-ConMaskCompat :
        (sig : Signature) (fl : Fuel) → ∀ {@0 α : Scope Name} {@0 d : NameData} {@0 cs : RScope (NameDataCon d)} {@0 Γ qenv dt ps bs ebs}
      → ErasesBranches {{sig = sig}} {α = α} Γ qenv {d = d} dt ps {cs = cs} bs ebs
      → ConMaskCompatBrs (computeAllConMasks sig fl singDataScope id) ebs
    @0 ForcedBranchErased-ConMaskCompat :
        (sig : Signature) (fl : Fuel) → ∀ {@0 α : Scope Name} {@0 d : NameData} {@0 cs : RScope (NameDataCon d)} {@0 Γ qenv dt ps bs e}
      → ForcedBranchErased {{sig = sig}} {α = α} Γ qenv {d = d} dt ps {cs = cs} bs e
      → ConMaskCompat (computeAllConMasks sig fl singDataScope id) e

    Erases-ConMaskCompat _   _  (ErBoxProp _ _)      = tt
    Erases-ConMaskCompat _   _  (ErBoxType _ _)      = tt
    Erases-ConMaskCompat _   _  (ErBoxLevel _ _)     = tt
    Erases-ConMaskCompat _   _  (ErVar _ _)          = tt
    Erases-ConMaskCompat _   _  (ErDef _ _)          = tt
    Erases-ConMaskCompat sig fl (ErDataCon _ _ hus)  = ErasesTermS-ConMaskCompat sig fl hus
    Erases-ConMaskCompat sig fl (ErRecCon _ hus)     = ErasesTermS-ConMaskCompat sig fl hus
    Erases-ConMaskCompat sig fl (ErLam _ hb)         = Erases-ConMaskCompat sig fl hb
    Erases-ConMaskCompat sig fl (ErApp hu hv)        = Erases-ConMaskCompat sig fl hu , Erases-ConMaskCompat sig fl hv
    Erases-ConMaskCompat sig fl (ErApp0 _ _ hu)      = Erases-ConMaskCompat sig fl hu , tt
    Erases-ConMaskCompat sig fl (ErProj _ _ hu)      = Erases-ConMaskCompat sig fl hu
    Erases-ConMaskCompat sig fl (ErCase _ hu hbs)    = Erases-ConMaskCompat sig fl hu , ErasesBranches-ConMaskCompat sig fl hbs
    Erases-ConMaskCompat _   _  (ErCaseEmpty _ _)    = tt
    Erases-ConMaskCompat sig fl (ErCaseForced _ hfb) = ForcedBranchErased-ConMaskCompat sig fl hfb
    Erases-ConMaskCompat _   _  (ErLit _)            = tt
    Erases-ConMaskCompat sig fl (ErLet hu hv)        = Erases-ConMaskCompat sig fl hu , Erases-ConMaskCompat sig fl hv
    Erases-ConMaskCompat sig fl (ErLet0 hv)          = tt , Erases-ConMaskCompat sig fl hv
    Erases-ConMaskCompat sig fl (ErAnn hu)           = Erases-ConMaskCompat sig fl hu

    ErasesTermS-ConMaskCompat _   _  ErNil         = tt
    ErasesTermS-ConMaskCompat sig fl (ErCons h hs) = Erases-ConMaskCompat sig fl h , ErasesTermS-ConMaskCompat sig fl hs
    ErasesTermS-ConMaskCompat sig fl (ErCons0 hs)  = tt , ErasesTermS-ConMaskCompat sig fl hs

    ErasesBranch-ConMaskCompat sig fl {d = d} (ErBBranch c rF hb) =
      Right (lookupConMask-computeAllConMasks-go sig fl singDataScope id d c rF)
      , Erases-ConMaskCompat sig fl hb
    ErasesBranch-ConMaskCompat _   _  (ErBAbsurd _ _) = tt

    ErasesBranches-ConMaskCompat _   _  ErBsNil         = tt
    ErasesBranches-ConMaskCompat sig fl (ErBsCons b bs) = ErasesBranch-ConMaskCompat sig fl b , ErasesBranches-ConMaskCompat sig fl bs

    ForcedBranchErased-ConMaskCompat sig fl (FBHere _ rF {erhs = erhs} hb _) =
      ConMaskCompat-substEBoxes {cm = computeAllConMasks sig fl singDataScope id} rF erhs (Erases-ConMaskCompat sig fl hb)
    ForcedBranchErased-ConMaskCompat sig fl (FBSkip _ _ h) =
      ForcedBranchErased-ConMaskCompat sig fl h

    @0 DefErased-ConMaskCompat :
        (sig : Signature) (fl : Fuel) {@0 f : NameIn defScope} {@0 e : ETerm mempty}
      → DefErased {{sig = sig}} f (Just e)
      → ConMaskCompat (computeAllConMasks sig fl singDataScope id) e
    DefErased-ConMaskCompat sig fl (DEFun _ _ _ _ _ he) = Erases-ConMaskCompat sig fl he
    DefErased-ConMaskCompat _   _  (DEFun0 _ _ _ _)     = tt

    @0 erasedTabToOptList-ConMaskCompat :
        (sig : Signature) (fl : Fuel) {@0 α : Scope Name} {@0 f : NameIn α → NameIn defScope}
        (et : ErasedDefTab sig α f)
      → ConMaskCompatBodies (computeAllConMasks sig fl singDataScope id) (erasedTabToOptList et)
    erasedTabToOptList-ConMaskCompat _   _  EDTNil = tt
    erasedTabToOptList-ConMaskCompat sig fl (EDTCons Nothing  _ rest) = erasedTabToOptList-ConMaskCompat sig fl rest
    erasedTabToOptList-ConMaskCompat sig fl (EDTCons (Just e) hd rest) =
      optETerm-ConMaskCompat {cm = computeAllConMasks sig fl singDataScope id} e (DefErased-ConMaskCompat sig fl hd)
      , erasedTabToOptList-ConMaskCompat sig fl rest

    -- | Pass 3A (`stripFieldsE cMasks rMasks`) UNCONDITIONALLY refines `esig₃` via `StripRelMaybe`!
    @0 pass3A-sig-rel :
        (sig : Signature) (fl : Fuel) (etab : ErasedDefTab sig defScope id)
      → let bodies1 = erasedTabToOptList etab
            mins    = collectMinAll (initMinArities bodies1) bodies1
            masks   = computeAllDefMasks sig fl singDefScope id bodies1 mins
            bodies2 = rewriteDefsWithMasks masks masks bodies1
            cMasks0 = computeAllConMasks sig fl singDataScope id
            rMasks0 = computeAllRecMasks sig fl singRecScope  id
            pFin    = collectUsedFieldsAll (cMasks0 , rMasks0) bodies2
            cMasks  = fst pFin
            rMasks  = snd pFin
        in (f : NameIn defScope)
         → StripRelMaybe cMasks rMasks
             (lookupOptList bodies2 (value (proj₂ f)))
             (stripSigMaybe cMasks rMasks (lookupOptList bodies2 (value (proj₂ f))))
    pass3A-sig-rel sig fl etab f =
      let bodies1 = erasedTabToOptList etab
          mins    = collectMinAll (initMinArities bodies1) bodies1
          masks   = computeAllDefMasks sig fl singDefScope id bodies1 mins
          bodies2 = rewriteDefsWithMasks masks masks bodies1
          cMasks0 = computeAllConMasks sig fl singDataScope id
          rMasks0 = computeAllRecMasks sig fl singRecScope  id
          pFin    = collectUsedFieldsAll (cMasks0 , rMasks0) bodies2
          hCompat = rewriteDefsWithMasks-ConMaskCompat {cm = cMasks0} masks masks bodies1
                      (erasedTabToOptList-ConMaskCompat sig fl etab)
          fsAll   = collectUsedFieldsAll-FieldsSafe (cMasks0 , rMasks0) bodies2 hCompat FieldsLeq-refl
      in go bodies2 (lookupOptList bodies2 (value (proj₂ f))) refl fsAll
      where
        @0 go : ∀ {cm rm} (bs : List (Maybe (ETerm []))) (m : Maybe (ETerm []))
              → lookupOptList bs (value (proj₂ f)) ≡ m
              → FieldsSafeBodies cm rm bs
              → StripRelMaybe cm rm m (stripSigMaybe cm rm m)
        go _  Nothing  _  _     = SRMNothing
        go bs (Just e) eq fsAll = SRMJust (stripFieldsE-rel (fieldsSafeBodies-lookup bs fsAll (value (proj₂ f)) eq))

    -- | Pass 3B (final `optETerm` cleanup inside `stripFieldsDefs` = `optimizeErasedSignature`)
    --   unconditionally refines Pass 3A via `OptRelMaybe`!
    @0 pass3B-sig-rel :
        (sig : Signature) (fl : Fuel) (etab : ErasedDefTab sig defScope id)
      → let bodies1 = erasedTabToOptList etab
            mins    = collectMinAll (initMinArities bodies1) bodies1
            masks   = computeAllDefMasks sig fl singDefScope id bodies1 mins
            bodies2 = rewriteDefsWithMasks masks masks bodies1
            cMasks0 = computeAllConMasks sig fl singDataScope id
            rMasks0 = computeAllRecMasks sig fl singRecScope  id
            pFin    = collectUsedFieldsAll (cMasks0 , rMasks0) bodies2
            cMasks  = fst pFin
            rMasks  = snd pFin
            optDefs = optimizeErasedSignature sig fl etab
        in (f : NameIn defScope)
         → OptRelMaybe
             (stripSigMaybe cMasks rMasks (lookupOptList bodies2 (value (proj₂ f))))
             (lookupOptList optDefs (value (proj₂ f)))
    pass3B-sig-rel sig fl etab f =
      let bodies1 = erasedTabToOptList etab
          mins    = collectMinAll (initMinArities bodies1) bodies1
          masks   = computeAllDefMasks sig fl singDefScope id bodies1 mins
          bodies2 = rewriteDefsWithMasks masks masks bodies1
          cMasks0 = computeAllConMasks sig fl singDataScope id
          rMasks0 = computeAllRecMasks sig fl singRecScope  id
          pFin    = collectUsedFieldsAll (cMasks0 , rMasks0) bodies2
          cMasks  = fst pFin
          rMasks  = snd pFin
          eqStrip = lookupOptList-stripFieldsDefs cMasks rMasks bodies2 (value (proj₂ f))
      in go bodies2 cMasks rMasks (lookupOptList bodies2 (value (proj₂ f))) refl eqStrip
      where
        @0 go : ∀ {rhs} (bs : List (Maybe (ETerm []))) (cm : List (List (List Bool))) (rm : List (List Bool)) (m : Maybe (ETerm []))
              → lookupOptList bs (value (proj₂ f)) ≡ m
              → rhs ≡ optStripMaybe cm rm (lookupOptList bs (value (proj₂ f)))
              → OptRelMaybe (stripSigMaybe cm rm m) rhs
        go _ cm rm Nothing  eq eqS =
          transport (OptRelMaybe Nothing) (sym (trans eqS (cong (optStripMaybe cm rm) eq))) ORMNothing
        go _ cm rm (Just e) eq eqS =
          transport (OptRelMaybe (Just (stripFieldsE cm rm e))) (sym (trans eqS (cong (optStripMaybe cm rm) eq)))
                    (ORMJust (optETerm-rel (stripFieldsE cm rm e)))

  -------------------------------------------------------------------------------------------------
        {- Part 5: Master Production Compiler Correctness Theorems (Erasure Certificates) -}
  -------------------------------------------------------------------------------------------------

  -- Derive certificates from the erasure evidence already stored in the
  -- table. Failure means that a rule needs more than syntactic evidence.
  opaque
    unfolding ScopeThings RScope ScopeCheckThings

    @0 deriveTable : ∀ {sig : Signature} {@0 α : Scope Name} {@0 f : NameIn α → NameIn defScope}
      (et : ErasedDefTab sig α f)
      → Maybe ((x : NameIn α) → QDefErased {{sig = sig}} (pureQttSpec {{sig = sig}}) (f x) (lookupErasedTab et x))
    deriveTable EDTNil = Just (λ where (⟨ _ ⟩ (_ ⟨ () ⟩)))
    deriveTable {sig} (EDTCons _ cert rest) with deriveDef {{sig = sig}} cert | deriveTable rest
    ... | Just hd | Just tl = Just λ where
      (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) → hd
      (⟨ _ ⟩ (Suc n ⟨ IsSuc p ⟩)) → tl (⟨ _ ⟩ (n ⟨ p ⟩))
    ... | _ | _ = Nothing

  @0 Accepted : ∀ {A : Set} → Maybe A → Set
  Accepted Nothing = ⊥
  Accepted (Just _) = ⊤

  @0 fromTable : ∀ {sig : Signature} (et : ErasedDefTab sig defScope id)
    → Accepted (deriveTable et) → Certificate {{sig = sig}} (lookupErasedTab et)
  fromTable {sig} et p with deriveTable et
  ... | Just h = structural {{sig = sig}} h
  ... | Nothing = ⊥-elim p

  -- | Helper: final Pass 3 `(cMasks, rMasks)` computed by `optimizeErasedSignature`.
  @0 prodFinalFieldMasks : (sig : Signature) (fl : Fuel) (etab : ErasedDefTab sig defScope id)
                         → List (List (List Bool)) × List (List Bool)
  prodFinalFieldMasks sig fl etab =
    let bodies1 = erasedTabToOptList etab
        mins    = collectMinAll (initMinArities bodies1) bodies1
        masks   = computeAllDefMasks sig fl singDefScope id bodies1 mins
        bodies2 = rewriteDefsWithMasks masks masks bodies1
        cMasks0 = computeAllConMasks sig fl singDataScope id
        rMasks0 = computeAllRecMasks sig fl singRecScope  id
    in collectUsedFieldsAll (cMasks0 , rMasks0) bodies2

  @0 prodDefMasks : (sig : Signature) (fl : Fuel) (etab : ErasedDefTab sig defScope id) → List (List Bool)
  prodDefMasks sig fl etab =
    let bodies1 = erasedTabToOptList etab
        mins    = collectMinAll (initMinArities bodies1) bodies1
    in computeAllDefMasks sig fl singDefScope id bodies1 mins

  -- Common theorem for every erasure path, indexed by its exact output.
  opaque
    unfolding ScopeThings RScope ScopeCheckThings

    @0 certified-optimization :
        (fl : Fuel)
        {sig : Signature} {etab : ErasedDefTab sig defScope id}
      → (f : NameIn defScope)
      → Certificate {{sig = sig}} (lookupErasedTab etab)
      → getDefQty sig f ≡ QOmega
      → defMaskOf (prodDefMasks sig fl etab) f ≡ []
      → ∀ {ov : ObsVal {{sig = sig}}}
      → EvalCObs {{sig = sig}} (TDef f) ov
      → let optDefs = optimizeErasedSignature sig fl etab
            pFin    = prodFinalFieldMasks sig fl etab
        in EvalEObs {{sig = sig}} (λ g → lookupOptList optDefs (value (proj₂ g))) (EDef f) (maskObsVal {{sig = sig}} (fst pFin) (snd pFin) ov)
    certified-optimization fl {sig = sig} {etab = etab} f cert hΩ eqMask obsC =
      let bodies1 = erasedTabToOptList etab
          mins    = collectMinAll (initMinArities bodies1) bodies1
          masks   = computeAllDefMasks sig fl singDefScope id bodies1 mins
          obs1    = certificate-sound {{sig = sig}} cert hΩ obsC
          obs2    = OptRel-preserves-obs {{sig = sig}} (pass1-sig-rel etab) ORDef obs1
          spDef   = SpDefApp {masks = masks} f {args = []} {args' = []}
                      (transport (λ m → HasMaskLen m []) (sym eqMask) HMLNil) SpNil
          obs25   = SpecRel-preserves-obs {{sig = sig}} (pass2A-sig-rel sig fl etab) spDef obs2
          obs25'  = transport (λ t → EvalEObs {{sig = sig}} _ t _)
                              (cong (λ m → rebuildEApp (EDef f) (filterByMask m [])) eqMask) obs25
          obs3    = OptRel-preserves-obs {{sig = sig}} (pass2B-sig-rel sig fl etab) ORDef obs25'
          obs35   = StripRel-preserves-obs {{sig = sig}} (pass3A-sig-rel sig fl etab) SRDef obs3
      in OptRel-preserves-obs {{sig = sig}} (pass3B-sig-rel sig fl etab) ORDef obs35

  -------------------------------------------------------------------------------------------------
    {- Part 6: Certified Type-Indexed Erasure (`eraseTypedSignature`) -}
  -------------------------------------------------------------------------------------------------

  -- | Type-indexed erased definition table (carries `TDefErased` certificates directly!).
  data TErasedDefTab (sig : Signature) : (@0 α : Scope Name) → (@0 f : NameIn α → NameIn defScope) → Set where
    TEDTNil  : {@0 f : NameIn mempty → NameIn defScope} → TErasedDefTab sig mempty f
    TEDTCons : ∀ {@0 x α} {@0 f : NameIn (α ▸ x) → NameIn defScope}
               (me : Maybe (ETerm mempty))
               (@0 cert : TDefErased {{sig = sig}} (f (⟨ x ⟩ inHere)) me)
               (rest : TErasedDefTab sig α (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y))))
             → TErasedDefTab sig (α ▸ x) f

  opaque
    unfolding ScopeThings RScope ScopeCheckThings

    -- | Unconditional projection `TErasedDefTab → ErasedDefTab` via `TDefErased-to-DefErased`!
    @0 tErasedTabToErasedTab : ∀ {sig : Signature} {@0 α : Scope Name} {@0 f : NameIn α → NameIn defScope}
                             → TErasedDefTab sig α f → ErasedDefTab sig α f
    tErasedTabToErasedTab TEDTNil = EDTNil
    tErasedTabToErasedTab {sig = sig} (TEDTCons me cert rest) =
      EDTCons me (TDefErased-to-DefErased {{sig = sig}} cert) (tErasedTabToErasedTab rest)

    @0 lookupTErasedTab-cert :
        ∀ {sig : Signature} {@0 α : Scope Name} {@0 f : NameIn α → NameIn defScope}
        (tet : TErasedDefTab sig α f) (x : NameIn α)
      → TDefErased {{sig = sig}} (f x) (lookupErasedTab (tErasedTabToErasedTab tet) x)
    lookupTErasedTab-cert TEDTNil               (⟨ _ ⟩ (_ ⟨ () ⟩))
    lookupTErasedTab-cert (TEDTCons _ cert _)   (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) = cert
    lookupTErasedTab-cert (TEDTCons _ _ rest)   (⟨ _ ⟩ (Suc n ⟨ IsSuc p ⟩))    =
      lookupTErasedTab-cert rest (⟨ _ ⟩ (n ⟨ p ⟩))

    -- | Helper: reduce a type term `ta` with fuel `fl` to detect `TSort l` or `TLevel`.
    @0 reduceTypeHead : ∀ {{sig : Signature}} {@0 α} (fl : Fuel) (Γ : Context α) (ta : Term α)
                      → Maybe (Σ[ t' ∈ Term α ] ReducesTo {{sig = sig}} Γ ta t')
    reduceTypeHead {{sig = sig}} fl Γ ta = go (reduce {{sig = sig}} Γ (sing sig) ta {{fl}}) refl
      where
        @0 go : (mt : Maybe (Term _)) → reduce {{sig = sig}} Γ (sing sig) ta {{fl}} ≡ mt
              → Maybe (Σ[ t' ∈ Term _ ] ReducesTo {{sig = sig}} Γ ta t')
        go Nothing   _  = Nothing
        go (Just t') eq = Just (t' , (⟨ sing sig ⟩ (fl ⟨ eq ⟩)))

    @0 checkAllAbsurdTy : ∀ {{sig : Signature}} {@0 α} {d : NameData} {@0 cs : RScope (NameDataCon d)}
                          (bs : Branches α d cs) → Either String (AllAbsurdBranches d bs)
    checkAllAbsurdTy BsNil = Right AAbsNil
    checkAllAbsurdTy (BsCons (BAbsurd (sing _) _) rest) = mapRight AAbsCons (checkAllAbsurdTy rest)
    checkAllAbsurdTy (BsCons (BBranch _ _ _) _)  = Left "typed erasure: non-absurd branch"

    -- | Structurally recursive, zero-assumption type-indexed erasure directly on `TyTerm` derivations!
    --   Produces `TErases Γ qenv u a e` directly.
    @0 eraseFromTyTerm :
        ∀ {{sig : Signature}} {@0 α} (fl : Fuel) (Γ : Context α) (qenv : QtyEnv α) {u : Term α} {a : Type α}
      → TyTerm {{sig = sig}} Γ u a
      → Either String (Σ[ e ∈ ETerm α ] TErases {{sig = sig}} Γ qenv u a e)
    @0 eraseFromTyTermBody :
        ∀ {{sig : Signature}} {@0 α} (fl : Fuel) (Γ : Context α) (qenv : QtyEnv α) {u : Term α} {a : Type α}
      → TyTerm {{sig = sig}} Γ u a
      → Either String (Σ[ e ∈ ETerm α ] TErases {{sig = sig}} Γ qenv u a e)
    @0 eraseFromTyTermS :
        ∀ {{sig : Signature}} {@0 α rβ} (fl : Fuel) (Γ : Context α) (qenv : QtyEnv α) {us : TermS α rβ} {tel : Telescope α rβ}
      → TyTermS {{sig = sig}} Γ us tel
      → Either String (Σ[ es ∈ List (ETerm α) ] TErasesTermS {{sig = sig}} Γ qenv us tel es)
    @0 eraseFromTyBranch :
        ∀ {{sig : Signature}} {@0 α x} {d : NameData} {pars : TermS α (dataParScope d)} {ixs : TermS α (dataIxScope d)}
          {u : Term α} {ret : Type (α ◂▸ dataIxScope d ▸ x)} {@0 c : NameDataCon d} {b : Branch α c}
        (fl : Fuel) (Γ : Context α) (qenv : QtyEnv α)
      → TyBranch {{sig = sig}} Γ (sigData sig d) pars ixs u ret b
      → Either String (Σ[ eb ∈ EBranch α c ] TErasesBranch {{sig = sig}} Γ qenv pars ixs u ret b eb)
    @0 eraseFromTyBranches :
        ∀ {{sig : Signature}} {@0 α x} {d : NameData} {pars : TermS α (dataParScope d)} {ixs : TermS α (dataIxScope d)}
          {u : Term α} {ret : Type (α ◂▸ dataIxScope d ▸ x)} {@0 cs : RScope (NameDataCon d)} {bs : Branches α d cs}
        (fl : Fuel) (Γ : Context α) (qenv : QtyEnv α)
      → TyBranches {{sig = sig}} Γ (sigData sig d) pars ixs u ret bs
      → Either String (Σ[ ebs ∈ EBranches α d cs ] TErasesBrs {{sig = sig}} Γ qenv pars ixs u ret bs ebs)
    @0 eraseFromTyForced :
        ∀ {{sig : Signature}} {@0 α x} {d : NameData} {pars : TermS α (dataParScope d)} {ixs : TermS α (dataIxScope d)}
          {u : Term α} {ret : Type (α ◂▸ dataIxScope d ▸ x)} {@0 cs : RScope (NameDataCon d)} {bs : Branches α d cs}
        (fl : Fuel) (Γ : Context α) (qenv : QtyEnv α)
      → TyBranches {{sig = sig}} Γ (sigData sig d) pars ixs u ret bs
      → Either String (Σ[ e ∈ ETerm α ] TForcedBranch {{sig = sig}} Γ qenv pars ixs u ret bs e)

    eraseFromTyTerm fl Γ qenv {a = El s ta} du =
      ifDec ((isPropSort s == True) ⟨ isEquality (isPropSort s) True ⟩)
        (λ where {{isP}} → Right (EBox , TEBoxProp du isP))
        (case reduceTypeHead fl Γ ta of λ where
          (Just (TSort _ , red)) → Right (EBox , TEBoxType du red)
          (Just (TLevel  , red)) → Right (EBox , TEBoxLevel du red)
          _                      → eraseFromTyTermBody fl Γ qenv du)

    eraseFromTyTermBody _ _ qenv (TyTVar {x = x}) =
      ifDec (decQty (lookupQtyEnv qenv x) QOmega)
        (λ where {{eq}} → Right (EVar x , TEVar x eq))
        (Left "typed erasure: @0 variable used in relevant position")
    eraseFromTyTermBody {{sig = sig}} _ _ _ (TyDef {f = f}) =
      ifDec (decQty (getDefQty sig f) QOmega)
        (λ where {{eq}} → Right (EDef f , TEDef f eq))
        (Left "typed erasure: @0 definition used in relevant position")
    eraseFromTyTermBody fl Γ qenv (TyDataCon {d = d} {c = c} dus) =
      mapRight (λ p → ECon d c (fst p) , TEDataCon d c (snd p)) (eraseFromTyTermS fl Γ qenv dus)
    eraseFromTyTermBody fl Γ qenv (TyRecCon {rn = rn} dus) =
      mapRight (λ p → ERecCon rn (fst p) , TERecCon rn (snd p)) (eraseFromTyTermS fl Γ qenv dus)
    eraseFromTyTermBody fl Γ qenv {u = TLam x _} {a = El _ (TPi _ _ dom _)} (TyLam {q = q} db) =
      mapRight (λ p → ELam x (fst p) , TELam (snd p)) (eraseFromTyTerm fl (Γ , x ∶ dom) (QEExtend q qenv) db)
    eraseFromTyTermBody fl Γ qenv (TyApp {q = QOmega} du dv) =
      case eraseFromTyTerm fl Γ qenv du of λ where
        (Left err)       → Left err
        (Right (eu , ru)) → mapRight (λ p → EApp eu (fst p) , TEApp ru (snd p)) (eraseFromTyTerm fl Γ qenv dv)
    eraseFromTyTermBody fl Γ qenv (TyApp {q = Q0} du dv) =
      mapRight (λ p → EApp (fst p) EBox , TEApp0 (snd p) dv) (eraseFromTyTerm fl Γ qenv du)
    eraseFromTyTermBody {{sig = sig}} fl Γ qenv (TyProj {rn = rn} {projFunc = f} rfields ok du) =
      ifDec (decQty (telQtyAt (recConArgTel (sigRecs sig rn)) f) QOmega)
        (λ where {{eq}} → mapRight (λ p → EProj rn (fst p) (value (proj₂ f)) , TEProj f rfields eq ok (snd p)) (eraseFromTyTerm fl Γ qenv du))
        (Left "typed erasure: @0 record field projected in relevant position")
    eraseFromTyTermBody fl Γ qenv (TyCase {d = d} {cases = bs} ok dm dbs du) =
      case eraseFromTyTerm fl Γ qenv du of λ where
        (Right (eu , ru)) →
          mapRight (λ p → ECase d eu (fst p) , TECase d ok dm ru (snd p)) (eraseFromTyBranches fl Γ qenv dbs)
        (Left _) →
          case checkAllAbsurdTy bs of λ where
            (Right aabs) → Right (EBox , TECaseEmpty d ok dm aabs dbs du)
            (Left _)     → mapRight (λ p → fst p , TECaseForced d ok dm (snd p) du) (eraseFromTyForced fl Γ qenv dbs)
    eraseFromTyTermBody _ _ _ (TyLit lit) = Right (ELit lit , TELit lit)
    eraseFromTyTermBody fl Γ qenv {u = TLet x u _} (TyLet {a = a} du dv) =
      case eraseFromTyTerm fl Γ qenv du of λ where
        (Right (eu , ru)) →
          mapRight (λ p → ELet x eu (fst p) , TELet ru (snd p)) (eraseFromTyTerm fl (CtxLet Γ x u a) (QEExtend QOmega qenv) dv)
        (Left _) →
          mapRight (λ p → ELet x EBox (fst p) , TELet0 du (snd p)) (eraseFromTyTerm fl (CtxLet Γ x u a) (QEExtend Q0 qenv) dv)
    eraseFromTyTermBody fl Γ qenv (TyAnn dl ta du) =
      mapRight (λ p → fst p , TEAnn dl ta (snd p)) (eraseFromTyTerm fl Γ qenv du)
    eraseFromTyTermBody fl Γ qenv (TyConv du cv) =
      mapRight (λ p → fst p , TEConv (snd p) cv) (eraseFromTyTerm fl Γ qenv du)
    eraseFromTyTermBody _ _ _ (TyPi _ _ _ _)     = Left "typed erasure: unreduced type TPi in relevant position"
    eraseFromTyTermBody _ _ _ (TyData _ _)   = Left "typed erasure: unreduced type TData in relevant position"
    eraseFromTyTermBody _ _ _ (TyRec _)      = Left "typed erasure: unreduced type TRec in relevant position"
    eraseFromTyTermBody _ _ _ (TyType _)     = Left "typed erasure: unreduced TSort in relevant position"
    eraseFromTyTermBody _ _ _ (TyProp _)     = Left "typed erasure: unreduced TSort in relevant position"
    eraseFromTyTermBody _ _ _ (TySSet _)     = Left "typed erasure: unreduced TSort in relevant position"
    eraseFromTyTermBody _ _ _ TyInf          = Left "typed erasure: unreduced TSortInf in relevant position"
    eraseFromTyTermBody _ _ _ TyPropInf      = Left "typed erasure: unreduced TSortPInf in relevant position"
    eraseFromTyTermBody _ _ _ TySSetInf      = Left "typed erasure: unreduced TSortSInf in relevant position"
    eraseFromTyTermBody _ _ _ TyLevel        = Left "typed erasure: unreduced TLevel in relevant position"
    eraseFromTyTermBody _ _ _ TyLZero        = Left "typed erasure: unreduced TLZero in relevant position"
    eraseFromTyTermBody _ _ _ (TyLSuc _)     = Left "typed erasure: unreduced TLSuc in relevant position"
    eraseFromTyTermBody _ _ _ (TyLMax _ _)   = Left "typed erasure: unreduced TLMax in relevant position"
    eraseFromTyTermBody _ _ _ (TyPrimTy _)   = Left "typed erasure: unreduced TPrimTy in relevant position"

    eraseFromTyTermS _ _ _ TyNil = Right ([] , TENil)
    eraseFromTyTermS fl Γ qenv (TyCons {q = QOmega} du dus) =
      case eraseFromTyTerm fl Γ qenv du of λ where
        (Left err)        → Left err
        (Right (e , re))  → mapRight (λ p → (e ∷ fst p) , TECons re (snd p)) (eraseFromTyTermS fl Γ qenv dus)
    eraseFromTyTermS fl Γ qenv (TyCons {q = Q0} du dus) =
      mapRight (λ p → (EBox ∷ fst p) , TECons0 du (snd p)) (eraseFromTyTermS fl Γ qenv dus)

    eraseFromTyBranch {{sig = sig}} {d = d} {pars = pars} fl Γ qenv (TyBBranch c _ tr) =
      let con = sigCons sig d c
          rF  = sing (dataFieldScope c)
      in mapRight (λ p → EBBranch (sing c) rF (fst p) , TEBBranch c (snd p))
                  (eraseFromTyTerm fl (branchCtx Γ con pars) (extendQtyEnvList rF (telQtys (conIndTel con)) qenv) tr)
    eraseFromTyBranch _ _ _ (TyBAbsurd c stops) =
      Right (EBAbsurd (sing c) (sing (dataFieldScope c)) , TEBAbsurd c stops)
    eraseFromTyBranch _ _ _ (TyBAbsurdRed c c₀ red neq) =
      Right (EBAbsurd (sing c) (sing (dataFieldScope c)) , TEBAbsurdRed c c₀ red neq)
    eraseFromTyBranch {{sig = sig}} {d = d} {pars = pars} {ret = ret} None _ _ (TyBBranchUnify _ _ _ _) =
      Left "typed erasure: out of fuel on unified branch"
    eraseFromTyBranch {{sig = sig}} {d = d} {pars = pars} {ret = ret} (More {{fl'}}) Γ qenv (TyBBranchUnify c rhs _ _) =
      let con   = sigCons sig d c
          rF    = sing (dataFieldScope c)
          ctx0  = branchCtx Γ con pars
          brRet = branchReturnType Γ c con rF pars ret
          env   = MkTCEnv {{sig = sig}} (sing sig) fl'
      in case runTCM {{sig = sig}} (checkTypeF {{sig = sig}} {{fl = fl'}} ctx0 rhs brRet) env of λ where
           (Left err)  → Left ("typed erasure: unified branch requires index refinement: " ++ err)
           (Right tr0) →
             mapRight (λ p → EBBranch (sing c) rF (fst p) , TEBBranch c (snd p))
                      (eraseFromTyTerm fl' ctx0 (extendQtyEnvList rF (telQtys (conIndTel con)) qenv) tr0)
    eraseFromTyBranch {{sig = sig}} {d = d} {pars = pars} {ret = ret} None _ _ (TyBBranchRed _ _ _ _) =
      Left "typed erasure: out of fuel on reduced branch"
    eraseFromTyBranch {{sig = sig}} {d = d} {pars = pars} {ret = ret} (More {{fl'}}) Γ qenv (TyBBranchRed c rhs _ _) =
      let con   = sigCons sig d c
          rF    = sing (dataFieldScope c)
          ctx0  = branchCtx Γ con pars
          brRet = branchReturnType Γ c con rF pars ret
          env   = MkTCEnv {{sig = sig}} (sing sig) fl'
      in case runTCM {{sig = sig}} (checkTypeF {{sig = sig}} {{fl = fl'}} ctx0 rhs brRet) env of λ where
           (Left err)  → Left ("typed erasure: reduced branch requires scrutinee reduction: " ++ err)
           (Right tr0) →
             mapRight (λ p → EBBranch (sing c) rF (fst p) , TEBBranch c (snd p))
                      (eraseFromTyTerm fl' ctx0 (extendQtyEnvList rF (telQtys (conIndTel con)) qenv) tr0)

    eraseFromTyBranches _ _ _ TyBsNil = Right (EBsNil , TEBsNil)
    eraseFromTyBranches fl Γ qenv (TyBsCons tb tbs) =
      case eraseFromTyBranch fl Γ qenv tb of λ where
        (Left err)         → Left err
        (Right (eb , reb)) → mapRight (λ p → EBsCons eb (fst p) , TEBsCons reb (snd p)) (eraseFromTyBranches fl Γ qenv tbs)

    eraseFromTyForced _ _ _ TyBsNil = Left "typed erasure: empty forced branches"
    eraseFromTyForced {{sig = sig}} {d = d} {pars = pars} fl Γ qenv (TyBsCons (TyBBranch c _ tr) rest) =
      case checkAllAbsurdTy _ of λ where
        (Left err)   → Left err
        (Right aabs) →
          let con = sigCons sig d c
              rF  = sing (dataFieldScope c)
          in mapRight (λ p → substEBoxes rF (fst p) , TFBHere c (snd p) aabs rest)
                      (eraseFromTyTerm fl (branchCtx Γ con pars) (extendQtyEnvR rF Q0 qenv) tr)
    eraseFromTyForced fl Γ qenv (TyBsCons tb@(TyBAbsurd c _) rest) =
      mapRight (λ p → fst p , TFBSkip c tb (snd p)) (eraseFromTyForced fl Γ qenv rest)
    eraseFromTyForced fl Γ qenv (TyBsCons tb@(TyBAbsurdRed c _ _ _) rest) =
      mapRight (λ p → fst p , TFBSkip c tb (snd p)) (eraseFromTyForced fl Γ qenv rest)
    eraseFromTyForced None _ _ (TyBsCons (TyBBranchUnify _ _ _ _) _) = Left "typed erasure: out of fuel on unified forced branch"
    eraseFromTyForced {{sig = sig}} {d = d} {pars = pars} {ret = ret} (More {{fl'}}) Γ qenv (TyBsCons (TyBBranchUnify c rhs _ _) rest) =
      case checkAllAbsurdTy _ of λ where
        (Left err)   → Left err
        (Right aabs) →
          let con   = sigCons sig d c
              rF    = sing (dataFieldScope c)
              ctx0  = branchCtx Γ con pars
              brRet = branchReturnType Γ c con rF pars ret
              env   = MkTCEnv {{sig = sig}} (sing sig) fl'
          in case runTCM {{sig = sig}} (checkTypeF {{sig = sig}} {{fl = fl'}} ctx0 rhs brRet) env of λ where
               (Left err)  → Left ("typed erasure: unified forced branch requires index refinement: " ++ err)
               (Right tr0) →
                 mapRight (λ p → substEBoxes rF (fst p) , TFBHere c (snd p) aabs rest)
                          (eraseFromTyTerm fl' ctx0 (extendQtyEnvR rF Q0 qenv) tr0)
    eraseFromTyForced None _ _ (TyBsCons (TyBBranchRed _ _ _ _) _) = Left "typed erasure: out of fuel on reduced forced branch"
    eraseFromTyForced {{sig = sig}} {d = d} {pars = pars} {ret = ret} (More {{fl'}}) Γ qenv (TyBsCons (TyBBranchRed c rhs _ _) rest) =
      case checkAllAbsurdTy _ of λ where
        (Left err)   → Left err
        (Right aabs) →
          let con   = sigCons sig d c
              rF    = sing (dataFieldScope c)
              ctx0  = branchCtx Γ con pars
              brRet = branchReturnType Γ c con rF pars ret
              env   = MkTCEnv {{sig = sig}} (sing sig) fl'
          in case runTCM {{sig = sig}} (checkTypeF {{sig = sig}} {{fl = fl'}} ctx0 rhs brRet) env of λ where
               (Left err)  → Left ("typed erasure: reduced forced branch requires scrutinee reduction: " ++ err)
               (Right tr0) →
                 mapRight (λ p → substEBoxes rF (fst p) , TFBHere c (snd p) aabs rest)
                          (eraseFromTyTerm fl' ctx0 (extendQtyEnvR rF Q0 qenv) tr0)

    @0 eraseTypedDef : ∀ {{sig : Signature}} (fl : Fuel) (f : NameIn defScope) → WfDef {{sig = sig}} f
                     → Either String (Σ[ me ∈ Maybe (ETerm mempty) ] TDefErased {{sig = sig}} f me)
    eraseTypedDef {{sig = sig}} fl f (MkWfFunDef _ body eqDef _ dBody) =
      ifDec (decQty (getDefQty sig f) Q0)
        (λ where {{eq0}} → Right (Just EBox , TDEFun0 f eq0 eqDef))
        (λ where
          {{neq0}} →
            let eqΩ = notQ0-isQOmega (getDefQty sig f) neq0
            in mapRight (λ p → Just (fst p) , TDEFun f eqΩ eqDef (snd p))
                        (eraseFromTyTerm fl CtxEmpty QEEmpty dBody))
      where
        @0 notQ0-isQOmega : (q : Qty) → (q ≡ Q0 → ⊥) → q ≡ QOmega
        notQ0-isQOmega Q0     h = ⊥-elim (h refl)
        notQ0-isQOmega QOmega _ = refl
    eraseTypedDef _ f (MkWfAxiomDef _ eqDef _) = Right (Nothing , TDEAxiom f eqDef)

    @0 eraseTypedDefTab : ∀ {sig : Signature} {@0 α : Scope Name} {@0 f : NameIn α → NameIn defScope}
                          (fl : Fuel) (s : Singleton α) → WfDefTab sig α f
                        → Either String (TErasedDefTab sig α f)
    eraseTypedDefTab _ ([] ⟨ refl ⟩) WDFTNil = Right TEDTNil
    eraseTypedDefTab {sig = sig} fl ((Erased x ∷ s) ⟨ refl ⟩) (WDFTCons wf rest) =
      case eraseTypedDef {{sig = sig}} fl _ wf of λ where
        (Left err)          → Left err
        (Right (me , cert)) → mapRight (TEDTCons me cert) (eraseTypedDefTab fl (s ⟨ refl ⟩) rest)

    -- | Certified Type-Indexed Erasure Entry Point directly from `WfFullSignature`!
    @0 eraseTypedSignature : (sig : Signature) (fl : Fuel) → WfFullSignature sig
                           → Either String (TErasedDefTab sig defScope id)
    eraseTypedSignature _ fl (MkWfFullSignature _ _ _ _ _ wDefs _) =
      eraseTypedDefTab fl singDefScope wDefs

    @0 production-compiler-correctness-typed :
        (fl : Fuel)
        {sig : Signature} {wfsig : WfFullSignature sig} {tetab : TErasedDefTab sig defScope id}
      → checkRawSignature fl ≡ Right (sig , wfsig)
      → eraseTypedSignature sig fl wfsig ≡ Right tetab
      → (f : NameIn defScope)
      → Certificate {{sig = sig}} (lookupErasedTab (tErasedTabToErasedTab tetab))
      → getDefQty sig f ≡ QOmega
      → defMaskOf (prodDefMasks sig fl (tErasedTabToErasedTab tetab)) f ≡ []
      → ∀ {ov : ObsVal {{sig = sig}}}
      → EvalCObs {{sig = sig}} (TDef f) ov
      → let etab    = tErasedTabToErasedTab tetab
            optDefs = optimizeErasedSignature sig fl etab
            pFin    = prodFinalFieldMasks sig fl etab
        in EvalEObs {{sig = sig}} (λ g → lookupOptList optDefs (value (proj₂ g))) (EDef f) (maskObsVal {{sig = sig}} (fst pFin) (snd pFin) ov)
    production-compiler-correctness-typed fl {tetab = tetab} _ _ =
      certified-optimization fl {etab = tErasedTabToErasedTab tetab}

    @0 production-to-core-haskell-correctness :
        (fl : Fuel)
        {sig : Signature} {wfsig : WfFullSignature sig} {tetab : TErasedDefTab sig defScope id}
      → checkRawSignature fl ≡ Right (sig , wfsig)
      → eraseTypedSignature sig fl wfsig ≡ Right tetab
      → (f : NameIn defScope)
      → Certificate {{sig = sig}} (lookupErasedTab (tErasedTabToErasedTab tetab))
      → getDefQty sig f ≡ QOmega
      → defMaskOf (prodDefMasks sig fl (tErasedTabToErasedTab tetab)) f ≡ []
      → ∀ {ov : ObsVal {{sig = sig}}}
      → EvalCObs {{sig = sig}} (TDef f) ov
      → let etab    = tErasedTabToErasedTab tetab
            optDefs = optimizeErasedSignature sig fl etab
            pFin    = prodFinalFieldMasks sig fl etab
            hsig    = lowerSigToH singDefScope (lowerSig (λ g → lookupOptList optDefs (value (proj₂ g))))
        in EvalHObs {{sig = sig}} hsig [] (HGlobal (nameInIdx f))
             (lowerObs {{sig = sig}} (maskObsVal {{sig = sig}} (fst pFin) (snd pFin) ov))
    production-to-core-haskell-correctness fl {sig = sig} chk er f cert hΩ eqMask obsC =
      eTerm-to-core-haskell-preserves-obs {{sig = sig}} singDefScope
        (production-compiler-correctness-typed fl chk er f cert hΩ eqMask obsC)


    -- Rechecking erasure path.
    @0 production-compiler-correctness :
        (fl : Fuel)
        {sig : Signature} {wfsig : WfFullSignature sig} {etab : ErasedDefTab sig defScope id}
      → checkRawSignature fl ≡ Right (sig , wfsig)
      → eraseSignature sig fl ≡ Right etab
      → (f : NameIn defScope)
      → Certificate {{sig = sig}} (lookupErasedTab etab)
      → getDefQty sig f ≡ QOmega
      → defMaskOf (prodDefMasks sig fl etab) f ≡ []
      → ∀ {ov : ObsVal {{sig = sig}}}
      → EvalCObs {{sig = sig}} (TDef f) ov
      → let optDefs = optimizeErasedSignature sig fl etab
            pFin    = prodFinalFieldMasks sig fl etab
        in EvalEObs {{sig = sig}} (λ g → lookupOptList optDefs (value (proj₂ g))) (EDef f) (maskObsVal {{sig = sig}} (fst pFin) (snd pFin) ov)
    production-compiler-correctness fl {etab = etab} _ _ =
      certified-optimization fl {etab = etab}

    -- The executable reuses the typing derivations in wfsig.
    @0 production-from-wf-to-core-haskell :
        (fl : Fuel)
        {sig : Signature} {wfsig : WfFullSignature sig} {etab : ErasedDefTab sig defScope id}
      → checkRawSignature fl ≡ Right (sig , wfsig)
      → eraseSignatureFromWf sig fl wfsig ≡ Right etab
      → (f : NameIn defScope)
      → Certificate {{sig = sig}} (lookupErasedTab etab)
      → getDefQty sig f ≡ QOmega
      → defMaskOf (prodDefMasks sig fl etab) f ≡ []
      → ∀ {ov : ObsVal {{sig = sig}}}
      → EvalCObs {{sig = sig}} (TDef f) ov
      → let optDefs = optimizeErasedSignature sig fl etab
            pFin    = prodFinalFieldMasks sig fl etab
            hsig    = lowerSigToH singDefScope (lowerSig (λ g → lookupOptList optDefs (value (proj₂ g))))
        in EvalHObs {{sig = sig}} hsig [] (HGlobal (nameInIdx f))
             (lowerObs {{sig = sig}} (maskObsVal {{sig = sig}} (fst pFin) (snd pFin) ov))
    production-from-wf-to-core-haskell fl {sig = sig} {etab = etab} _ _ f cert hΩ eqMask obsC =
      eTerm-to-core-haskell-preserves-obs {{sig = sig}} singDefScope
        (certified-optimization fl {etab = etab} f cert hΩ eqMask obsC)

  -- A partial proof-producing compiler in Agda. A successful result carries
  -- the actual check and erasure equations, along with a proof for all
  -- eligible entries. The caller supplies no metatheory or erasure evidence.
  record CertifiedBuild (fl : Fuel) : Set where
    constructor build
    field
      signature : Signature
      checkedDefs : WfFullSignature signature
      table : ErasedDefTab signature defScope id
      checked : checkRawSignature fl ≡ Right (signature , checkedDefs)
      erased : eraseSignatureFromWf signature fl checkedDefs ≡ Right table

    @0 output : List (Maybe (ETerm mempty))
    output = optimizeErasedSignature signature fl table
    @0 target : HSig
    target = lowerSigToH singDefScope (lowerSig (λ g → lookupOptList output (value (proj₂ g))))
    @0 masks : List (List (List Bool)) × List (List Bool)
    masks = prodFinalFieldMasks signature fl table

    field
      @0 preserves : (f : NameIn defScope)
        → getDefQty signature f ≡ QOmega
        → defMaskOf (prodDefMasks signature fl table) f ≡ []
        → ∀ {ov : ObsVal {{sig = signature}}} → EvalCObs {{sig = signature}} (TDef f) ov
        → EvalHObs {{sig = signature}} target [] (HGlobal (nameInIdx f))
            (lowerObs {{sig = signature}} (maskObsVal {{sig = signature}} (fst masks) (snd masks) ov))

  @0 compileCertified : (fl : Fuel) → Either String (CertifiedBuild fl)
  compileCertified fl with checkRawSignature fl in chk
  ... | Left err = Left err
  ... | Right (sig , wf) with eraseSignatureFromWf sig fl wf in er
  ...   | Left err = Left err
  ...   | Right tab with deriveTable tab
  ...     | Nothing = Left "Structural erasure check inconclusive"
  ...     | Just h = Right (build sig wf tab chk er
          (λ f → production-from-wf-to-core-haskell fl chk er f (structural h)))
