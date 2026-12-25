{-# OPTIONS --erasure #-}

-- | Part XIII of C06: Adversarial & Boundary Audit (40 Mechanized Properties).
--
-- Verifies 40 substantive negative and boundary properties across 4 groups,
-- distinguishing permanent scope failures, dependency violations, failed
-- discovery, `UnifyAbsurd` vs `UnifyStuck`, typing rejection, termination
-- rejection, and low-fuel failure vs higher-fuel acceptance:
--
--   - Group A (N01–N08): Context Reordering Adversarial Properties
--   - Group B (N09–N20): Unification Adversarial & Fuel-Boundary Properties
--   - Group C (N21–N30): Dependent Branch Adversarial Properties
--   - Group D (N31–N40): Indexed Program & Termination Adversarial Properties
--
-- Zero postulates, zero holes, zero unsafe pragmas.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Unification
open import Agda.Core.TCM.TCM
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.Unifier
import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Reflection.Checked

open import Agda.Core.Metatheory.SignatureEventual using (fuelOfNat)
open import Agda.Core.Metatheory.RawScopeCompleteness using (recognizeRawSignatureScoped)
open import Agda.Core.Metatheory.ParameterizedProgramAudit using (dataNatRaw; dataListRaw; tySet0; tySet1; set0)
open import Agda.Core.Metatheory.IndexedRawBuilders using (dataFinRaw; dataVecRaw; dataEqRaw; tyNat0)
open import Agda.Core.Metatheory.SwapSequenceDiscovery using (discoverAdjacentSwap)
open import Agda.Core.Metatheory.StructuralIndexUnification using (SO_Solved; SO_Conflict)
open import Agda.Core.Metatheory.IndexPlanDiscovery using (DiscoveredPlan; discoverIndexPlan; mkDiscoveredPlan)
open import Agda.Core.Metatheory.IndexedUnificationFuel using (done-zero-rec-fuel-stuck; done-one-rec-fuel-ok)
open import Agda.Core.Metatheory.IndexedVectorPrograms using (rs-VAppend)
open import Agda.Core.Metatheory.AuditSupport using (ok; extract)

module Agda.Core.Metatheory.IndexedUnificationRejectionAudit where

private
  isLeft : ∀ {E A : Set} → Either E A → Bool
  isLeft (Left _)  = True
  isLeft (Right _) = False

  isRight : ∀ {E A : Set} → Either E A → Bool
  isRight (Left _)  = False
  isRight (Right _) = True

  isNothing : ∀ {A : Set} → Maybe A → Bool
  isNothing Nothing  = True
  isNothing (Just _) = False

  isRightNothing : ∀ {E A : Set} → Either E (Maybe A) → Bool
  isRightNothing (Right Nothing) = True
  isRightNothing _               = False

  isJustConflict : ∀ {{@0 g : Globals}} {{@0 sig : Signature}} {α r} {Γ : Context α} {e : TelescopicEq α r} →
                   Maybe (DiscoveredPlan Γ e) → Bool
  isJustConflict (Just (mkDiscoveredPlan _ _ SO_Conflict _)) = True
  isJustConflict _                                           = False

  isJustSolved : ∀ {{@0 g : Globals}} {{@0 sig : Signature}} {α r} {Γ : Context α} {e : TelescopicEq α r} →
                 Maybe (DiscoveredPlan Γ e) → Bool
  isJustSolved (Just (mkDiscoveredPlan _ _ SO_Solved _)) = True
  isJustSolved _                                         = False

  isUnifyStuck : ∀ {{@0 g : Globals}} {{@0 sig : Signature}} {α r} {Γ : Context α} {e : TelescopicEq α r} →
                 Either String (UnifyOutcome α r Γ e) → Bool
  isUnifyStuck (Right (UnifyStuck _)) = True
  isUnifyStuck _                      = False

------------------------------------------------------------------------
-- Shared Test Environment for Groups A & B (`Nat`, `Vec`, stuck def `f`)

private
  rs-EnvAB : RawSignature
  rs-EnvAB = MkRawSignature
    (MkRawDefEntry "f" QOmega (tySet0 (RPi QOmega tyNat0 tyNat0))
       (RFunctionDef (RLam (RCase 0 (RVar 0) (RBBranch 0 (RDataCon 0 0 []) ∷ RBBranch 1 (RVar 0) ∷ []) tyNat0))) ∷ [])
    (dataNatRaw ∷ dataVecRaw 1 ∷ []) []

  instance
    @0 gAB : Globals
    gAB = SC.buildGlobals rs-EnvAB

opaque
  unfolding ScopeThings RScope
            SC.listToScope SC.listToRScope SC.singListScope SC.singListRScope
            SC.lookupList SC.lookupListR
            SC.scopeCheckNatIn SC.scopeCheckNatInGo SC.scopeCheckNatInR SC.scopeCheckNatInRGo
            SC.Scoped.ScopeCheckThings
            SC.Scoped.buildDefTab SC.Scoped.buildDataTab
            SC.Scoped.buildRecTab SC.Scoped.buildAllConTab
            SC.Scoped.lookupDefTab SC.Scoped.lookupDataTab
            SC.Scoped.lookupRecTab SC.Scoped.lookupAllConTab SC.Scoped.lookupConTab SC.Scoped.scopeZeros

  @0 sigAB-ok : ok (SC.Scoped.scopeCheckSignature rs-EnvAB)
  sigAB-ok = tt

  instance
    @0 sigAB : Signature {{gAB}}
    sigAB = extract (SC.Scoped.scopeCheckSignature rs-EnvAB) sigAB-ok

------------------------------------------------------------------------
-- GROUP A (N01–N08): Context Reordering Adversarial Properties

opaque
  unfolding ScopeThings RScope
            SC.listToScope SC.listToRScope SC.singListScope SC.singListRScope
            SC.lookupList SC.lookupListR
            SC.scopeCheckNatIn SC.scopeCheckNatInGo SC.scopeCheckNatInR SC.scopeCheckNatInRGo
            SC.Scoped.ScopeCheckThings
            SC.Scoped.buildDefTab SC.Scoped.buildDataTab
            SC.Scoped.buildRecTab SC.Scoped.buildAllConTab
            SC.Scoped.lookupDefTab SC.Scoped.lookupDataTab
            SC.Scoped.lookupRecTab SC.Scoped.lookupAllConTab SC.Scoped.lookupConTab SC.Scoped.scopeZeros
            sigAB extScope subExtScope subToSubst
            swapTwoLast swapHighest swapVars swapVarTerm swapVarListGo swapTopSubst swapPosSubst

  private
    @0 dNat : Globals.NameData gAB
    dNat = ⟨ "Nat" ⟩ (Zero ⟨ IsZero refl ⟩)
    @0 dVec : Globals.NameData gAB
    dVec = ⟨ "Vec" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)
    @0 cZero : Globals.NameDataCon gAB dNat
    cZero = ⟨ "zero" ⟩ (Zero ⟨ IsZeroR refl ⟩)
    @0 cSuc : Globals.NameDataCon gAB dNat
    cSuc = ⟨ "suc" ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)
    @0 tySet0S : ∀ {α} → Type {{gAB}} α
    tySet0S = El (STyp (TLSuc TLZero)) (TSort (STyp TLZero))
    @0 tyNatS : ∀ {α} → Type {{gAB}} α
    tyNatS = El (STyp TLZero) (TData dNat ⌈⌉ ⌈⌉)

  @0 ctxA-Dep : Context {{gAB}} (mempty ▸ "A" ▸ "x")
  ctxA-Dep = CtxExtend (CtxExtend CtxEmpty "A" tySet0S) "x" (El (STyp TLZero) (TVar (⟨ "A" ⟩ inHere)))

  @0 ctxA-Vec : Context {{gAB}} (mempty ▸ "A" ▸ "n" ▸ "v")
  ctxA-Vec = CtxExtend (CtxExtend (CtxExtend CtxEmpty "A" tySet0S) "n" tyNatS) "v"
               (El (STyp TLZero) (TData dVec (TSCons (TVar (⟨ "A" ⟩ (inThere inHere))) ⌈⌉)
                                             (TSCons (TVar (⟨ "n" ⟩ inHere)) ⌈⌉)))

  @0 ctxA-Let : Context {{gAB}} (mempty ▸ "n" ▸ "m")
  ctxA-Let = CtxLet (CtxExtend CtxEmpty "n" tyNatS) "m"
               (TDataCon {d = dNat} cSuc (TSCons (TVar (⟨ "n" ⟩ inHere)) ⌈⌉)) tyNatS

  @0 ctxA-Dep3 : Context {{gAB}} (mempty ▸ "A" ▸ "x" ▸ "n")
  ctxA-Dep3 = CtxExtend (CtxExtend (CtxExtend CtxEmpty "A" tySet0S) "x"
                (El (STyp TLZero) (TVar (⟨ "A" ⟩ inHere)))) "n" tyNatS

  @0 ctxA-Part3 : Context {{gAB}} (mempty ▸ "A" ▸ "b" ▸ "x")
  ctxA-Part3 = CtxExtend (CtxExtend (CtxExtend CtxEmpty "A" tySet0S) "b" tyNatS) "x"
                 (El (STyp TLZero) (TVar (⟨ "A" ⟩ (inThere inHere))))

  @0 resN01 : Bool
  resN01 = isNothing (swapTwoLast {{gAB}} ctxA-Dep)
  @0 resN02 : Bool
  resN02 = isNothing (swapTwoLast {{gAB}} ctxA-Vec)
  @0 resN03 : Bool
  resN03 = isNothing (swapTwoLast {{gAB}} ctxA-Let)
  @0 resN04 : Bool
  resN04 = isRightNothing (swapVars {{gAB}} ctxA-Dep3 (inThere inHere) (inThere (inThere inHere)))
  @0 resN05 : Bool
  resN05 = isRightNothing (swapVars {{gAB}} ctxA-Vec inHere (inThere (inThere inHere)))
  @0 resN06 : Bool
  resN06 = isNothing (swapVarTerm {{gAB}} ctxA-Vec (inThere inHere) (TVar (⟨ "v" ⟩ inHere)))
  @0 resN07 : Bool
  resN07 = isNothing (swapHighest {{gAB}} {{fl = Suc Zero}} ctxA-Part3 (inThere inHere))
  @0 resN08 : Bool
  resN08 = isNothing (discoverAdjacentSwap {{gAB}} ctxA-Dep)

  -- N01: Dependent adjacent swap `(A : Set₀, x : A)` rejected (`Nothing`)
  @0 neg01-dep-adjacent-swap : resN01 ≡ True
  neg01-dep-adjacent-swap = refl

  -- N02: Indexed dependent adjacent swap `(A : Set₀, n : Nat, v : Vec A n)` rejected (`Nothing`)
  @0 neg02-indexed-dep-swap : resN02 ≡ True
  neg02-indexed-dep-swap = refl

  -- N03: Let-bound dependency `(n : Nat, let m = suc n)` rejected (`Nothing`)
  @0 neg03-let-dep-swap : resN03 ≡ True
  neg03-let-dep-swap = refl

  -- N04: Multi-step move blocked by dependency on first binder `(A : Set₀, x : A, n : Nat)` moving `x` left across `A`
  @0 neg04-multi-move-dep-blocked : resN04 ≡ True
  neg04-multi-move-dep-blocked = refl

  -- N05: Moving indexed `v : Vec A n` left across `A` in `(A : Set₀, n : Nat, v : Vec A n)` rejected
  @0 neg05-move-vec-across-param : resN05 ≡ True
  neg05-move-vec-across-param = refl

  -- N06: `swapVarTerm` rejected when RHS depends on target (`n` vs `v : Vec A n`)
  @0 neg06-swapVarTerm-dep-blocked : resN06 ≡ True
  neg06-swapVarTerm-dep-blocked = refl

  -- N07: Partial multi-step move `(A : Set₀, b : Nat, x : A)` moving `x` across `A`:
  -- 1st swap (`x` past `b`) succeeds, 2nd swap (`x` past `A`) fails → `Nothing`
  @0 neg07-partial-multi-swap-blocked : resN07 ≡ True
  neg07-partial-multi-swap-blocked = refl

  -- N08: Proof-producing `discoverAdjacentSwap` rejects dependent pair `(A : Set₀, x : A)`
  @0 neg08-discoverAdjacentSwap-dep : resN08 ≡ True
  neg08-discoverAdjacentSwap-dep = refl

------------------------------------------------------------------------
-- GROUP B (N09–N20): Unification Adversarial & Fuel-Boundary Properties

opaque
  unfolding ScopeThings RScope
            SC.listToScope SC.listToRScope SC.singListScope SC.singListRScope
            SC.lookupList SC.lookupListR
            SC.scopeCheckNatIn SC.scopeCheckNatInGo SC.scopeCheckNatInR SC.scopeCheckNatInRGo
            SC.Scoped.ScopeCheckThings
            SC.Scoped.buildDefTab SC.Scoped.buildDataTab
            SC.Scoped.buildRecTab SC.Scoped.buildAllConTab
            SC.Scoped.lookupDefTab SC.Scoped.lookupDataTab
            SC.Scoped.lookupRecTab SC.Scoped.lookupAllConTab SC.Scoped.lookupConTab SC.Scoped.scopeZeros
            sigAB discoverIndexPlan

  private
    @0 dNatB : Globals.NameData gAB
    dNatB = ⟨ "Nat" ⟩ (Zero ⟨ IsZero refl ⟩)
    @0 cZeroB : Globals.NameDataCon gAB dNatB
    cZeroB = ⟨ "zero" ⟩ (Zero ⟨ IsZeroR refl ⟩)
    @0 cSucB : Globals.NameDataCon gAB dNatB
    cSucB = ⟨ "suc" ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)
    @0 tyNatB : ∀ {α} → Type {{gAB}} α
    tyNatB = El (STyp TLZero) (TData dNatB ⌈⌉ ⌈⌉)
    @0 tZeroB : ∀ {α} → Term {{gAB}} α
    tZeroB = TDataCon {d = dNatB} cZeroB ⌈⌉
    @0 tSucB : ∀ {α} → Term {{gAB}} α → Term {{gAB}} α
    tSucB u = TDataCon {d = dNatB} cSucB (TSCons u ⌈⌉)
    @0 eq1 : ∀ {α} → Term {{gAB}} α → Term {{gAB}} α → TelescopicEq {{gAB}} α (rbind "i" mempty)
    eq1 u v = TelEq (TSCons u ⌈⌉) (TSCons v ⌈⌉) (ExtendTel QOmega "i" tyNatB EmptyTel)

  @0 resN09 : Bool
  resN09 =
    let Γ = CtxExtend CtxEmpty "n" tyNatB
        e = eq1 tZeroB (tSucB (TVar (⟨ "n" ⟩ inHere)))
    in isJustConflict {{gAB}} {{sigAB}} (discoverIndexPlan {{gAB}} {{sigAB}} 2 Γ e)

  @0 resN10 : Bool
  resN10 =
    let Γ = CtxExtend CtxEmpty "n" tyNatB
        e = eq1 (tSucB (TVar (⟨ "n" ⟩ inHere))) tZeroB
    in isJustConflict {{gAB}} {{sigAB}} (discoverIndexPlan {{gAB}} {{sigAB}} 2 Γ e)

  @0 resN11 : Bool
  resN11 =
    let Γ = CtxExtend CtxEmpty "n" tyNatB
        e = eq1 (TVar (⟨ "n" ⟩ inHere)) (tSucB (TVar (⟨ "n" ⟩ inHere)))
    in isJustConflict {{gAB}} {{sigAB}} (discoverIndexPlan {{gAB}} {{sigAB}} 2 Γ e)

  @0 resN12 : Bool
  resN12 =
    let Γ = CtxExtend CtxEmpty "n" tyNatB
        e = eq1 (tSucB (TVar (⟨ "n" ⟩ inHere))) (TVar (⟨ "n" ⟩ inHere))
    in isJustConflict {{gAB}} {{sigAB}} (discoverIndexPlan {{gAB}} {{sigAB}} 2 Γ e)

  @0 resN13 : Bool
  resN13 =
    let Γ = CtxExtend CtxEmpty "n" tyNatB
        sn = tSucB (TVar (⟨ "n" ⟩ inHere))
        e = eq1 (TVar (⟨ "n" ⟩ inHere)) (tSucB sn)
    in isJustConflict {{gAB}} {{sigAB}} (discoverIndexPlan {{gAB}} {{sigAB}} 2 Γ e)

  @0 resN14a resN14b : Bool
  resN14a =
    let Γ = CtxExtend CtxEmpty "n" tyNatB
        fn = TApp (TDef (⟨ "f" ⟩ inHere)) (TVar (⟨ "n" ⟩ inHere))
        e = eq1 fn tZeroB
    in isNothing (discoverIndexPlan {{gAB}} {{sigAB}} 3 Γ e)
  resN14b =
    let Γ = CtxExtend CtxEmpty "n" tyNatB
        fn = TApp (TDef (⟨ "f" ⟩ inHere)) (TVar (⟨ "n" ⟩ inHere))
        e = eq1 fn tZeroB
    in isUnifyStuck {{gAB}} {{sigAB}} (runTCM (unify {{gAB}} {{fl = fuelOfNat 10}} Γ e) (MkTCEnv (sing sigAB) (fuelOfNat 10)))

  @0 resN15 : Bool
  resN15 =
    let Γ = CtxExtend (CtxExtend CtxEmpty "n" tyNatB) "m" tyNatB
        fn = TApp (TDef (⟨ "f" ⟩ inHere)) (TVar (⟨ "n" ⟩ (inThere inHere)))
        fm = TApp (TDef (⟨ "f" ⟩ inHere)) (TVar (⟨ "m" ⟩ inHere))
        e = eq1 fn fm
    in isUnifyStuck {{gAB}} {{sigAB}} (runTCM (unify {{gAB}} {{fl = fuelOfNat 10}} Γ e) (MkTCEnv (sing sigAB) (fuelOfNat 10)))

  @0 resN16 : Bool
  resN16 =
    let Γ = CtxExtend (CtxExtend CtxEmpty "n" tyNatB) "m" tyNatB
        fn = TApp (TDef (⟨ "f" ⟩ inHere)) (TVar (⟨ "n" ⟩ (inThere inHere)))
        sm = tSucB (TVar (⟨ "m" ⟩ inHere))
        e = eq1 fn sm
    in isNothing (discoverIndexPlan {{gAB}} {{sigAB}} 3 Γ e)

  @0 resN18a resN18b : Bool
  resN18a = isNothing (discoverIndexPlan {{gAB}} {{sigAB}} 0 CtxEmpty (TelEq TSNil TSNil EmptyTel))
  resN18b = isJustSolved {{gAB}} {{sigAB}} (discoverIndexPlan {{gAB}} {{sigAB}} 1 CtxEmpty (TelEq TSNil TSNil EmptyTel))

  @0 resN19a resN19b : Bool
  resN19a =
    let Γ = CtxExtend (CtxExtend CtxEmpty "n" tyNatB) "k" tyNatB
        e = eq1 (tSucB (TVar (⟨ "k" ⟩ inHere))) (tSucB (TVar (⟨ "n" ⟩ (inThere inHere))))
    in isNothing (discoverIndexPlan {{gAB}} {{sigAB}} 1 Γ e)
  resN19b =
    let Γ = CtxExtend (CtxExtend CtxEmpty "n" tyNatB) "k" tyNatB
        e = eq1 (tSucB (TVar (⟨ "k" ⟩ inHere))) (tSucB (TVar (⟨ "n" ⟩ (inThere inHere))))
    in isJustSolved {{gAB}} {{sigAB}} (discoverIndexPlan {{gAB}} {{sigAB}} 3 Γ e)

  @0 resN20 : Bool
  resN20 =
    let Γ = CtxLet CtxEmpty "n" tZeroB tyNatB
        e = eq1 (TVar (⟨ "n" ⟩ inHere)) tZeroB
    in isNothing (discoverIndexPlan {{gAB}} {{sigAB}} 3 Γ e)

  -- N09: Constructor clash `zero = suc n` → `SO_Conflict` (refutation, NOT stuck!)
  @0 neg09-clash-zero-suc : resN09 ≡ True
  neg09-clash-zero-suc = refl

  -- N10: Reverse constructor clash `suc n = zero` → `SO_Conflict`
  @0 neg10-clash-suc-zero : resN10 ≡ True
  neg10-clash-suc-zero = refl

  -- N11: Occurs-check cycle left `n = suc n` → `SO_Conflict`
  @0 neg11-cycle-left : resN11 ≡ True
  neg11-cycle-left = refl

  -- N12: Occurs-check cycle right `suc n = n` → `SO_Conflict`
  @0 neg12-cycle-right : resN12 ≡ True
  neg12-cycle-right = refl

  -- N13: Nested occurs-check cycle `n = suc (suc n)` → `SO_Conflict`
  @0 neg13-nested-cycle : resN13 ≡ True
  neg13-nested-cycle = refl

  -- N14: Stuck equation `f n = zero` → `discoverIndexPlan` returns `Nothing` and `unify` returns `UnifyStuck`
  @0 neg14-stuck-def-app : resN14a ≡ True × resN14b ≡ True
  neg14-stuck-def-app = refl , refl

  -- N15: Stuck equation `f n = f m` (distinct args under opaque `f`) → `UnifyStuck`
  @0 neg15-stuck-distinct-apps : resN15 ≡ True
  neg15-stuck-distinct-apps = refl

  -- N16: Non-constructor neutral `f n = suc m` → `discoverIndexPlan` returns `Nothing`
  @0 neg16-neutral-vs-con : resN16 ≡ True
  neg16-neutral-vs-con = refl

  -- N17: Two-dimensional fuel boundary: `unify` at `flRec = None` returns `UnifyStuck "unify: out of fuel"`
  -- while `flRec = More {{None}}` succeeds even at `flEnv = None`!
  @0 neg17-zero-rec-fuel-vs-one :
    (runTCM (unify {{gAB}} {{fl = None}} CtxEmpty (TelEq TSNil TSNil EmptyTel)) (MkTCEnv (sing sigAB) (fuelOfNat 5))
       ≡ Right (UnifyStuck "unify: out of fuel"))
    × (runTCM (unify {{gAB}} {{fl = More {{None}}}} CtxEmpty (TelEq TSNil TSNil EmptyTel)) (MkTCEnv (sing sigAB) None)
       ≡ Right (UnifySolved CtxEmpty UStepsNil))
  neg17-zero-rec-fuel-vs-one =
    done-zero-rec-fuel-stuck {{gAB}} {{sigAB}} (fuelOfNat 5) ,
    done-one-rec-fuel-ok {{gAB}} {{sigAB}} None None

  -- N18: `discoverIndexPlan 0` fails on empty equations, while `discoverIndexPlan 1` succeeds
  @0 neg18-discover-zero-fuel : resN18a ≡ True × resN18b ≡ True
  neg18-discover-zero-fuel = refl , refl

  -- N19: `discoverIndexPlan 1` insufficient for `suc k = suc n`, while fuel 3 succeeds
  @0 neg19-discover-insufficient-fuel : resN19a ≡ True × resN19b ≡ True
  neg19-discover-insufficient-fuel = refl , refl

  -- N20: `let`-bound variable on LHS cannot be eliminated (`checkIsCtxVar ≡ Nothing`) → `discoverIndexPlan ≡ Nothing`
  @0 neg20-let-bound-lhs-rejected : resN20 ≡ True
  neg20-let-bound-lhs-rejected = refl

------------------------------------------------------------------------
-- GROUP C (N21–N30): Dependent Branch Adversarial Properties

opaque
  unfolding ScopeThings RScope
            SC.listToScope SC.listToRScope SC.singListScope SC.singListRScope
            SC.lookupList SC.lookupListR
            SC.scopeCheckNatIn SC.scopeCheckNatInGo SC.scopeCheckNatInR SC.scopeCheckNatInRGo
            SC.Scoped.ScopeCheckThings

  -- N21: `RBAbsurd` on reachable `vnil` for unconstrained `Vec A n` rejected by `verify`
  @0 neg21-absurd-reachable-vnil :
    let rs = MkRawSignature
               (MkRawDefEntry "badVnil" QOmega
                  (tySet1 (RPi QOmega set0 (tySet0 (RPi QOmega tyNat0
                    (tySet0 (RPi QOmega (tySet0 (RData 1 (RVar 1 ∷ []) (RVar 0 ∷ []))) (tySet0 (RVar 2))))))))
                  (RFunctionDef (RLam (RLam (RLam (RCase 1 (RVar 0) (RBAbsurd 0 ∷ RBBranch 1 (RVar 1) ∷ []) (tySet0 (RVar 4)))))))
                ∷ [])
               (dataNatRaw ∷ dataVecRaw 1 ∷ []) []
    in isLeft (verify rs (fuelOfNat 20)) ≡ True
  neg21-absurd-reachable-vnil = refl

  -- N22: `RBAbsurd` on reachable `vcons` for `Vec A (suc n)` rejected by `verify`
  @0 neg22-absurd-reachable-vcons :
    let rs = MkRawSignature
               (MkRawDefEntry "badVcons" QOmega
                  (tySet1 (RPi QOmega set0 (tySet0 (RPi QOmega tyNat0
                    (tySet0 (RPi QOmega (tySet0 (RData 1 (RVar 1 ∷ []) (RDataCon 0 1 (RVar 0 ∷ []) ∷ []))) (tySet0 (RVar 2))))))))
                  (RFunctionDef (RLam (RLam (RLam (RCase 1 (RVar 0) (RBAbsurd 0 ∷ RBAbsurd 1 ∷ []) (tySet0 (RVar 4)))))))
                ∷ [])
               (dataNatRaw ∷ dataVecRaw 1 ∷ []) []
    in isLeft (verify rs (fuelOfNat 20)) ≡ True
  neg22-absurd-reachable-vcons = refl

  -- N23: `RBAbsurd` on reachable `fzero` for `Fin (suc n)` rejected by `verify`
  @0 neg23-absurd-reachable-fzero :
    let rs = MkRawSignature
               (MkRawDefEntry "badFzero" QOmega
                  (tySet0 (RPi QOmega tyNat0
                    (tySet0 (RPi QOmega (tySet0 (RData 1 [] (RDataCon 0 1 (RVar 0 ∷ []) ∷ []))) tyNat0))))
                  (RFunctionDef (RLam (RLam (RCase 1 (RVar 0) (RBAbsurd 0 ∷ RBBranch 1 (RVar 1) ∷ []) tyNat0))))
                ∷ [])
               (dataNatRaw ∷ dataFinRaw 1 ∷ []) []
    in isLeft (verify rs (fuelOfNat 20)) ≡ True
  neg23-absurd-reachable-fzero = refl

  -- N24: `RBAbsurd` on reachable `refl` for `Eq A x y` rejected by `verify`
  @0 neg24-absurd-reachable-refl :
    let rs = MkRawSignature
               (MkRawDefEntry "badRefl" QOmega
                  (tySet1 (RPi QOmega set0 (tySet0 (RPi QOmega (tySet0 (RVar 0))
                    (tySet0 (RPi QOmega (tySet0 (RVar 1))
                      (tySet0 (RPi QOmega (tySet0 (RData 0 (RVar 2 ∷ RVar 1 ∷ []) (RVar 0 ∷ []))) (tySet0 (RVar 3))))))))))
                  (RFunctionDef (RLam (RLam (RLam (RLam (RCase 0 (RVar 0) (RBAbsurd 0 ∷ []) (tySet0 (RVar 5))))))))
                ∷ [])
               (dataEqRaw ∷ []) []
    in isLeft (verify rs (fuelOfNat 20)) ≡ True
  neg24-absurd-reachable-refl = refl

  -- N25: Missing branch (1 branch for 2-constructor `Vec`) → permanent scope-check failure
  @0 neg25-missing-branch :
    let rs = MkRawSignature
               (MkRawDefEntry "missBr" QOmega
                  (tySet1 (RPi QOmega set0 (tySet0 (RPi QOmega tyNat0
                    (tySet0 (RPi QOmega (tySet0 (RData 1 (RVar 1 ∷ []) (RDataCon 0 1 (RVar 0 ∷ []) ∷ []))) (tySet0 (RVar 2))))))))
                  (RFunctionDef (RLam (RLam (RLam (RCase 1 (RVar 0) (RBBranch 1 (RVar 1) ∷ []) (tySet0 (RVar 4)))))))
                ∷ [])
               (dataNatRaw ∷ dataVecRaw 1 ∷ []) []
    in isLeft (SC.Scoped.scopeCheckSignature rs) ≡ True
  neg25-missing-branch = refl

  -- N26: Extra branch (3 branches for 2-constructor `Vec`) → permanent scope-check failure
  @0 neg26-extra-branch :
    let rs = MkRawSignature
               (MkRawDefEntry "extraBr" QOmega
                  (tySet1 (RPi QOmega set0 (tySet0 (RPi QOmega tyNat0
                    (tySet0 (RPi QOmega (tySet0 (RData 1 (RVar 1 ∷ []) (RDataCon 0 1 (RVar 0 ∷ []) ∷ []))) (tySet0 (RVar 2))))))))
                  (RFunctionDef (RLam (RLam (RLam (RCase 1 (RVar 0) (RBAbsurd 0 ∷ RBBranch 1 (RVar 1) ∷ RBAbsurd 0 ∷ []) (tySet0 (RVar 4)))))))
                ∷ [])
               (dataNatRaw ∷ dataVecRaw 1 ∷ []) []
    in isLeft (SC.Scoped.scopeCheckSignature rs) ≡ True
  neg26-extra-branch = refl

  -- N27: Swapped constructor tags (`RBBranch 1` then `RBAbsurd 0`) → permanent scope-check failure
  @0 neg27-swapped-branch-tags :
    let rs = MkRawSignature
               (MkRawDefEntry "swapBr" QOmega
                  (tySet1 (RPi QOmega set0 (tySet0 (RPi QOmega tyNat0
                    (tySet0 (RPi QOmega (tySet0 (RData 1 (RVar 1 ∷ []) (RDataCon 0 1 (RVar 0 ∷ []) ∷ []))) (tySet0 (RVar 2))))))))
                  (RFunctionDef (RLam (RLam (RLam (RCase 1 (RVar 0) (RBBranch 1 (RVar 1) ∷ RBAbsurd 0 ∷ []) (tySet0 (RVar 4)))))))
                ∷ [])
               (dataNatRaw ∷ dataVecRaw 1 ∷ []) []
    in isLeft (SC.Scoped.scopeCheckSignature rs) ≡ True
  neg27-swapped-branch-tags = refl

  -- N28: Wrong branch body type after unification (`vtail` returning `x : A` instead of `xs' : Vec A n`) → rejected by `verify`
  @0 neg28-wrong-branch-body-type :
    let rs = MkRawSignature
               (MkRawDefEntry "badVTailBody" QOmega
                  (tySet1 (RPi QOmega set0 (tySet0 (RPi QOmega tyNat0
                    (tySet0 (RPi QOmega (tySet0 (RData 1 (RVar 1 ∷ []) (RDataCon 0 1 (RVar 0 ∷ []) ∷ [])))
                      (tySet0 (RData 1 (RVar 2 ∷ []) (RVar 1 ∷ [])))))))))
                  (RFunctionDef (RLam (RLam (RLam (RCase 1 (RVar 0) (RBAbsurd 0 ∷ RBBranch 1 (RVar 1) ∷ [])
                    (tySet0 (RData 1 (RVar 4 ∷ []) (RVar 3 ∷ []))))))))
                ∷ [])
               (dataNatRaw ∷ dataVecRaw 1 ∷ []) []
    in isLeft (verify rs (fuelOfNat 20)) ≡ True
  neg28-wrong-branch-body-type = refl

  -- N29: Wrong motive return type (`vtail` with motive `Vec A (suc n)` instead of `Vec A n`) → rejected by `verify`
  @0 neg29-wrong-motive-type :
    let rs = MkRawSignature
               (MkRawDefEntry "badVTailMotive" QOmega
                  (tySet1 (RPi QOmega set0 (tySet0 (RPi QOmega tyNat0
                    (tySet0 (RPi QOmega (tySet0 (RData 1 (RVar 1 ∷ []) (RDataCon 0 1 (RVar 0 ∷ []) ∷ [])))
                      (tySet0 (RData 1 (RVar 2 ∷ []) (RVar 1 ∷ [])))))))))
                  (RFunctionDef (RLam (RLam (RLam (RCase 1 (RVar 0) (RBAbsurd 0 ∷ RBBranch 1 (RVar 0) ∷ [])
                    (tySet0 (RData 1 (RVar 4 ∷ []) (RDataCon 0 1 (RVar 3 ∷ []) ∷ []))))))))
                ∷ [])
               (dataNatRaw ∷ dataVecRaw 1 ∷ []) []
    in isLeft (verify rs (fuelOfNat 20)) ≡ True
  neg29-wrong-motive-type = refl

  -- N30: `RBAbsurd` on non-indexed `Nat` (`zero` absurd) → rejected by `verify`
  @0 neg30-absurd-non-indexed-nat :
    let rs = MkRawSignature
               (MkRawDefEntry "badNatAbsurd" QOmega
                  (tySet0 (RPi QOmega tyNat0 tyNat0))
                  (RFunctionDef (RLam (RCase 0 (RVar 0) (RBAbsurd 0 ∷ RBBranch 1 (RVar 0) ∷ []) tyNat0)))
                ∷ [])
               (dataNatRaw ∷ []) []
    in isLeft (verify rs (fuelOfNat 20)) ≡ True
  neg30-absurd-non-indexed-nat = refl

------------------------------------------------------------------------
-- GROUP D (N31–N40): Indexed Program & Termination Adversarial Properties

opaque
  unfolding ScopeThings RScope
            SC.listToScope SC.listToRScope SC.singListScope SC.singListRScope
            SC.lookupList SC.lookupListR
            SC.scopeCheckNatIn SC.scopeCheckNatInGo SC.scopeCheckNatInR SC.scopeCheckNatInRGo
            SC.Scoped.ScopeCheckThings

  -- N31: Ill-typed `vhead` accepting `Vec A zero` with `RBAbsurd 1`? No, accepting `Vec A zero` returning `A` with `RBAbsurd 0`
  @0 neg31-illtyped-vhead-zero :
    let rs = MkRawSignature
               (MkRawDefEntry "badVHeadZero" QOmega
                  (tySet1 (RPi QOmega set0
                    (tySet0 (RPi QOmega (tySet0 (RData 1 (RVar 0 ∷ []) (RDataCon 0 0 [] ∷ []))) (tySet0 (RVar 1))))))
                  (RFunctionDef (RLam (RLam (RCase 1 (RVar 0) (RBAbsurd 0 ∷ RBAbsurd 1 ∷ []) (tySet0 (RVar 3))))))
                ∷ [])
               (dataNatRaw ∷ dataVecRaw 1 ∷ []) []
    in isLeft (verify rs (fuelOfNat 20)) ≡ True
  neg31-illtyped-vhead-zero = refl

  -- N32: Ill-typed `vtail` claiming return type `Vec A (suc n)` while returning tail `xs' : Vec A n`
  @0 neg32-illtyped-vtail-length :
    let rs = MkRawSignature
               (MkRawDefEntry "badVTailLen" QOmega
                  (tySet1 (RPi QOmega set0 (tySet0 (RPi QOmega tyNat0
                    (tySet0 (RPi QOmega (tySet0 (RData 1 (RVar 1 ∷ []) (RDataCon 0 1 (RVar 0 ∷ []) ∷ [])))
                      (tySet0 (RData 1 (RVar 2 ∷ []) (RDataCon 0 1 (RVar 1 ∷ []) ∷ [])))))))))
                  (RFunctionDef (RLam (RLam (RLam (RCase 1 (RVar 0) (RBAbsurd 0 ∷ RBBranch 1 (RVar 0) ∷ [])
                    (tySet0 (RData 1 (RVar 4 ∷ []) (RDataCon 0 1 (RVar 3 ∷ []) ∷ []))))))))
                ∷ [])
               (dataNatRaw ∷ dataVecRaw 1 ∷ []) []
    in isLeft (verify rs (fuelOfNat 20)) ≡ True
  neg32-illtyped-vtail-length = refl

  -- N33: Ill-typed `vmap` returning `Vec A n` instead of `Vec B n`
  @0 neg33-illtyped-vmap-elem :
    let rs = MkRawSignature
               (MkRawDefEntry "badVMap" QOmega
                  (tySet1 (RPi QOmega set0 (tySet1 (RPi QOmega set0
                    (tySet0 (RPi QOmega (tySet0 (RPi QOmega (tySet0 (RVar 1)) (tySet0 (RVar 1))))
                      (tySet0 (RPi QOmega tyNat0
                        (tySet0 (RPi QOmega (tySet0 (RData 1 (RVar 3 ∷ []) (RVar 0 ∷ [])))
                          (tySet0 (RData 1 (RVar 4 ∷ []) (RVar 1 ∷ [])))))))))))))
                  (RFunctionDef (RLam (RLam (RLam (RLam (RLam
                    (RCase 1 (RVar 0)
                      (RBBranch 0 (RDataCon 1 0 [])
                       ∷ RBBranch 1 (RDataCon 1 1 (RVar 2 ∷ RApp (RVar 5) (RVar 1)
                                      ∷ RApp (RApp (RApp (RApp (RApp (RDef 0) (RVar 7)) (RVar 6)) (RVar 5)) (RVar 2)) (RVar 0) ∷ []))
                       ∷ [])
                      (tySet0 (RData 1 (RVar 6 ∷ []) (RVar 1 ∷ []))))))))))
                ∷ [])
               (dataNatRaw ∷ dataVecRaw 1 ∷ []) []
    in isLeft (verify rs (fuelOfNat 20)) ≡ True
  neg33-illtyped-vmap-elem = refl

  -- N34: Ill-typed `vlookup` returning `k : Nat` instead of `x : A` in `vcons` + `fzero`
  @0 neg34-illtyped-vlookup-body :
    let rs = MkRawSignature
               (MkRawDefEntry "badVLookup" QOmega
                  (tySet1 (RPi QOmega set0 (tySet0 (RPi QOmega tyNat0
                    (tySet0 (RPi QOmega (tySet0 (RData 2 (RVar 1 ∷ []) (RVar 0 ∷ [])))
                      (tySet0 (RPi QOmega (tySet0 (RData 1 [] (RVar 1 ∷ []))) (tySet0 (RVar 3))))))))))
                  (RFunctionDef (RLam (RLam (RLam (RLam
                    (RCase 2 (RVar 1)
                      (RBBranch 0 (RCase 1 (RVar 0) (RBAbsurd 0 ∷ RBAbsurd 1 ∷ []) (tySet0 (RVar 5)))
                       ∷ RBBranch 1
                           (RCase 1 (RVar 3)
                             (RBBranch 0 (RVar 3)
                              ∷ RBBranch 1 (RApp (RApp (RApp (RApp (RDef 0) (RVar 8)) (RVar 4)) (RVar 2)) (RVar 0))
                              ∷ [])
                             (tySet0 (RVar 8)))
                       ∷ [])
                      (tySet0 (RVar 5))))))))
                ∷ [])
               (dataNatRaw ∷ dataFinRaw 1 ∷ dataVecRaw 2 ∷ []) []
    in isLeft (verify rs (fuelOfNat 30)) ≡ True
  neg34-illtyped-vlookup-body = refl

  -- N35: Non-terminating `vecToList` (well-typed, calls `vecToList A n xs` on unchanged `xs`!) → rejected by termination!
  @0 neg35-nonterm-vecToList :
    let rs = MkRawSignature
               (MkRawDefEntry "loopVTL" QOmega
                  (tySet1 (RPi QOmega set0 (tySet0 (RPi QOmega tyNat0
                    (tySet0 (RPi QOmega (tySet0 (RData 2 (RVar 1 ∷ []) (RVar 0 ∷ [])))
                      (tySet0 (RData 1 (RVar 2 ∷ []) []))))))))
                  (RFunctionDef (RLam (RLam (RLam
                    (RCase 2 (RVar 0)
                      (RBBranch 0 (RDataCon 1 0 [])
                       ∷ RBBranch 1 (RDataCon 1 1 (RVar 1 ∷ RApp (RApp (RApp (RDef 0) (RVar 5)) (RVar 4)) (RVar 3) ∷ []))
                       ∷ [])
                      (tySet0 (RData 1 (RVar 4 ∷ []) [])))))))
                ∷ [])
               (dataNatRaw ∷ dataListRaw 1 ∷ dataVecRaw 2 ∷ []) []
    in verify rs (fuelOfNat 20) ≡ Left "termination check failed: non-terminating recursive call cycle detected"
  neg35-nonterm-vecToList = refl

  -- N36: Non-terminating `vlookup` (well-typed, calls `vlookup A (suc k) xs i` on unchanged `xs` and `i`!) → rejected by termination!
  @0 neg36-nonterm-vlookup :
    let rs = MkRawSignature
               (MkRawDefEntry "loopVLookup" QOmega
                  (tySet1 (RPi QOmega set0 (tySet0 (RPi QOmega tyNat0
                    (tySet0 (RPi QOmega (tySet0 (RData 2 (RVar 1 ∷ []) (RVar 0 ∷ [])))
                      (tySet0 (RPi QOmega (tySet0 (RData 1 [] (RVar 1 ∷ []))) (tySet0 (RVar 3))))))))))
                  (RFunctionDef (RLam (RLam (RLam (RLam
                    (RCase 2 (RVar 1)
                      (RBBranch 0 (RCase 1 (RVar 0) (RBAbsurd 0 ∷ RBAbsurd 1 ∷ []) (tySet0 (RVar 5)))
                       ∷ RBBranch 1
                           (RCase 1 (RVar 3)
                             (RBBranch 0 (RVar 2)
                              ∷ RBBranch 1 (RApp (RApp (RApp (RApp (RDef 0) (RVar 8)) (RVar 7)) (RVar 6)) (RVar 5))
                              ∷ [])
                             (tySet0 (RVar 8)))
                       ∷ [])
                      (tySet0 (RVar 5))))))))
                ∷ [])
               (dataNatRaw ∷ dataFinRaw 1 ∷ dataVecRaw 2 ∷ []) []
    in verify rs (fuelOfNat 30) ≡ Left "termination check failed: non-terminating recursive call cycle detected"
  neg36-nonterm-vlookup = refl

  -- N37: Non-terminating `weakenFin` (well-typed, calls `weakenFin n i` on unchanged `i`!) → rejected by termination!
  @0 neg37-nonterm-weakenFin :
    let rs = MkRawSignature
               (MkRawDefEntry "loopWF" QOmega
                  (tySet0 (RPi QOmega tyNat0
                    (tySet0 (RPi QOmega (tySet0 (RData 1 [] (RVar 0 ∷ [])))
                      (tySet0 (RData 1 [] (RDataCon 0 1 (RVar 1 ∷ []) ∷ [])))))))
                  (RFunctionDef (RLam (RLam
                    (RCase 1 (RVar 0)
                      (RBBranch 0 (RDataCon 1 0 (RDataCon 0 1 (RVar 0 ∷ []) ∷ []))
                       ∷ RBBranch 1 (RApp (RApp (RDef 0) (RVar 3)) (RVar 2))
                       ∷ [])
                      (tySet0 (RData 1 [] (RDataCon 0 1 (RVar 1 ∷ []) ∷ [])))))))
                ∷ [])
               (dataNatRaw ∷ dataFinRaw 1 ∷ []) []
    in verify rs (fuelOfNat 20) ≡ Left "termination check failed: non-terminating recursive call cycle detected"
  neg37-nonterm-weakenFin = refl

  -- N38: Ill-scoped indexed program (out-of-bounds `RVar 99` in branch) → permanent scope failure & recognizer returns `Nothing`
  @0 neg38-illscoped-indexed :
    let rs = MkRawSignature
               (MkRawDefEntry "badScope" QOmega
                  (tySet1 (RPi QOmega set0 (tySet0 (RPi QOmega tyNat0
                    (tySet0 (RPi QOmega (tySet0 (RData 1 (RVar 1 ∷ []) (RVar 0 ∷ []))) (tySet0 (RVar 2))))))))
                  (RFunctionDef (RLam (RLam (RLam (RCase 1 (RVar 0) (RBAbsurd 0 ∷ RBBranch 1 (RVar 99) ∷ []) (tySet0 (RVar 4)))))))
                ∷ [])
               (dataNatRaw ∷ dataVecRaw 1 ∷ []) []
    in isLeft (SC.Scoped.scopeCheckSignature rs) ≡ True
       × isNothing (recognizeRawSignatureScoped rs) ≡ True
  neg38-illscoped-indexed = refl , refl

  -- N39: Ill-typed `vecCast` (returns `xs : Vec A m` directly as `Vec A n` without eliminating `Eq Nat m n`) → rejected by `verify`
  @0 neg39-illtyped-vecCast :
    let rs = MkRawSignature
               (MkRawDefEntry "badVecCast" QOmega
                  (tySet1 (RPi QOmega set0 (tySet0 (RPi QOmega tyNat0 (tySet0 (RPi QOmega tyNat0
                    (tySet0 (RPi QOmega (tySet0 (RData 1 (RData 0 [] [] ∷ RVar 1 ∷ []) (RVar 0 ∷ [])))
                      (tySet0 (RPi QOmega (tySet0 (RData 2 (RVar 3 ∷ []) (RVar 2 ∷ [])))
                        (tySet0 (RData 2 (RVar 4 ∷ []) (RVar 2 ∷ [])))))))))))))
                  (RFunctionDef (RLam (RLam (RLam (RLam (RLam (RVar 0)))))))
                ∷ [])
               (dataNatRaw ∷ dataEqRaw ∷ dataVecRaw 2 ∷ []) []
    in isLeft (verify rs (fuelOfNat 20)) ≡ True
  neg39-illtyped-vecCast = refl

  -- N40: Low-fuel failure vs higher-fuel success on `rs-VAppend`:
  -- `fuelOfNat 20` fails with `"typechecker out of fuel"`, while `fuelOfNat 30` succeeds!
  @0 neg40-low-fuel-vs-high-fuel-vappend :
    (either (λ e → Just e) (λ _ → Nothing) (verify rs-VAppend (fuelOfNat 20)) ≡ Just "typechecker out of fuel")
    × (isRight (verify rs-VAppend (fuelOfNat 30)) ≡ True)
  neg40-low-fuel-vs-high-fuel-vappend = refl , refl
