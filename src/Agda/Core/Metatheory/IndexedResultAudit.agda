{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Haskell.Prim.Maybe using (maybe)
open import Agda.Core.Raw
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
open import Agda.Core.Rules.Typing
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.TCM.TCM using (TCM; runTCM; MkTCEnv)
open import Agda.Core.Metatheory.AuditSupport using (fuel; extract; ok)
open import Agda.Core.Metatheory.ErasureCorrectness using (EvalC; EvalC-det; EvCCaseBranch; EvCAnn; EvCDataCon; EvCData; EvCAppBeta; EvCDefSome; EvCLam)
import Agda.Core.Metatheory.IndexedResults as IR
import Agda.Core.Metatheory.OpenIndexedCalls as OI
import Agda.Core.Metatheory.TypedSubstitution as TS
import Agda.Core.Metatheory.CheckedReduction as SR
open import Agda.Core.Metatheory.ConversionConfluence using (subId-nil; substType-renameTop-closed)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (weaken-dataConstructorType; weaken-instConIndTel)
open import Agda.Core.Metatheory.CoreSubjectReduction using (subst-caseReturnType; ctxSubst-cons-extend; substType-SNil-id; ctxSubst-empty)

open import Agda.Core.Rules.Conversion using (CType; CSortRefl; CTData; CSNil; CSCons; CRedR; CRefl)
open import Agda.Core.Metatheory.ConversionSubst using (evalC-reduces)
import Agda.Core.Metatheory.IntrinsicInversion as Inv
open import Agda.Core.Rules.Intrinsic using (_⊢ⁱ_∶_)
open import Agda.Core.Metatheory.IntrinsicUniverses using (level-kind)
import Agda.Core.Metatheory.IntrinsicLets as L
import Agda.Core.Metatheory.IntrinsicSubstitution as IS
import Agda.Core.Metatheory.StructuralSubstitution as S
import Agda.Core.Metatheory.ConstructorCalls as U
import Agda.Core.Metatheory.IntrinsicCases as IC

module Agda.Core.Metatheory.IndexedResultAudit where

-- box : (n : N) → Box n
-- pack n = box n
private
  set0 = RSTyp RLZero
  nat = REl set0 (RData 0 [] [])
  ty = REl set0 (RPi QOmega nat (REl set0 (RData 1 [] (RVar 0 ∷ []))))
  rs = MkRawSignature
    (MkRawDefEntry "pack" QOmega ty (RFunctionDef (RLam (RDataCon 1 0 (RVar 0 ∷ [])))) ∷ [])
    (MkRawDataEntry "N" set0 [] []
      (MkRawConEntry "z" [] [] ∷ MkRawConEntry "s" ((QOmega , nat) ∷ []) [] ∷ []) ∷
     MkRawDataEntry "Box" set0 [] ((QOmega , nat) ∷ [])
      (MkRawConEntry "box" ((QOmega , nat) ∷ []) (RVar 0 ∷ []) ∷ []) ∷ []) []
  open SC.Scoped rs
  instance
    @0 ig : Globals
    ig = buildGlobals rs
  open module @0 G = Globals ig

opaque
  unfolding ScopeThings RScope ScopeCheckThings SC.listToRScope
  instance
    @0 sig : Signature
    sig = extract scopeCheckSignature tt

  @0 checked : WfFullSignature sig
  checked = snd (extract (checkRawSignature (fuel 24)) tt)

  @0 accepted : checkRawSignature (fuel 24) ≡ Right (sig , checked)
  accepted = refl

  @0 pack : NameIn defScope
  pack = ⟨ "pack" ⟩ (Zero ⟨ IsZero refl ⟩)

  @0 N Box : NameData
  N = ⟨ "N" ⟩ (Zero ⟨ IsZero refl ⟩)
  Box = ⟨ "Box" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)

  @0 box : NameDataCon Box
  box = ⟨ "box" ⟩ (Zero ⟨ IsZeroR refl ⟩)

  @0 z s : NameDataCon N
  z = ⟨ "z" ⟩ (Zero ⟨ IsZeroR refl ⟩)
  s = ⟨ "s" ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)

module @0 A = IR.Checked rs {{sig}} (fuel 24) checked accepted
module @0 C = A.C
module @0 D = C.D
module @0 I = C.In pack
module @0 X = A.At Box

opaque
  unfolding ScopeThings RScope ScopeCheckThings SC.listToRScope sig checked pack Box N z s box
    extScope extendSizeEnvR lookupSizeEnv rScopeVars D.lookupTag D.push D.infer D.inspect D.check-fields D.check-arms TS.run
    I.inspect I.children I.arms I.arguments C.closed C.closed-args C.closed-fields
    A.P.wfFullSig-defs A.P.lookupWfDefTab subId-nil substType-renameTop-closed
    subst-caseReturnType ctxSubst-cons-extend substType-SNil-id ctxSubst-empty
    weaken-dataConstructorType weaken-instConIndTel

  @0 certified : C.Total
  certified = extract (maybe (Left "pack not recognized") Right C.certify) tt

  @0 numeral : Nat → Term mempty
  numeral zero = TDataCon {d = N} z TSNil
  numeral (suc n) = TDataCon {d = N} s (TSCons (numeral n) TSNil)

  @0 nat-ok : ∀ n → D.Tree (Just N) (numeral n) n
  nat-ok zero = D.node EvCDataCon D.nil
  nat-ok (suc n) = D.node EvCDataCon (D.cons (nat-ok n) D.nil)

  @0 call : Nat → Term mempty
  call n = TApp (TDef pack) (numeral n)

  @0 finite : ∀ n → D.Value (Just Box) (call n)
  finite n = certified pack (numeral n ∷ []) (C.B.cons (n , nat-ok n) C.B.nil)

  @0 index : Nat → TermS mempty (dataIxScope Box)
  index n = TSCons (numeral n) TSNil

  @0 pars : TermS mempty (dataParScope Box)
  pars = TSNil

  @0 target : Nat → Type mempty
  target n = El (STyp TLZero) (TData Box pars (index n))

  @0 checked-one : X.Indexed (call 1) (target 1) pars (index 1)
  checked-one = extract (runTCM (X.check certified (fuel 24) (call 1) (STyp TLZero) pars (index 1))
    (MkTCEnv (sing sig) (fuel 32))) tt

  @0 inferred-one : A.Inferred (call 1)
  inferred-one = extract (runTCM (A.infer certified (fuel 24) (call 1))
    (MkTCEnv (sing sig) (fuel 32))) tt

  @0 wrong-index : ok (runTCM (X.check certified (fuel 24) (call 1) (STyp TLZero) pars (index 0))
    (MkTCEnv (sing sig) (fuel 32))) → ⊥
  wrong-index ()

  -- The general bridge can also be used without running validation at
  -- each numeral. Exhibit the dependent application and its beta trace.
  @0 natural : Type mempty
  natural = El (STyp TLZero) (TData N TSNil TSNil)

  @0 number : ∀ n → CtxEmpty ⊢ numeral n ∶ natural
  number zero = TyDataCon {d = N} {c = z} {pars = TSNil} TyNil
  number (suc n) = TyDataCon {d = N} {c = s} {pars = TSNil} (TyCons (number n) TyNil)

  @0 at-index : Term mempty → TermS mempty (dataIxScope Box)
  at-index t = TSCons t TSNil

  @0 box-type : Term mempty → Type mempty
  box-type t = El (STyp TLZero) (TData Box pars (at-index t))

  @0 packed : Term mempty → Term mempty
  packed t = TDataCon {d = Box} box (TSCons t TSNil)

  @0 preserved : ∀ t → CtxEmpty ⊢ t ∶ natural →
    SR.Preserved (TApp (TDef pack) t) (box-type t)
  preserved t p = SR.certified
    (TyData {d = Box} TyNil (TyCons p TyNil))
    (TyApp (TyDef {f = pack}) p)
    (packed t) (EvCAppBeta (EvCDefSome refl EvCLam) EvCDataCon)
    (TyDataCon {d = Box} {c = box} {pars = pars} (TyCons p TyNil))

  @0 all-inputs : ∀ t → CtxEmpty ⊢ t ∶ natural → D.Value (Just N) t →
    X.Indexed (TApp (TDef pack) t) (box-type t) pars (at-index t)
  all-inputs t p v = X.connect (certified pack (t ∷ []) (C.B.cons v C.B.nil)) (preserved t p) EvCData

  @0 all-indices : ∀ n → X.Indexed (call n) (target n) pars (index n)
  all-indices n = all-inputs (numeral n) (number n) (n , nat-ok n)

  @0 trace : D.Value (Just Box) (call 1)
  trace = 2 , D.node (EvCAppBeta (EvCDefSome refl EvCLam) EvCDataCon)
    (D.cons (nat-ok 1) D.nil)

  @0 replayed-one : X.Indexed (call 1) (target 1) pars (index 1)
  replayed-one = extract (runTCM
    (X.replay trace (TyApp (TyDef {f = pack}) (number 1) , TyData {d = Box} TyNil (TyCons (number 1) TyNil)) EvCData)
    (MkTCEnv (sing sig) (fuel 32))) tt

module @0 P = OI.Whole.At rs {{sig}} (fuel 24) checked accepted Box using (prepare; check; specialize)
module @0 Search = OI.Whole.O.Search rs {{sig}} (fuel 24) checked accepted certified

opaque
  unfolding ScopeThings RScope ScopeCheckThings SC.listToRScope sig checked pack Box N z s box
    extScope extendSizeEnvR lookupSizeEnv rScopeVars D.lookupTag D.push D.infer D.inspect D.check-fields D.check-arms TS.run
    I.inspect I.children I.arms I.arguments Search.inspect Search.arguments Search.fields Search.arms
    A.P.wfFullSig-defs A.P.lookupWfDefTab subId-nil substType-renameTop-closed
    subst-caseReturnType ctxSubst-cons-extend substType-SNil-id ctxSubst-empty
    weaken-dataConstructorType weaken-instConIndTel numeral pars index target natural call box-type at-index

  @0 tags : D.Env (mempty ▸ "i")
  tags = D.add (Just N) D.none

  @0 expression : Term (mempty ▸ "i")
  expression = TApp (TDef pack) (TDataCon {d = N} s
    (TSCons (TVar (⟨ "i" ⟩ inHere)) TSNil))

  @0 plan : D.Expr tags (Just Box) expression
  plan = extract (maybe (Left "open pack failed") Right (P.prepare (fuel 4) tags expression)) tt

  @0 assignment : Nat → Subst (mempty ▸ "i") mempty
  assignment n = SNil ▹ "i" ↦ numeral n

  @0 inputs : ∀ n → D.Inputs tags (assignment n)
  inputs n (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) = n , nat-ok n

  @0 all-shifted : ∀ n → X.Indexed (call (suc n)) (target (suc n)) pars (index (suc n))
  all-shifted n = X.connect (plan (assignment n) (inputs n))
    (preserved (numeral (suc n)) (number (suc n))) EvCData

  @0 try-index : ∀ n i → TCM (X.Indexed (call (suc n)) (target i) pars (index i))
  try-index n i = P.check {δ = tags} {e = expression} plan (assignment n)
    (inputs n) (fuel 24) (STyp TLZero) pars (index i)

  @0 shifted-two : X.Indexed (call 2) (target 2) pars (index 2)
  shifted-two = extract (runTCM (try-index 1 2) (MkTCEnv (sing sig) (fuel 32))) tt

  @0 stale-index : ok (runTCM (try-index 1 1) (MkTCEnv (sing sig) (fuel 32))) → ⊥
  stale-index ()

opaque
  unfolding ScopeThings RScope ScopeCheckThings SC.listToRScope sig checked pack Box N z s box
    subExtScope extScope numeral pars index target natural call box-type at-index expression tags
    subId-nil substType-SNil-id weaken-dataConstructorType weaken-instConIndTel

  @0 formal : Term (mempty ▸ "x")
  formal = TVar (⟨ "x" ⟩ inHere)

  @0 codomain : Type (mempty ▸ "x")
  codomain = El levelSort (TData Box TSNil (TSCons formal TSNil))

  @0 open-box : Term (mempty ▸ "x")
  open-box = TDataCon {d = Box} box (TSCons formal TSNil)

  @0 body-stable : L.Stable (CtxExtend CtxEmpty "x" natural)
    open-box codomain
  body-stable = S.derive {Γ = CtxExtend CtxEmpty "x" natural} {u = open-box} 2 (TyDataCon {d = Box} {c = box} {pars = TSNil} (TyCons TyTVar TyNil))
    ((λ _ → level-kind) , S.prepare 1 (TyCons TyTVar TyNil) (tt , tt) ,
      (TyNil , tt) , tt , tt)

  @0 ctx : Context (mempty ▸ "i")
  ctx = CtxExtend CtxEmpty "i" natural

  @0 shifted : Term (mempty ▸ "i")
  shifted = TDataCon {d = N} s (TSCons (TVar (⟨ "i" ⟩ inHere)) TSNil)

  @0 arg-stable : L.Stable ctx shifted (substType SNil natural)
  arg-stable = S.derive {Γ = ctx} {u = shifted} 2 (TyDataCon {d = N} {c = s} {pars = TSNil} (TyCons TyTVar TyNil))
    ((λ _ → level-kind) , S.prepare 0 TyNil tt , (TyNil , tt) , tt , tt)

  @0 specialize-pack : (θ : Subst (mempty ▸ "i") mempty) →
    L.Env θ ctx CtxEmpty → D.Inputs tags θ →
    X.Indexed (substTerm θ expression) (box-type (substTerm θ shifted))
      pars (at-index (substTerm θ shifted))
  specialize-pack = P.specialize {Γ = ctx} {δ = tags} {e = expression}
    plan levelSort TSNil (TSCons shifted TSNil) (W.instantiate {Γ = ctx} shifted arg-stable)
    where
    module @0 W = U.Unary pack "x" natural codomain {k = levelSort} {q = QOmega}
      refl {d = Box} box (TSCons formal TSNil) refl body-stable

  @0 step : Term mempty → Term mempty
  step t = TDataCon {d = N} s (TSCons t TSNil)

  @0 shifted-input : ∀ t → CtxEmpty ⊢ⁱ t ∶ natural → D.Value (Just N) t →
    X.Indexed (TApp (TDef pack) (step t)) (box-type (step t)) pars (at-index (step t))
  shifted-input t p v = specialize-pack (SNil ▹ "i" ↦ t)
    (L.extend {x = "i"} {σ = SNil} {Γ = CtxEmpty} {a = natural} L.empty p)
    (λ where (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) → v)

  -- The field evaluates to zero, but the result index retains the annotation.
  @0 annotated : Term mempty
  annotated = TAnn (numeral 0) natural

  @0 annotated-typed : CtxEmpty ⊢ⁱ annotated ∶ natural
  annotated-typed = S.derive {Γ = CtxEmpty} {u = annotated} 2
    (TyAnn TyLZero (TyData {d = N} TyNil TyNil) (TyDataCon {d = N} {c = z} {pars = TSNil} TyNil))
    (tt , ((λ _ → level-kind) , tt , tt) ,
      (λ _ → level-kind) , S.prepare 0 TyNil tt , (TyNil , tt) , tt)
    {σ = SNil} L.empty

  @0 shifted-annotation : X.Indexed (TApp (TDef pack) (step annotated))
    (box-type (step annotated)) pars (at-index (step annotated))
  shifted-annotation = shifted-input annotated annotated-typed
    (0 , D.node (EvCAnn EvCDataCon) D.nil)

-- Match n with z ↦ box z | s j ↦ box (s j), returning Box n.
opaque
  unfolding ScopeThings RScope ScopeCheckThings SC.listToRScope sig checked pack Box N z s box
    subExtScope extScope numeral pars index target natural call box-type at-index expression tags
    subId-nil substType-SNil-id weaken-dataConstructorType weaken-instConIndTel
    ctx shifted step annotated packed G.AllNameCon arg-stable formal codomain

  @0 motive : ∀ {@0 α} → Type (α ◂▸ dataIxScope N ▸ "n")
  motive = El levelSort (TData Box TSNil (TSCons (TVar (⟨ "n" ⟩ inHere)) TSNil))

  @0 on-zero : ∀ {@0 α} → Term (α ◂▸ dataFieldScope z)
  on-zero = TDataCon {d = Box} box (TSCons (TDataCon {d = N} z TSNil) TSNil)

  @0 on-step : ∀ {@0 α} → Term (α ◂▸ dataFieldScope s)
  on-step = TDataCon {d = Box} box (TSCons (TDataCon {d = N} s
    (TSCons (TVar (⟨ "f" ⟩ inHere)) TSNil)) TSNil)

  @0 arms : ∀ {@0 α} → Branches α N (AllNameCon N)
  arms = BsCons (BBranch (sing z) (sing (dataFieldScope {d = N} z)) on-zero)
    (BsCons (BBranch (sing s) (sing (dataFieldScope {d = N} s)) on-step) BsNil)

  @0 match : ∀ {@0 α} → Term α → Term α
  match t = TCase {x = "n"} N (sing (dataIxScope N)) t arms motive

  @0 source-typed : ∀ t → CtxEmpty ⊢ t ∶ natural → CtxEmpty ⊢ match t ∶ box-type t
  source-typed t p = TyCase {d = N} {pars = TSNil} {ixs = TSNil} {return = motive} refl
    (TyData {d = Box} TyNil (TyCons TyTVar TyNil))
    (TyBsCons (TyBBranch z on-zero (TyDataCon {pars = TSNil}
      (TyCons (TyDataCon {pars = TSNil} TyNil) TyNil)))
      (TyBsCons (TyBBranch s on-step (TyDataCon {pars = TSNil}
        (TyCons (TyDataCon {pars = TSNil} (TyCons TyTVar TyNil)) TyNil))) TyBsNil)) p

  @0 BranchReady : ∀ {@0 α} → Context α → (c : NameDataCon N) →
    Term (α ◂▸ dataFieldScope c) → Set
  BranchReady Γ c b = L.Stable (branchCtx Γ (sigCons sig N c) TSNil) b
    (branchReturnType Γ c (sigCons sig N c) (sing (dataFieldScope {d = N} c)) TSNil motive)

  @0 ready-zero : ∀ {@0 α} (Γ : Context α) → BranchReady Γ z on-zero
  ready-zero Γ = S.derive {Γ = branchCtx Γ (sigCons sig N z) TSNil} {u = on-zero} 2
      (TyDataCon {pars = TSNil} (TyCons (TyDataCon {pars = TSNil} TyNil) TyNil))
      ((λ _ → level-kind) , S.prepare 1 (TyCons TyTVar TyNil) (tt , tt) , (TyNil , tt) ,
        ((λ _ → level-kind) , S.prepare 0 TyNil tt , (TyNil , tt) , tt) , tt)

  @0 ready-step : ∀ {@0 α} (Γ : Context α) → BranchReady Γ s on-step
  ready-step Γ = S.derive {Γ = branchCtx Γ (sigCons sig N s) TSNil} {u = on-step} 3
      (TyDataCon {pars = TSNil} (TyCons (TyDataCon {pars = TSNil} (TyCons TyTVar TyNil)) TyNil))
      ((λ _ → level-kind) , S.prepare 1 (TyCons TyTVar TyNil) (tt , tt) , (TyNil , tt) ,
        ((λ _ → level-kind) , S.prepare 0 TyNil tt , (TyNil , tt) , tt , tt) , tt)

  @0 step-preserved : ∀ t → CtxEmpty ⊢ⁱ t ∶ natural →
    SR.Preserved (match (step t)) (box-type (step t))
  step-preserved t p = R.close refl (S.prepare 1 (TyCons TyTVar TyNil) (tt , tt))
    (ready-step ctx)
    (SNil ▹ "i" ↦ t) (L.extend {x = "i"} {σ = SNil} {Γ = CtxEmpty} {a = natural} L.empty p)
    (source-typed (step t) (TyDataCon {pars = TSNil} (TyCons (fst p) TyNil))) EvCDataCon
    where
    module @0 R = IC.Direct ctx s TSNil (TSCons (TVar (⟨ "i" ⟩ inHere)) TSNil)
      "n" motive arms on-step

  @0 zero-preserved : SR.Preserved (match (numeral 0)) (target 0)
  zero-preserved = R.close refl (S.prepare 0 TyNil tt)
    (ready-zero CtxEmpty)
    SNil L.empty (source-typed (numeral 0) (number 0)) EvCDataCon
    where
    module @0 R = IC.Direct CtxEmpty z TSNil TSNil "n" motive arms on-zero

  @0 match-zero : X.Indexed (match (numeral 0)) (target 0) pars (index 0)
  match-zero = X.connect (1 , D.node (EvCCaseBranch EvCDataCon refl EvCDataCon)
    (D.cons (nat-ok 0) D.nil)) zero-preserved EvCData

  @0 match-step : ∀ t → CtxEmpty ⊢ⁱ t ∶ natural → D.Value (Just N) t →
    X.Indexed (match (step t)) (box-type (step t)) pars (at-index (step t))
  match-step t p (n , tree) = X.connect
    (suc (suc n) , D.node (EvCCaseBranch EvCDataCon refl EvCDataCon)
      (D.cons (D.node EvCDataCon (D.cons tree D.nil)) D.nil))
    (step-preserved t p) EvCData

  @0 match-annotation : X.Indexed (match (step annotated))
    (box-type (step annotated)) pars (at-index (step annotated))
  match-annotation = match-step annotated annotated-typed (0 , D.node (EvCAnn EvCDataCon) D.nil)

  -- Here t itself can compute. Keep Box t even though the branch
  -- constructs a box at the index obtained by evaluating t.
  @0 computes-zero : ∀ t → CtxEmpty ⊢ⁱ t ∶ natural → EvalC t (numeral 0) →
    X.Indexed (match t) (box-type t) pars (at-index t)
  computes-zero t p ev = X.connect
    (1 , D.node (EvCCaseBranch ev refl EvCDataCon) (D.cons (nat-ok 0) D.nil))
    (R.computed refl
      (L.extend {x = "i"} {σ = SNil} {Γ = CtxEmpty} {a = natural} L.empty p)
      (TyNil , 0 , tt)
      (ready-zero ctx)
      ev (CType CSortRefl (CTData Box CSNil (CSCons (CRedR (evalC-reduces ev) CRefl) CSNil)))
      (source-typed t (fst p) , TyData {d = Box} TyNil (TyCons (fst p) TyNil)) EvCDataCon)
    EvCData
    where
    module @0 R = IC.Selected ctx z TSNil (TVar (⟨ "i" ⟩ inHere)) TSNil
      "n" motive arms on-zero (SNil ▹ "i" ↦ t) TSNil

  @0 computes-step : ∀ t v → CtxEmpty ⊢ⁱ t ∶ natural → EvalC t (step v) →
    CtxEmpty ⊢ⁱ v ∶ natural → D.Value (Just N) v →
    X.Indexed (match t) (box-type t) pars (at-index t)
  computes-step t v p ev q (n , tree) = X.connect
    (suc (suc n) , D.node (EvCCaseBranch ev refl EvCDataCon)
      (D.cons (D.node EvCDataCon (D.cons tree D.nil)) D.nil))
    (R.computed refl
      (L.extend {x = "i"} {σ = SNil} {Γ = CtxEmpty} {a = natural} L.empty p)
      (Inv.cons q (TyNil , 0 , tt))
      (ready-step ctx)
      ev (CType CSortRefl (CTData Box CSNil (CSCons (CRedR (evalC-reduces ev) CRefl) CSNil)))
      (source-typed t (fst p) , TyData {d = Box} TyNil (TyCons (fst p) TyNil)) EvCDataCon)
    EvCData
    where
    module @0 R = IC.Selected ctx s TSNil (TVar (⟨ "i" ⟩ inHere)) TSNil
      "n" motive arms on-step (SNil ▹ "i" ↦ t) (TSCons v TSNil)

  @0 computed-annotation : X.Indexed (match annotated)
    (box-type annotated) pars (at-index annotated)
  computed-annotation = computes-zero annotated annotated-typed (EvCAnn EvCDataCon)

  @0 computed-step-annotation : ∀ v → CtxEmpty ⊢ⁱ v ∶ natural → D.Value (Just N) v →
    X.Indexed (match (TAnn (step v) natural)) (box-type (TAnn (step v) natural))
      pars (at-index (TAnn (step v) natural))
  computed-step-annotation v q tree =
    let wf = S.derive {Γ = ctx} 1 (TyData {d = N} {pars = TSNil} {ixs = TSNil} TyNil TyNil)
               ((λ _ → level-kind) , tt , tt)
        p = L.annotate {Γ = ctx} {u = shifted} {a = substType SNil natural} (λ _ → IS.zero-level) wf arg-stable
          {σ = SNil ▹ "i" ↦ v} {Δ = CtxEmpty}
          (L.extend {x = "i"} {σ = SNil} {Γ = CtxEmpty} {a = natural} L.empty q)
    in computes-step (TAnn (step v) natural) v p (EvCAnn EvCDataCon) q tree

  -- Both branches now call pack, so neither branch is a value.
  @0 call-zero : ∀ {@0 α} → Term (α ◂▸ dataFieldScope z)
  call-zero = TApp (TDef pack) (TDataCon {d = N} z TSNil)

  @0 next-field : ∀ {@0 α} → Term (α ◂▸ dataFieldScope s)
  next-field = TDataCon {d = N} s (TSCons (TVar (⟨ "f" ⟩ inHere)) TSNil)

  @0 call-step : ∀ {@0 α} → Term (α ◂▸ dataFieldScope s)
  call-step = TApp (TDef pack) next-field

  @0 calls : ∀ {@0 α} → Branches α N (AllNameCon N)
  calls = BsCons (BBranch (sing z) (sing (dataFieldScope {d = N} z)) call-zero)
    (BsCons (BBranch (sing s) (sing (dataFieldScope {d = N} s)) call-step) BsNil)

  @0 dispatch : ∀ {@0 α} → Term α → Term α
  dispatch t = TCase {x = "n"} N (sing (dataIxScope N)) t calls motive

  @0 dispatch-typed : ∀ t → CtxEmpty ⊢ t ∶ natural → CtxEmpty ⊢ dispatch t ∶ box-type t
  dispatch-typed t p = TyCase {d = N} {pars = TSNil} {ixs = TSNil} {return = motive} refl
    (TyData {d = Box} TyNil (TyCons TyTVar TyNil))
    (TyBsCons (TyBBranch z call-zero (TyApp (TyDef {f = pack}) (TyDataCon {pars = TSNil} TyNil)))
      (TyBsCons (TyBBranch s call-step (TyApp (TyDef {f = pack})
        (TyDataCon {pars = TSNil} (TyCons TyTVar TyNil)))) TyBsNil)) p

  -- This proof needs no finite tree. The field enters the environment
  -- used to instantiate the open unary call in the successor branch.
  @0 dispatch-step : ∀ v → CtxEmpty ⊢ⁱ v ∶ natural →
    SR.Preserved (dispatch (step v)) (box-type (step v))
  dispatch-step v q = R.continue-with refl (S.prepare 1 (TyCons TyTVar TyNil) (tt , tt))
    (W.instantiate {Γ = branchCtx ctx (sigCons sig N s) TSNil} next-field
      (S.derive {Γ = branchCtx ctx (sigCons sig N s) TSNil} {u = next-field} 2
        (TyDataCon {pars = TSNil} (TyCons TyTVar TyNil))
        ((λ _ → level-kind) , S.prepare 0 TyNil tt , (TyNil , tt) , tt , tt)))
    (SNil ▹ "i" ↦ v) (L.extend {x = "i"} {σ = SNil} {Γ = CtxEmpty} {a = natural} L.empty q)
    (dispatch-typed (step v) (TyDataCon {pars = TSNil} (TyCons (fst q) TyNil)))
    where
    module @0 R = IC.Direct ctx s TSNil (TSCons (TVar (⟨ "i" ⟩ inHere)) TSNil)
      "n" motive calls call-step
    module @0 W = U.Unary pack "x" natural codomain {k = levelSort} {q = QOmega}
      refl {d = Box} box (TSCons formal TSNil) refl body-stable

  @0 dispatch-zero-result : ∀ t → CtxEmpty ⊢ t ∶ natural → EvalC t (numeral 0) →
    X.Indexed (dispatch t) (box-type t) pars (at-index t)
  dispatch-zero-result t p ev = X.through (R.run refl ev)
    (R.resume refl ev
      (CType CSortRefl (CTData Box CSNil (CSCons (CRedR (evalC-reduces ev) CRefl) CSNil)))
      (dispatch-typed t p , TyData {d = Box} TyNil (TyCons p TyNil)))
    EvCData (all-indices 0)
    where
    module @0 R = IC.Selected ctx z TSNil (TVar (⟨ "i" ⟩ inHere)) TSNil
      "n" motive calls call-zero (SNil ▹ "i" ↦ t) TSNil

  @0 dispatch-step-result : ∀ t v → CtxEmpty ⊢ t ∶ natural → EvalC t (step v) →
    CtxEmpty ⊢ step v ∶ natural → D.Value (Just N) (step v) →
    X.Indexed (dispatch t) (box-type t) pars (at-index t)
  dispatch-step-result t v p ev q tree = X.through (R.run refl ev)
    (R.resume refl ev
      (CType CSortRefl (CTData Box CSNil (CSCons (CRedR (evalC-reduces ev) CRefl) CSNil)))
      (dispatch-typed t p , TyData {d = Box} TyNil (TyCons p TyNil)))
    EvCData (all-inputs (step v) q tree)
    where
    module @0 R = IC.Selected ctx s TSNil (TVar (⟨ "i" ⟩ inHere)) TSNil
      "n" motive calls call-step (SNil ▹ "i" ↦ t) (TSCons v TSNil)

  -- Split on the observed constructor. Even a converted typing of the
  -- scrutinee suffices, since pack consumes the reconstructed successor.
  @0 dispatch-all : ∀ t → SR.Preserved t natural → D.Value (Just N) t →
    X.Indexed (dispatch t) (box-type t) pars (at-index t)
  dispatch-all t kept (_ , D.node {c = ⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)} {ts = TSNil} ev _) =
    dispatch-zero-result t (SR.Preserved.original kept) ev
  dispatch-all t kept (n , D.node {c = ⟨ _ ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)}
    {ts = TSCons v TSNil} ev kids) =
    dispatch-step-result t v (SR.Preserved.original kept) ev
      (SR.Preserved.subject-reduction kept ev) (n , D.node EvCDataCon kids)

  @0 dispatch-annotation : X.Indexed (dispatch annotated)
    (box-type annotated) pars (at-index annotated)
  dispatch-annotation = dispatch-all annotated
    (SR.certified (TyData {d = N} TyNil TyNil) (fst annotated-typed)
      (numeral 0) (EvCAnn EvCDataCon) (number 0))
    (0 , D.node (EvCAnn EvCDataCon) D.nil)

  @0 dispatch-annotated-step : ∀ v → CtxEmpty ⊢ v ∶ natural → D.Value (Just N) v →
    X.Indexed (dispatch (TAnn (step v) natural)) (box-type (TAnn (step v) natural))
      pars (at-index (TAnn (step v) natural))
  dispatch-annotated-step v p (n , tree) =
    let q = TyDataCon {d = N} {c = s} {pars = TSNil} (TyCons p TyNil)
        wf = TyData {d = N} {pars = TSNil} {ixs = TSNil} TyNil TyNil
    in dispatch-all (TAnn (step v) natural)
      (SR.certified wf (TyAnn TyLZero wf q) (step v) (EvCAnn EvCDataCon) q)
      (suc n , D.node (EvCAnn EvCDataCon) (D.cons tree D.nil))

  -- The old self-evaluation premise cannot cover either instantiated arm.
  @0 call-computes : ∀ t → EvalC (TApp (TDef pack) t) (TApp (TDef pack) t) → ⊥
  call-computes t ev with EvalC-det ev (EvCAppBeta (EvCDefSome refl EvCLam) EvCDataCon)
  ... | ()
