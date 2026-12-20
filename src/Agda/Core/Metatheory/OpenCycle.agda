{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Reduce using (ReducesTo)
open import Agda.Core.Syntax
open import Agda.Core.Syntax.Strengthening
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Unification
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.Assumptions
open import Agda.Core.Metatheory.AuditSupport
open import Agda.Core.Metatheory.CoreTypingMetatheory using (ReducesTo-det)
open import Agda.Core.Metatheory.CoreSubjectReduction using (ctxSubst-cons-extend; ctxSubst-empty)
open import Agda.Core.Metatheory.ConversionSubst using (evalC-reduces)
open import Agda.Core.Metatheory.ErasureCorrectness using (EvCDefNone; EvCDataCon; EvCAnn)
open import Agda.Core.Metatheory.ProofIndices
import Agda.Core.Metatheory.ReachableIndices as RI

-- D n has c : D n (s n) and k : D n n. The axiom g : D f f is
-- consistent with k. Under x : N and z : D x x, the branch for c
-- closes by a cycle. Substituting f and g loses that syntactic cycle.
import Agda.Core.Metatheory.PersistentTyping as P
open import Agda.Core.Metatheory.StableConversion using (TermEq; terms; proofs; common)
open import Agda.Core.Metatheory.CoreSubjectReduction using (mkWhnfRefl; ReducesTo-refl-DataCon)
module Agda.Core.Metatheory.OpenCycle where

private
  nTy = REl (RSTyp RLZero) (RData 0 [] [])
  rs = MkRawSignature
    (MkRawDefEntry "f" QOmega nTy RAxiomDef
    ∷ MkRawDefEntry "g" QOmega
        (REl (RSTyp RLZero) (RData 1 (RDef 0 ∷ []) (RDef 0 ∷ []))) RAxiomDef ∷ [])
    (MkRawDataEntry "N" (RSTyp RLZero) [] []
       (MkRawConEntry "s" ((QOmega , nTy) ∷ []) [] ∷ MkRawConEntry "zero" [] [] ∷ [])
    ∷ MkRawDataEntry "D" (RSTyp RLZero) ((QOmega , nTy) ∷ []) ((QOmega , nTy) ∷ [])
       (MkRawConEntry "c" [] (RDataCon 0 0 (RVar 0 ∷ []) ∷ []) ∷ MkRawConEntry "k" [] (RVar 0 ∷ []) ∷ [])
    ∷ []) []
  open SC.Scoped rs
  instance
    @0 ig : Globals
    ig = buildGlobals rs
  open module @0 G = Globals ig

opaque
  unfolding RI.Computational RI.read-index ScopeThings RScope ScopeCheckThings telescopeDrop
  checked : ok (checkRawSignature (fuel 20))
  checked = tt
  instance
    @0 sig : Signature
    sig = fst (extract (checkRawSignature (fuel 20)) checked)

  @0 N D : NameData
  N = ⟨ "N" ⟩ (Zero ⟨ IsZero refl ⟩)
  D = ⟨ "D" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)
  @0 s : NameDataCon N
  s = ⟨ "s" ⟩ (Zero ⟨ IsZeroR refl ⟩)
  @0 c : NameDataCon D
  c = ⟨ "c" ⟩ (Zero ⟨ IsZeroR refl ⟩)
  @0 f : NameIn defScope
  f = ⟨ "f" ⟩ (Zero ⟨ IsZero refl ⟩)

  @0 g : NameIn defScope
  g = ⟨ "g" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)

  @0 sf : ∀ {@0 α} → Term α
  sf = TDataCon {d = N} s (TSCons {x = "f"} (TDef f) TSNil)

  -- The only index equation after substitution is s f = f. Both sides
  -- are stuck and the axiom f is neither a variable nor a constructor.
  @0 no-stop : ∀ {a : Type mempty} {@0 α r} {Δ : Context α} {e : TelescopicEq α r}
    → UnificationSteps CtxEmpty (TelEq (TSCons sf TSNil) (TSCons (TDef f) TSNil)
         (ExtendTel QOmega "i" a EmptyTel)) Δ e → UnificationStop Δ e → ⊥
  no-stop UStepsNil ()
  no-stop (UStepsCons (URedL r) ss) st with ReducesTo-det r (evalC-reduces EvCDataCon)
  ... | refl = no-stop ss st
  no-stop (UStepsCons (URedR r) ss) st with ReducesTo-det r (evalC-reduces (EvCDefNone refl))
  ... | refl = no-stop ss st
  no-stop (UStepsCons (UTyRed _) ss) st = no-stop ss st
  no-stop (UStepsCons (USwap () _) _) _
  no-stop (UStepsCons (UDeletion _) ss) st = proof-indices-cannot-conflict done (UStop ss st)

  @0 pars : TermS mempty (dataParScope D)
  pars = TSCons {x = "p"} (TDef f) TSNil
  @0 ixs : TermS mempty (dataIxScope D)
  ixs = TSCons {x = "i"} (TDef f) TSNil

  @0 result : ∀ {@0 α} → Type α
  result = El (STyp TLZero) (TData N TSNil TSNil)

  @0 impossible : TyBranch {x = "y"} CtxEmpty {d = D} (sigData sig D) pars ixs (TDef g)
    result {c = c} (BAbsurd (sing c) (sing (dataFieldScope {d = D} c))) → ⊥
  impossible (TyBAbsurd _ (UStop ss st)) = no-stop ss st
  impossible (TyBAbsurdRed _ _ r _) with ReducesTo-det r (evalC-reduces (EvCDefNone refl))
  ... | ()

  @0 family : Term (mempty ▸ "x") → Type (mempty ▸ "x")
  family z = El (STyp TLZero) (TData D (TSCons {x = "p"} z TSNil) (TSCons {x = "i"} z TSNil))

  @0 source : Context (mempty ▸ "x" ▸ "z")
  source = CtxExtend (CtxExtend CtxEmpty "x" result) "z" (family (TVar (⟨ "x" ⟩ inHere)))

  @0 x z : Term (mempty ▸ "x" ▸ "z")
  x = TVar (⟨ "x" ⟩ inThere inHere)
  z = TVar (⟨ "z" ⟩ inHere)

  @0 scrutTy : Type (mempty ▸ "x" ▸ "z")
  scrutTy = El (STyp TLZero)
    (TData D (TSCons {x = "p"} x TSNil) (TSCons {x = "i"} x TSNil))
  @0 scrutinee : source ⊢ z ∶ scrutTy
  scrutinee = TyTVar

  @0 motive : ∀ {@0 α} {Γ : Context α} → Γ ⊢ unType result ∶ sortType (typeSort result)
  motive = TyData TyNil TyNil

  @0 open-absurd-refuted : FieldType ous-tyBranch-absurd → ⊥
  open-absurd-refuted h = impossible
    (h {y = "y"} {σ = (SNil ▹ "x" ↦ TDef f) ▹ "z" ↦ TDef g}
      {Γ = source} {d = D} c
      {pars = TSCons {x = "p"} x TSNil} {ixs = TSCons {x = "i"} x TSNil}
      {u = z} {ret = result}
      (ctxSubst-cons-extend (ctxSubst-cons-extend ctxSubst-empty TyDef tt) TyDef tt)
      (UStop UStepsNil (UCycleR (inThere inHere) (IsVarThereExt IsVarHere)
        refl (BasicCycle s DirectInTermS))))

  -- The old algorithm cannot replay its cycle after substitution. The
  -- instantiated equation is still impossible under typed comparison.
  @0 apart : ∀ {@0 α} {Γ : Context α}
    → TermEq Γ result sf (TDef f) → ⊥
  apart (proofs _ _ _ ())
  apart (terms _ _ _ (common p q _)) with ReducesTo-det p ReducesTo-refl-DataCon
  ... | refl with ReducesTo-det q (mkWhnfRefl (λ where (sing _) → refl))
  ...   | ()

  @0 unreachable : P.Valid CtxEmpty (P.under result sf (TDef f) P.impossible)
  unreachable = P.valid apart (λ _ → apart)

  -- Invert the actual constructor typing instead of assuming that
  -- comparison produced a typed equation. The hidden parameter may
  -- differ from f, but the constructor index still starts with s.
  @0 position : RI.Slot (dataIxScope D)
  position = RI.first

  @0 nat-index : ∀ ps → RI.Computational position N (instDataIxTel (sigData sig D) ps)
  nat-index (TSCons _ TSNil) = RI.computational refl

  @0 target : Type mempty
  target = El (STyp TLZero) (TData D pars ixs)

  @0 bad-con good-con : Term mempty
  bad-con = TDataCon {d = D} c TSNil
  good-con = TDataCon {d = D} (⟨ "k" ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) TSNil

  @0 cycle-inhabited : CtxEmpty ⊢ good-con ∶ target
  cycle-inhabited = TyDataCon {pars = pars} TyNil

  @0 successor : Term mempty → Term mempty
  successor u = TDataCon {d = N} s (TSCons {x = "f"} u TSNil)

  @0 successor-apart : ∀ {u} → ReducesTo CtxEmpty (successor u) (TDef f) → ⊥
  successor-apart r with ReducesTo-det r ReducesTo-refl-DataCon
  ... | ()

  @0 cycle-unreachable : CtxEmpty ⊢ bad-con ∶ target → ⊥
  cycle-unreachable t with RI.Family.reachable D t
  ... | RI.Family.reached (TSCons u TSNil) TyNil path =
    successor-apart (RI.Observe.opaque-index D position N nat-index {f = f} refl path
      (evalC-reduces (EvCDefNone refl)))

  @0 zeroN : Term mempty
  zeroN = TDataCon {d = N} (⟨ "zero" ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) TSNil

  @0 parameter : RI.Slot (dataParScope D)
  parameter = RI.first

  @0 predecessor : RI.Slot (dataFieldScope {d = N} s)
  predecessor = RI.first

  @0 nat-field : ∀ ps → RI.Computational predecessor N (instConIndTel (sigCons sig N s) ps)
  nat-field TSNil = RI.computational refl

  @0 inject-s : ∀ {u v} → RI.Chain N (successor u) (successor v) → RI.Chain N u v
  inject-s p = RI.Project.field-chain N N {c = s} predecessor nat-field
    (RI.inject p ReducesTo-refl-DataCon ReducesTo-refl-DataCon)

data Numeral (u : Term mempty) : Nat → Set where
  base : ReducesTo CtxEmpty u zeroN → Numeral u zero
  inc : ∀ {n v} → ReducesTo CtxEmpty u (successor v) → Numeral v n → Numeral u (suc n)

opaque
  unfolding ScopeThings RScope ScopeCheckThings RI.Computational RI.read-index
    sig N D s c zeroN successor nat-field predecessor parameter position result bad-con good-con

  -- A cast may change the syntax of every predecessor. Peel one
  -- constructor at a time, retaining the field path at each depth.
  @0 preserve-depth : ∀ {n u v} → RI.Chain N u v → Numeral v n → Numeral u n
  preserve-depth p (base r) with RI.carry _ (RI.Tag.rewind-tag N _) p (RI.Tag.exposes r)
  ... | RI.Tag.exposes {us = TSNil} t = base t
  preserve-depth p (inc r h) with RI.carry _ (RI.Tag.rewind-fields N s) p
    (RI.Tag.leads r RI.Tag.identical)
  ... | RI.Tag.leads {us = TSCons w TSNil} t fields =
    inc t (preserve-depth (RI.Project.field-chain N N predecessor nat-field fields) h)

  @0 unique-depth : ∀ {u n m} → Numeral u n → Numeral u m → n ≡ m
  unique-depth (base _) (base _) = refl
  unique-depth (base r) (inc t _) with ReducesTo-det r t
  ... | ()
  unique-depth (inc r _) (base t) with ReducesTo-det r t
  ... | ()
  unique-depth (inc r h) (inc t k) with ReducesTo-det r t
  ... | refl = cong suc (unique-depth h k)

  @0 shorter : ∀ {n : Nat} → n ≡ suc n → ⊥
  shorter {zero} ()
  shorter {suc n} eq = shorter {n} (cong predNat eq)
    where
      predNat : Nat → Nat
      predNat zero = zero
      predNat (suc k) = k

  @0 diagonal : Term mempty → Type mempty
  diagonal v = El (STyp TLZero)
    (TData D (TSCons {x = "p"} v TSNil) (TSCons {x = "i"} v TSNil))

  -- The hidden parameter is not assumed to be the declared one.
  -- Both paths would give the same depth to it and its successor.
  @0 finite-cycle : ∀ {v n} → Numeral v n → CtxEmpty ⊢ bad-con ∶ diagonal v → ⊥
  finite-cycle h t with RI.Family.reachable D t
  ... | RI.Family.reached (TSCons u TSNil) TyNil path =
    let left = RI.Project.parameter-chain D N parameter (RI.computational refl) path
        right = RI.Project.index-chain D N position nat-index path
    in shorter (unique-depth (preserve-depth right h)
         (inc ReducesTo-refl-DataCon (preserve-depth left h)))

  @0 one-index : Term mempty → Type mempty
  one-index v = El (STyp TLZero)
    (TData D (TSCons {x = "p"} v TSNil) (TSCons {x = "i"} (successor zeroN) TSNil))

  @0 predecessor-zero : ∀ {u} → RI.Chain N (successor u) (successor zeroN)
    → ReducesTo CtxEmpty u zeroN
  predecessor-zero p with preserve-depth (inject-s p) (base ReducesTo-refl-DataCon)
  ... | base r = r

  -- A typing at D v (s zero) forces the constructor's original
  -- parameter to compute to zero. Retain its comparison to v.
  @0 recover-predecessor : ∀ {v} → CtxEmpty ⊢ bad-con ∶ one-index v
    → Σ[ u ∈ Term mempty ] (RI.Chain N u v × ReducesTo CtxEmpty u zeroN)
  recover-predecessor t with RI.Family.reachable D t
  ... | RI.Family.reached (TSCons u TSNil) TyNil path =
    u , RI.Project.parameter-chain D N parameter (RI.computational refl) path ,
      predecessor-zero (RI.Project.index-chain D N position nat-index path)

  @0 field-equation : ∀ {u} → CtxEmpty ⊢ u ∶ result
    → RI.Chain N (successor u) (successor zeroN) → TermEq CtxEmpty result u zeroN
  field-equation tu p = RI.chain-equation {b = N} {a = result}
    {c = ⟨ "zero" ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)} {args = TSNil}
    (λ where TSNil → refl) (inject-s p) ReducesTo-refl-DataCon motive tu (TyDataCon TyNil)

  @0 annotated : Term mempty
  annotated = TAnn zeroN result

  @0 erase-annotation : CtxEmpty ⊢ successor annotated ≅ successor zeroN ∶ result
  erase-annotation = CDataCon s
    (CSCons (CRedL (evalC-reduces (EvCAnn EvCDataCon)) CRefl) CSNil)

  @0 positive-field : TermEq CtxEmpty result annotated zeroN
  positive-field = field-equation (TyAnn TyLZero (TyData TyNil TyNil) (TyDataCon TyNil)) (RI.more refl erase-annotation RI.stop)

  @0 positive-case : CtxEmpty ⊢ bad-con ∶ one-index annotated
  positive-case = TyConv
    (TyDataCon {pars = TSCons {x = "p"} annotated TSNil} TyNil)
    (CType CSortRefl (CTData D (CSCons CRefl CSNil) (CSCons erase-annotation CSNil)))

  -- The nullary constructor k has no field from which to recover its
  -- parameter. The raw constructor rule accepts even an untypable one.
  @0 invalid-parameter : Term mempty
  invalid-parameter = TAnn bad-con target

  @0 no-parameter : ∀ {a} → CtxEmpty ⊢ invalid-parameter ∶ a → ⊥
  no-parameter (TyConv t _) = no-parameter t
  no-parameter (TyAnn _ _ t) = cycle-unreachable t

  @0 invalid-family : Type mempty
  invalid-family = El (STyp TLZero)
    (TData D (TSCons {x = "p"} invalid-parameter TSNil)
             (TSCons {x = "i"} invalid-parameter TSNil))

  @0 unchecked-parameter : CtxEmpty ⊢ good-con ∶ invalid-family
  unchecked-parameter = TyDataCon {pars = TSCons {x = "p"} invalid-parameter TSNil} TyNil

  @0 no-family : ∀ {a} → CtxEmpty ⊢ unType invalid-family ∶ a → ⊥
  no-family (TyConv t _) = no-family t
  no-family (TyData (TyCons t _) _) = no-parameter t

  open import Agda.Core.Rules.Regular using (_⊢ʳ_∶_)

  @0 no-regular-constructor : CtxEmpty ⊢ʳ good-con ∶ invalid-family → ⊥
  no-regular-constructor (_ , wf) = no-family wf

  @0 regular-outer-let : CtxEmpty ⊢ʳ TLet "unused" good-con TLZero ∶ levelType
  regular-outer-let = TyLet unchecked-parameter TyLZero , TyLevel

  import Agda.Core.Rules.Intrinsic as I

  @0 invalid-params : TermS mempty (dataParScope D)
  invalid-params = TSCons {x = "p"} invalid-parameter TSNil

  @0 invalid-spine : CtxEmpty ⊢ˢ invalid-params ∶ instDataParTel (sigData sig D) → ⊥
  invalid-spine (TyCons t _) = no-parameter t

  @0 rejected-children : ∀ {n} → I.Children n unchecked-parameter → ⊥
  rejected-children ((p , _) , _) = invalid-spine p

  @0 rejected-inner : I.Certified unchecked-parameter → ⊥
  rejected-inner (suc n , _ , h) = rejected-children {n} h

  @0 rejected-let : I.Certified (fst regular-outer-let) → ⊥
  rejected-let (suc n , _ , h , _) = rejected-inner (n , h)

  open import Agda.Core.TCM.TCM using (runTCM; MkTCEnv)
  import Agda.Core.Metatheory.IntrinsicChecker as IC

  @0 good-checked : ok (runTCM (IC.check 14 CtxEmpty good-con target)
    (MkTCEnv (sing sig) (fuel 20)))
  good-checked = tt

  @0 good-let : ok (runTCM (IC.infer 16 CtxEmpty (TLet "k" (TAnn good-con target) TLZero))
    (MkTCEnv (sing sig) (fuel 20)))
  good-let = tt

  open import Agda.Core.TCM.TCM using (TCEnv)
  open import Agda.Core.Checkers.TypeCheck using (checkTypeF)
  open import Agda.Core.Metatheory.CoreSubjectReduction using (ReducesTo-refl-Data)
  import Agda.Core.Metatheory.CheckerIntroductions as CI

  -- This rejection does not use public formation or an intrinsic
  -- certificate. It follows directly from the constructor worker.
  @0 rejected-worker : (fl : Fuel) (env : TCEnv) {t : CtxEmpty ⊢ good-con ∶ invalid-family}
    → runTCM (checkTypeF {{fl = fl}} CtxEmpty good-con invalid-family) env ≡ Right t → ⊥
  rejected-worker fl env {t} eq = invalid-spine
    (CI.data-parameters fl env {Γ = CtxEmpty} {d = D}
      {c = ⟨ "k" ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)} {us = TSNil}
      {a = invalid-family} {t = t} ReducesTo-refl-Data eq)
