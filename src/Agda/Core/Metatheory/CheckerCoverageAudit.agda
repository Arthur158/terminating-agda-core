{-# OPTIONS --erasure #-}

-- Actual successful public calls. The certificates below are derived
-- from the returned proofs without running IntrinsicChecker.inspect.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Checkers.TypeCheck using (checkType; inferType)
open import Agda.Core.TCM.TCM using (runTCM; MkTCEnv; TCEnv)
open import Agda.Core.Metatheory.AuditSupport
open import Agda.Core.Metatheory.CoreSubjectReduction using (ReducesTo-refl-Data; ReducesTo-refl-Rec; ReducesTo-refl-Pi)
open import Agda.Core.Metatheory.IntrinsicUniverses
open import Agda.Core.Metatheory.CheckerCoverage
import Agda.Core.Metatheory.IntroductionCoverage as Intro
import Agda.Core.Metatheory.CheckerTransfer as Transfer
import Agda.Core.Metatheory.LetCoverage as L

import Agda.Core.Metatheory.ConversionFragment as CF
import Agda.Core.Metatheory.ConversionArguments as CA
import Agda.Core.Metatheory.TypedCompletenessAudit as Audit
open import Agda.Core.Checkers.Converter using (synEqType)

module Agda.Core.Metatheory.CheckerCoverageAudit where

private
  lev : Qty × RawType
  lev = QOmega , REl (RSTyp RLZero) RLevel
  rs = MkRawSignature []
    (MkRawDataEntry "D" (RSTyp RLZero) (lev ∷ []) (lev ∷ [])
      (MkRawConEntry "k" [] (RVar 0 ∷ []) ∷ []) ∷ [])
    (MkRawRecEntry "R" (RSTyp RLZero) False False (lev ∷ []) [] ∷ [])
  open SC.Scoped rs
  instance
    @0 ig : Globals
    ig = buildGlobals rs
  open module @0 G = Globals ig

  @0 returned : ∀ {A B : Set} (e : Either A B) (h : ok e) → e ≡ Right (extract e h)
  returned (Right _) _ = refl

opaque
  unfolding ScopeThings RScope ScopeCheckThings
  checked : ok (checkRawSignature (fuel 15))
  checked = tt

  instance
    @0 sig : Signature
    sig = fst (extract (checkRawSignature (fuel 15)) checked)

opaque
  unfolding ScopeThings RScope ScopeCheckThings sig
  @0 env : TCEnv
  env = MkTCEnv (sing sig) (fuel 15)

  @0 D : NameData
  D = ⟨ "D" ⟩ (Zero ⟨ IsZero refl ⟩)
  @0 k : NameDataCon D
  k = ⟨ "k" ⟩ (Zero ⟨ IsZeroR refl ⟩)
  @0 R : NameRec
  R = ⟨ "R" ⟩ (Zero ⟨ IsZero refl ⟩)

  @0 ps : TermS mempty (dataParScope D)
  ps = TSCons {x = "p"} TLZero TSNil
  @0 is : TermS mempty (dataIxScope D)
  is = TSCons {x = "i"} TLZero TSNil
  @0 family : Type mempty
  family = El levelSort (TData D ps is)
  @0 constructor-term : Term mempty
  constructor-term = TDataCon {d = D} k TSNil
  @0 record-type : Type mempty
  record-type = El levelSort (TRec R ps)

  @0 params : Intro.Arguments CtxEmpty ps (instDataParTel (sigData sig D))
  params = Intro.extend {Γ = CtxEmpty} {x = "p"} {q = QOmega} {u = TLZero} {a = levelType} {us = TSNil} {tel = EmptyTel} (check-at lzero level-type) Intro.empty

  @0 indices : Intro.Arguments CtxEmpty is (instDataIxTel (sigData sig D) ps)
  indices = Intro.extend {Γ = CtxEmpty} {x = "i"} {q = QOmega} {u = TLZero} {a = levelType} {us = TSNil} {tel = EmptyTel} (check-at lzero level-type) Intro.empty

  @0 family-ok : TypeCovered CtxEmpty family
  family-ok = ordinary {Γ = CtxEmpty} {s = levelSort} {u = TData D ps is} refl level-kind
    (Intro.data-term {Γ = CtxEmpty} {d = D} {ps} {is} params indices level-kind)

  @0 k-ok : Intro.Checkable CtxEmpty constructor-term family
  k-ok = Intro.data-con {Γ = CtxEmpty} {d = D} {c = k} {us = TSNil} {a = family} {ps} {is} ReducesTo-refl-Data params Intro.empty
    (TyCons TyLZero TyNil , 1 , ((TyLevel , tt) , tt) , tt) level-kind

  @0 constructor-success : ok (runTCM (checkType CtxEmpty constructor-term family) env)
  constructor-success = tt

  @0 constructor-tree : Certified (extract (runTCM (checkType CtxEmpty constructor-term family) env) constructor-success)
  constructor-tree = Intro.public-intro {Γ = CtxEmpty} {u = constructor-term} {a = family} k-ok family-ok env
    (returned (runTCM (checkType CtxEmpty constructor-term family) env) constructor-success)

  @0 rec-value : Term mempty
  rec-value = TRecCon R TSNil

  @0 record-ok : Intro.Checkable CtxEmpty rec-value record-type
  record-ok = Intro.record-con {Γ = CtxEmpty} {r = R} {us = TSNil} {a = record-type} {ps} ReducesTo-refl-Rec params Intro.empty level-kind

  @0 record-domain : TypeCovered CtxEmpty record-type
  record-domain = ordinary {Γ = CtxEmpty} {s = levelSort} {u = TRec R ps} refl level-kind (Intro.rec-term {Γ = CtxEmpty} {r = R} {ps} params level-kind)

  @0 annotated-record : Term mempty
  annotated-record = TAnn rec-value record-type

  @0 record-success : ok (runTCM (inferType CtxEmpty annotated-record) env)
  record-success = tt

  @0 record-tree : Certified (snd (extract (runTCM (inferType CtxEmpty annotated-record) env) record-success))
  record-tree = public-infer {Γ = CtxEmpty} {u = annotated-record} (annotated {Γ = CtxEmpty} {a = record-type} {u = rec-value} lzero record-domain record-ok) env
    (returned (runTCM (inferType CtxEmpty annotated-record) env) record-success)

  @0 arrow : Type mempty
  arrow = El (STyp (TLMax TLZero TLZero)) (TPi QOmega "l" levelType levelType)

  @0 identity : Term mempty
  identity = TLam "l" (TVar (⟨ "l" ⟩ inHere))

  @0 arrow-kind : Kind CtxEmpty (STyp (TLMax TLZero TLZero))
  arrow-kind = fun-kind {s = levelSort} {k = levelSort} level-kind level-kind

  @0 arrow-ok : TypeCovered CtxEmpty arrow
  arrow-ok = ordinary {Γ = CtxEmpty} {s = STyp (TLMax TLZero TLZero)} {u = unType arrow} refl arrow-kind
    (pi-term {Γ = CtxEmpty} {x = "l"} QOmega {a = levelType} {b = levelType}
      (check-at lzero level-type) (check-at lzero level-type) level-domain level-domain arrow-kind)

  @0 identity-ok : Intro.Checkable CtxEmpty identity arrow
  identity-ok = Intro.lambda {Γ = CtxEmpty} {x = "l"} {y = "l"} {u = TVar (⟨ "l" ⟩ inHere)}
    {a = arrow} {q = QOmega} {dom = levelType} {b = levelType}
    ReducesTo-refl-Pi (TyLZero , 1 , (TyLevel , tt) , tt) (TyLZero , 1 , (TyLevel , tt) , tt) level-domain level-domain
    (check-at (var {Γ = CtxExtend CtxEmpty "l" levelType} (⟨ "l" ⟩ inHere) level-type)) arrow-kind

  @0 identity-success : ok (runTCM (checkType CtxEmpty identity arrow) env)
  identity-success = tt

  @0 identity-tree : Certified (extract (runTCM (checkType CtxEmpty identity arrow) env) identity-success)
  identity-tree = Intro.public-intro {Γ = CtxEmpty} {u = identity} {a = arrow} identity-ok arrow-ok env
    (returned (runTCM (checkType CtxEmpty identity arrow) env) identity-success)

  open import Agda.Core.Rules.Conversion using (CTypeRefl)
  open import Agda.Core.Metatheory.CheckerCompleteness using (BidirComplete)

  -- The reference has two explicit outer casts. Inference returns
  -- neither, and the proof is for the checker result itself.
  @0 term : Term mempty
  term = TAnn (TLMax TLZero (TLSuc TLZero)) levelType

  @0 ref : CtxEmpty ⊢ term ∶ levelType
  ref = TyConv (TyConv (TyAnn TyLZero TyLevel (TyLMax TyLZero (TyLSuc TyLZero))) CTypeRefl) CTypeRefl

  @0 ref-covered : BidirComplete ref
  ref-covered = tt , tt , tt , tt

  @0 ref-tree : Certified ref
  ref-tree = 6 , (TyLevel , tt) , (TyLevel , tt) , (TyLevel , tt) ,
    ((TyLevel , tt) , tt) ,
    ((TyType TyLZero , ((TyLevel , tt) , tt) , (TyLSuc TyLZero , (TyLevel , tt) , (TyLevel , tt) , tt) ,
      (TyLZero , (TyLevel , tt) , tt)) , tt) ,
    (TyLevel , tt) , ((TyLevel , tt) , tt) , (TyLevel , tt) , (TyLevel , tt) , tt

  @0 transfer-ok : ok (runTCM (inferType CtxEmpty term) env)
  transfer-ok = tt

  @0 transfer-example : Certified (snd (extract (runTCM (inferType CtxEmpty term) env) transfer-ok))
    × (fst (extract (runTCM (inferType CtxEmpty term) env) transfer-ok) ≡ levelType)
  transfer-example = Transfer.infer-certified env ref ref-covered ref-tree
    (returned (runTCM (inferType CtxEmpty term) env) transfer-ok)

  @0 binding : Term mempty
  binding = TAnn constructor-term family

  @0 binding-ok : Synthesizes CtxEmpty binding
  binding-ok = fst (annotated {Γ = CtxEmpty} {a = family} {u = constructor-term} lzero family-ok k-ok)

  @0 unused : Term mempty
  unused = TLet "unused" binding TLZero

  @0 check-let-ok : ok (runTCM (checkType CtxEmpty unused levelType) env)
  check-let-ok = tt

  @0 check-let-tree : Certified (extract (runTCM (checkType CtxEmpty unused levelType) env) check-let-ok)
  check-let-tree = Intro.public-intro {Γ = CtxEmpty} {u = unused} {a = levelType}
    (L.let-checkable {Γ = CtxEmpty} {x = "unused"} {u = binding} {v = TLZero} {a = levelType}
      binding-ok (λ _ → check-at lzero level-type)) level-domain env
    (returned (runTCM (checkType CtxEmpty unused levelType) env) check-let-ok)

  @0 infer-let-ok : ok (runTCM (inferType CtxEmpty unused) env)
  infer-let-ok = tt

  @0 infer-let-tree : Certified (snd (extract (runTCM (inferType CtxEmpty unused) env) infer-let-ok))
  infer-let-tree = L.public-let {Γ = CtxEmpty} {x = "unused"} {u = binding} {v = TLZero}
    binding-ok (λ _ → fst lzero) env
    (returned (runTCM (inferType CtxEmpty unused) env) infer-let-ok) level-domain

  -- Both parameters and indices differ syntactically. Use the actual
  -- telescopes from the checked signature above.
  @0 qs : TermS mempty (dataParScope D)
  qs = TSCons {x = "p"} Audit.z TSNil
  @0 js : TermS mempty (dataIxScope D)
  js = TSCons {x = "i"} Audit.z TSNil

  @0 family′ : Type mempty
  family′ = El levelSort (TData D qs js)

  @0 record′ : Type mempty
  record′ = El levelSort (TRec R qs)

  @0 distinct-family : synEqType family family′ ≡ Nothing
  distinct-family = refl

  @0 distinct-record : synEqType record-type record′ ≡ Nothing
  distinct-record = refl

  @0 par-conv : CA.Arguments CtxEmpty ps qs (instDataParTel (sigData sig D))
  par-conv = CA.next {x = "p"} {q = QOmega} {a = levelType} {tel = EmptyTel}
    (CA.levels Audit.up Audit.down) CA.done

  @0 ix-conv : CA.Arguments CtxEmpty is js (instDataIxTel (sigData sig D) ps)
  ix-conv = CA.next {x = "i"} {q = QOmega} {a = levelType} {tel = EmptyTel}
    (CA.levels Audit.up Audit.down) CA.done

  @0 data-success : CF.ConvertsGen (sing sig) CtxEmpty family family′
  data-success = CF.complete (sing sig) (CF.data-types {d = D} {ps} {qs} {is} {js}
    refl ReducesTo-refl-Data ReducesTo-refl-Data par-conv ix-conv)

  @0 record-successful : CF.ConvertsGen (sing sig) CtxEmpty record-type record′
  record-successful = CF.complete (sing sig) (CF.record-types {r = R} {ps} {qs}
    refl ReducesTo-refl-Rec ReducesTo-refl-Rec par-conv)
