{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Syntax.Strengthening
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.TCM.TCM using (runTCM; MkTCEnv)
open import Agda.Core.Metatheory.AuditSupport
open import Agda.Core.Metatheory.ConversionSubst using (evalC-reduces)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (ReducesTo-det)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (substTerm-id)
open import Agda.Core.Metatheory.StableConversion using (Join; common; same)
open import Agda.Core.Metatheory.CoreSubjectReduction using (CastStable)
import Agda.Core.Metatheory.DependentTransport as DT
import Agda.Core.Metatheory.FieldTransport as FT
import Agda.Core.Metatheory.CheckedReduction as CR
open import Agda.Core.Metatheory.ErasureCorrectness using (EvalC; EvCAppBeta; EvCCaseBranch; EvCData; EvCLam; EvCDataCon; EvCAnn; EvCRecCon)
open import Agda.Core.Metatheory.ReductionSubst using (IsStableWHNF)
import Agda.Core.Metatheory.SubstitutionCongruence as SCG
import Agda.Core.Metatheory.TypedSubstitution as TS
import Agda.Core.Metatheory.GuardedCase as GC

module Agda.Core.Metatheory.TransportExamples where

private
  s = RSTyp RLZero
  flag payload : Qty × RawType
  flag = QOmega , REl s (RData 0 [] [])
  payload = QOmega , REl s (RData 1 [] (RVar 0 ∷ []))
  universe = REl (RSTyp (RLSuc RLZero)) (RSort s)
  high = RLMax RLZero (RLSuc RLZero)
  familyType = REl (RSTyp (RLMax RLZero high))
    (RPi QOmega (snd flag) (REl (RSTyp high) (RPi QOmega (snd payload) universe)))
  identityType = REl (RSTyp (RLMax RLZero RLZero)) (RPi QOmega (snd flag) (snd flag))
  rs = MkRawSignature
    (MkRawDefEntry "F" QOmega familyType RAxiomDef
    ∷ MkRawDefEntry "id" QOmega identityType (RFunctionDef (RLam (RVar 0))) ∷ [])
    (MkRawDataEntry "B" s [] []
      (MkRawConEntry "no" [] [] ∷ MkRawConEntry "yes" [] [] ∷ [])
    ∷ MkRawDataEntry "D" s [] (flag ∷ [])
      (MkRawConEntry "only" [] (RDataCon 0 0 [] ∷ []) ∷ [])
    ∷ MkRawDataEntry "Pack" s (flag ∷ []) []
      (MkRawConEntry "put" (payload ∷ []) [] ∷ [])
    ∷ MkRawDataEntry "H" s [] (flag ∷ (QOmega , REl (RSTyp high) (RPi QOmega (snd flag) universe)) ∷ [])
      (MkRawConEntry "wrap" [] (RDataCon 0 0 [] ∷ RLam (RData 1 [] (RVar 0 ∷ [])) ∷ []) ∷ []) ∷ [])
    (MkRawRecEntry "Pair" s False False [] (flag ∷ payload ∷ [])
    ∷ MkRawRecEntry "Box" s False False (flag ∷ []) (payload ∷ []) ∷ [])
  open SC.Scoped rs
  instance
    @0 ig : Globals
    ig = buildGlobals rs
  open module @0 G = Globals ig

opaque
  unfolding ScopeThings RScope ScopeCheckThings lookupNameRinTel etaProjTermS DT.compare-spine FT.align SCG.derive-bound TS.run
  checked : ok (checkRawSignature (fuel 15))
  checked = tt
  instance
    @0 sig : Signature
    sig = fst (extract (checkRawSignature (fuel 15)) checked)

  @0 B D : NameData
  B = ⟨ "B" ⟩ (Zero ⟨ IsZero refl ⟩)
  D = ⟨ "D" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)
  @0 pair box : NameRec
  pair = ⟨ "Pair" ⟩ (Zero ⟨ IsZero refl ⟩)
  box = ⟨ "Box" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)
  @0 second : NameProj pair
  second = ⟨ "f" ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)
  @0 bool : Type mempty
  bool = El levelSort (TData B TSNil TSNil)
  @0 no yes only : Term mempty
  no = TDataCon {d = B} (⟨ "no" ⟩ (Zero ⟨ IsZeroR refl ⟩)) TSNil
  yes = TDataCon {d = B} (⟨ "yes" ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) TSNil
  only = TDataCon {d = D} (⟨ "only" ⟩ (Zero ⟨ IsZeroR refl ⟩)) TSNil
  @0 indexed boxed : Term mempty → Type mempty
  indexed i = El levelSort (TData D TSNil (TSCons i TSNil))
  boxed i = El levelSort (TRec box (TSCons i TSNil))

  @0 args : TermS mempty (recFieldScope pair)
  args = TSCons no (TSCons only TSNil)
  @0 pair-ty : Type mempty
  pair-ty = El levelSort (TRec pair TSNil)
  @0 pair-typed : CtxEmpty ⊢ TRecCon pair args ∶ pair-ty
  pair-typed = TyRecCon {rn = pair} {pars = TSNil} (TyCons (TyDataCon {d = B} {pars = TSNil} TyNil) (TyCons (TyDataCon {d = D} {pars = TSNil} TyNil) TyNil))

  -- The second field is stored at D no. Its projection type mentions
  -- the first projection of the annotated record instead.
  @0 annotated : Term mempty
  annotated = TAnn (TRecCon pair args) pair-ty
  @0 target : Type mempty
  target = projectionType CtxEmpty (etaProjTermS (sing (recFieldScope pair)) (TProj {rn = pair} annotated))
    (sigRecs sig pair) TSNil second

  @0 test : (a b : Type mempty) → Set
  test a b = ok (runTCM (DT.bridge CtxEmpty a b) (MkTCEnv (sing sig) (fuel 12)))
  @0 data-transport : test (indexed no) (indexed (TAnn no bool))
  data-transport = tt
  @0 record-transport : test (boxed no) (boxed (TAnn no bool))
  record-transport = tt
  @0 bad-index : test (indexed no) (indexed yes) → ⊥
  bad-index ()
  @0 bad-parameter : test (boxed no) (boxed yes) → ⊥
  bad-parameter ()

  @0 project-test : Type mempty → Set
  project-test a = ok (runTCM
    (DT.project {rn = pair} second a (TyConv pair-typed CTypeRefl))
    (MkTCEnv (sing sig) (fuel 12)))
  @0 dependent-projection : project-test target
  dependent-projection = tt
  @0 wrong-projection : project-test (indexed yes) → ⊥
  wrong-projection ()

  @0 stable-projection : CastStable CtxEmpty (indexed no) target
  stable-projection = DT.after (extract
    (runTCM (DT.bridge CtxEmpty (indexed no) target) (MkTCEnv (sing sig) (fuel 12))) tt)

  -- Pack p stores a field of type D p. Change the parameter without
  -- rechecking the stored constructor, and reject a conflicting index.
  @0 pack : NameData
  pack = ⟨ "Pack" ⟩ (Suc (Suc Zero) ⟨ IsSuc (IsSuc (IsZero refl)) ⟩)
  @0 put : NameDataCon pack
  put = ⟨ "put" ⟩ (Zero ⟨ IsZeroR refl ⟩)
  @0 fields-test : Term mempty → Set
  fields-test i = ok (runTCM
    (FT.fields {d = pack} {c = put} {args = TSCons only TSNil} {Γ = CtxEmpty} (TSCons i TSNil)
      (TyConv (TyDataCon {d = pack} {c = put} {pars = TSCons no TSNil}
        (TyCons (TyDataCon {d = D} {pars = TSNil} TyNil) TyNil)) CTypeRefl))
    (MkTCEnv (sing sig) (fuel 12)))
  @0 fields-ok : fields-test (TAnn no bool)
  fields-ok = tt
  @0 fields-wrong : fields-test yes → ⊥
  fields-wrong ()

  -- Motive D i uses the bound index. The selected branch returns
  -- D no, while the case requests D (no : B). No validator fallback.
  @0 tag : NameDataCon D
  tag = ⟨ "only" ⟩ (Zero ⟨ IsZeroR refl ⟩)
  @0 motive : Type (mempty ◂▸ dataIxScope D ▸ "z")
  motive = El levelSort (TData D TSNil (TSCons (TVar (⟨ "i" ⟩ inThere inHere)) TSNil))
  @0 branch-test : Term mempty → Set
  branch-test i = ok (runTCM
    (CR.dispatch {y = "z"} {d = D} {u = only} {c = tag} {us = TSNil}
      {pars = TSNil} {ixs = TSCons i TSNil} {ret = motive} EvCDataCon
      (TyBBranch tag only (TyDataCon {d = D} {c = tag} {pars = TSNil} TyNil)))
    (MkTCEnv (sing sig) (fuel 12)))
  @0 motive-ok : branch-test (TAnn no bool)
  motive-ok = tt
  @0 motive-wrong : branch-test yes → ⊥
  motive-wrong ()

  -- Exercise the derived conversions in isolation so a successful
  -- comparison of the instantiated types cannot mask a regression.
  @0 derived-fields : Term mempty → Set
  derived-fields i = ok (runTCM
    (FT.by-parameters {d = pack} put {Γ = CtxEmpty} {ps = TSCons no TSNil}
      {args = TSCons only TSNil} (TSCons i TSNil)
      (TyCons (TyDataCon {d = D} {pars = TSNil} TyNil) TyNil))
    (MkTCEnv (sing sig) (fuel 12)))
  @0 derived-fields-ok : derived-fields (TAnn no bool)
  derived-fields-ok = tt
  @0 derived-fields-wrong : derived-fields yes → ⊥
  derived-fields-wrong ()

  @0 derived-case : Term mempty → Set
  derived-case i = ok (runTCM
    (GC.Selected.result-conversion {y = "z"} {d = D} tag TSNil TSNil motive only
      {u = TAnn only (indexed no)} (TSCons i TSNil) (EvCAnn EvCDataCon))
    (MkTCEnv (sing sig) (fuel 12)))
  @0 derived-case-ok : derived-case (TAnn no bool)
  derived-case-ok = tt
  @0 derived-case-wrong : derived-case yes → ⊥
  derived-case-wrong ()

  @0 field-values : ∀ (f : NameProj pair) → SCG.Before (SCG.position f) (SCG.position second) →
    Σ[ v ∈ Term mempty ] (EvalC (lookupNameRinTermS args f) v × IsStableWHNF v)
  field-values (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) _ = no , EvCDataCon , tt
  field-values (⟨ _ ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) ()
  field-values (⟨ _ ⟩ (Suc (Suc n) ⟨ IsSucR (IsSucR ()) ⟩))

  @0 present : ∀ {A : Set} → Maybe A → Set
  present (Just _) = ⊤
  present Nothing = ⊥
  @0 witness : ∀ {A : Set} (m : Maybe A) → present m → A
  witness (Just x) _ = x
  witness Nothing ()

  @0 derived-projection : CtxEmpty ⊢ indexed no ≅ᵀ target
  derived-projection = SCG.projection {rn = pair} {ps = TSNil} {qs = TSNil}
    {u = annotated} {us = args}
    (witness (SCG.derive-fields (recConArgTel (sigRecs sig pair))) tt)
    SCG.done (EvCAnn EvCRecCon) (sing (recFieldScope pair)) second field-values

  -- F : (i : B) → D i → Set. Compare (x : D i) → F i x
  -- across a change of i, retaining both the outer and fresh variables.
  @0 F ident : NameIn defScope
  F = ⟨ "F" ⟩ (Zero ⟨ IsZero refl ⟩)
  ident = ⟨ "id" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)
  @0 dependent : Type (mempty ▸ "i")
  dependent = El (funSort levelSort levelSort)
    (TPi QOmega "x" (El levelSort (TData D TSNil (TSCons (TVar (⟨ "i" ⟩ inHere)) TSNil)))
      (El levelSort (TApp (TApp (TDef F) (TVar (⟨ "i" ⟩ inThere inHere))) (TVar (⟨ "x" ⟩ inHere)))))
  @0 dependent-pi : CtxEmpty ⊢ substType (SNil ▹ "i" ↦ no) dependent
    ≅ᵀ substType (SNil ▹ "i" ↦ TAnn no bool) dependent
  dependent-pi = SCG.change (witness (SCG.derive dependent) tt)
    (SCG.extend SCG.empty (common (evalC-reduces EvCDataCon) (evalC-reduces (EvCAnn EvCDataCon)) tt))

  @0 universe-ok : present (SCG.derive (sortType {α = mempty} levelSort))
  universe-ok = tt

  -- A definition with a body must reduce. Even a stuck definition
  -- cannot take a third argument once its result is a universe.
  @0 reducible-head : present (SCG.inspect-head (TApp (TDef ident) no)) → ⊥
  reducible-head ()
  @0 over-applied : present (SCG.inspect-head (TApp (TApp (TApp (TDef F) no) only) no)) → ⊥
  over-applied ()

  -- The complete type (f : B → Set) → f i is admissible. Its body
  -- alone would let substitution replace f by a reducible function.
  @0 open-body : Type (mempty ▸ "i" ▸ "f")
  open-body = El levelSort (TApp (TVar (⟨ "f" ⟩ inHere)) (TVar (⟨ "i" ⟩ inThere inHere)))
  @0 higher : Type (mempty ▸ "i")
  higher = El (funSort (funSort levelSort (sucSort levelSort)) levelSort)
    (TPi QOmega "f" (El (funSort levelSort (sucSort levelSort))
      (TPi QOmega "x" (El levelSort (TData B TSNil TSNil)) (sortType levelSort))) open-body)
  @0 bound-ok : CtxEmpty ⊢ substType (SNil ▹ "i" ↦ no) higher
    ≅ᵀ substType (SNil ▹ "i" ↦ TAnn no bool) higher
  bound-ok = SCG.change (witness (SCG.derive higher) tt)
    (SCG.extend SCG.empty (common (evalC-reduces EvCDataCon) (evalC-reduces (EvCAnn EvCDataCon)) tt))

  @0 open-rejected : present (SCG.derive open-body) → ⊥
  open-rejected ()

  -- The open body f i becomes admissible once both images of f
  -- are the lambda λ j → D j. The arguments differ by an annotation.
  @0 family-fn : ∀ {@0 α} → Term α
  family-fn = TLam "x" (TData D TSNil (TSCons (TVar (⟨ "x" ⟩ inHere)) TSNil))
  @0 env : Term mempty → (mempty ▸ "i" ▸ "f") ⇒ mempty
  env i = (SNil ▹ "i" ↦ i) ▹ "f" ↦ family-fn
  @0 beta-images : CtxEmpty ⊢ substType (env no) open-body ≅ᵀ substType (env (TAnn no bool)) open-body
  beta-images = witness (SCG.at-images {Γ = CtxEmpty} {σ = env no} {τ = env (TAnn no bool)}
    open-body (SCG.extend (SCG.extend SCG.empty
      (common (evalC-reduces EvCDataCon) (evalC-reduces (EvCAnn EvCDataCon)) tt)) same)) tt

  @0 beta-motive : Type (mempty ◂▸ dataIxScope D ▸ "z")
  beta-motive = El levelSort (TApp family-fn (TVar (⟨ "i" ⟩ inThere inHere)))
  @0 beta-case : Term mempty → Set
  beta-case i = ok (runTCM
    (GC.Selected.result-conversion {y = "z"} {d = D} tag TSNil TSNil beta-motive only
      {u = only} (TSCons i TSNil) EvCDataCon)
    (MkTCEnv (sing sig) (fuel 12)))
  @0 beta-case-ok : beta-case (TAnn no bool)
  beta-case-ok = tt
  @0 beta-case-wrong : beta-case yes → ⊥
  beta-case-wrong ()

  @0 identity : Term mempty
  identity = TLam "i" (TVar (⟨ "i" ⟩ inHere))
  @0 id-join : Join CtxEmpty (TApp identity no) (TApp identity (TAnn no bool))
  id-join = SCG.identity-join EvCLam EvCLam EvCDataCon (EvCAnn EvCDataCon) tt

  -- A real function index. The validator must construct the lambda
  -- comparison itself and specialize the variable-headed motive f i.
  @0 H : NameData
  H = ⟨ "H" ⟩ (Suc (Suc (Suc Zero)) ⟨ IsSuc (IsSuc (IsSuc (IsZero refl))) ⟩)
  @0 wrap : NameDataCon H
  wrap = ⟨ "wrap" ⟩ (Zero ⟨ IsZeroR refl ⟩)
  @0 variable-motive : Type (mempty ◂▸ dataIxScope H ▸ "z")
  variable-motive = El levelSort (TApp (TVar (⟨ "i" ⟩ inThere inHere))
    (TVar (⟨ "i" ⟩ inThere (inThere inHere))))
  @0 variable-case : Term mempty → Set
  variable-case fn = ok (runTCM
    (GC.Selected.result-conversion {y = "z"} {d = H} wrap TSNil TSNil variable-motive only
      {u = TDataCon {d = H} wrap TSNil} (TSCons (TAnn no bool) (TSCons fn TSNil)) EvCDataCon)
    (MkTCEnv (sing sig) (fuel 24)))
  @0 variable-ok : variable-case family-fn
  variable-ok = tt
  @0 constant-fn : Term mempty
  constant-fn = TLam "x" (TData B TSNil TSNil)
  @0 variable-wrong : variable-case constant-fn → ⊥
  variable-wrong ()

  -- (λ i → case i of no → (λ j → D j) i | yes → B) i
  -- The no branch retains the original index, including annotations.
  @0 falseC trueC : NameDataCon B
  falseC = ⟨ "no" ⟩ (Zero ⟨ IsZeroR refl ⟩)
  trueC = ⟨ "yes" ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)
  @0 fnType : ∀ {@0 α} → Type α
  fnType = El (funSort levelSort (sucSort levelSort))
    (TPi QOmega "x" (El levelSort (TData B TSNil TSNil)) (sortType levelSort))
  @0 inner : ∀ {@0 α} → Term α → Term α
  inner i = TApp (TAnn family-fn fnType) i
  @0 branches : ∀ {@0 α} → Term α → Branches α B (AllNameCon B)
  branches i =
    BsCons (BBranch (sing falseC) (sing (dataFieldScope {d = B} falseC)) (inner i))
      (BsCons (BBranch (sing trueC) (sing (dataFieldScope {d = B} trueC)) (TData B TSNil TSNil)) BsNil)
  @0 select : ∀ {@0 α} → Term α → Term α
  select i = TCase {x = "z"} B (sing (dataIxScope B)) i (branches i) (sortType levelSort)
  @0 nested : Term mempty → Term mempty
  nested i = TApp (TAnn (TLam "i" (select (TVar (⟨ "i" ⟩ inHere)))) fnType) i
  @0 annotated-no : Term mempty
  annotated-no = TAnn no bool
  @0 via-machine : Term mempty → Set
  via-machine i = ok (runTCM (DT.bridge CtxEmpty (El levelSort (nested no)) (El levelSort (nested i)))
    (MkTCEnv (sing sig) (fuel 48)))
  @0 machine-ok : via-machine annotated-no
  machine-ok = tt
  @0 machine-wrong : via-machine yes → ⊥
  machine-wrong ()

  @0 leaf : Term (mempty ▸ "i")
  leaf = TData D TSNil (TSCons (TVar (⟨ "i" ⟩ inHere)) TSNil)
  @0 leaves : SCG.Evaluated (unType (indexed no)) (unType (indexed annotated-no))
  leaves = SCG.results {t = leaf} {σ = SNil ▹ "i" ↦ no} {τ = SNil ▹ "i" ↦ annotated-no}
    tt (witness (SCG.derive-head leaf) tt) (SCG.extend SCG.empty
      (common (evalC-reduces EvCDataCon) (evalC-reduces (EvCAnn EvCDataCon)) tt))
    EvCData EvCData
  @0 calls : SCG.Evaluated (inner no) (inner annotated-no)
  calls = SCG.beta-evaluated (EvCAnn EvCLam) (EvCAnn EvCLam) leaves
  @0 selections : SCG.Evaluated (select no) (select annotated-no)
  selections = SCG.case-evaluated {d = B} {c = falseC} {us = TSNil} {vs = TSNil}
    {b = inner no} {e = inner annotated-no} EvCDataCon (EvCAnn EvCDataCon) refl refl calls
  @0 composed : SCG.Evaluated (nested no) (nested annotated-no)
  composed = SCG.beta-evaluated (EvCAnn EvCLam) (EvCAnn EvCLam) selections
  @0 nested-after : CastStable CtxEmpty (El levelSort (nested no)) (El levelSort (nested annotated-no))
  nested-after = SCG.evaluated-after {s = levelSort} composed

  -- The other branch computes successfully at its own result type.
  @0 other-branch : ok (runTCM
    (DT.bridge CtxEmpty (El levelSort (nested yes)) bool)
    (MkTCEnv (sing sig) (fuel 48)))
  other-branch = tt

  -- A single common weak head cannot establish this conversion.
  @0 run-no : ∀ {i} → EvalC i no → EvalC (nested i) (unType (indexed i))
  run-no {i} ev = transport (λ j → EvalC (nested i) (unType (indexed j)))
    (substTerm-id (singScope CtxEmpty) i) (EvCAppBeta (EvCAnn EvCLam)
      (EvCCaseBranch ev refl (EvCAppBeta (EvCAnn EvCLam) EvCData)))
  @0 distinct-results : Join CtxEmpty (nested no) (nested annotated-no) → ⊥
  distinct-results (common p q _) with trans
    (ReducesTo-det (evalC-reduces (run-no EvCDataCon)) p)
    (ReducesTo-det q (evalC-reduces (run-no (EvCAnn EvCDataCon))))
  ... | ()

  -- Build both typed substitutions from a single left-to-right
  -- comparison. The second field is checked at D no on both sides.
  @0 input : Telescope mempty (recFieldScope pair)
  input = recConArgTel (sigRecs sig pair)
  @0 other-args : TermS mempty (recFieldScope pair)
  other-args = TSCons annotated-no (TSCons only TSNil)
  @0 checked-input : DT.Spine CtxEmpty args other-args (substTelescope SNil input)
  checked-input = extract (runTCM
    (DT.compare-spine CtxEmpty args other-args (substTelescope SNil input))
    (MkTCEnv (sing sig) (fuel 24))) tt

  @0 source : Context (mempty ◂▸ recFieldScope pair)
  source = addContextTel CtxEmpty input
  @0 substitutions : TS.Pair source CtxEmpty (extSubst SNil args) (extSubst SNil other-args)
  substitutions = TS.telescope TS.empty (witness (SCG.derive-fields input) tt)
    checked-input (tt , (tt , (tt , tt) , tt) , tt , tt , tt)

  -- f : (k : B) → D k → Set remains bound. Replay f i x across
  -- i ↦ no and i ↦ (no : B), x ↦ only. Both images must be typed.
  @0 domain : Type (mempty ◂▸ recFieldScope pair)
  domain = getType sig F
  @0 two-apps : Type ((mempty ◂▸ recFieldScope pair) ▸ "f")
  two-apps = El levelSort (TApp (TApp (TVar (⟨ "f" ⟩ inHere))
    (TVar (⟨ "f" ⟩ inThere (inThere inHere)))) (TVar (⟨ "f" ⟩ inThere inHere)))
  @0 two-typed : source , "f" ∶ domain ⊢ unType two-apps ∶ sortType levelSort
  two-typed = TyApp (TyApp TyTVar TyTVar) TyTVar

  @0 two-formed : TS.Formed (CtxEmpty , "f" ∶ substType (extSubst SNil args) domain)
    (substType (liftBindSubst (extSubst SNil args)) two-apps)
    (substType (liftBindSubst (extSubst SNil other-args)) two-apps)
  two-formed = TS.open-images {x = "f"} {a = domain} {b = two-apps} substitutions
    (witness (SCG.derive domain) tt)
    (witness (SCG.derive-bound domain two-apps (SCG.derive two-apps)) tt)
    two-typed ((tt , tt) , tt)

  @0 free-spine-rejected : present (SCG.derive two-apps) → ⊥
  free-spine-rejected ()

  -- The source type is checked once. Its head is an annotated lambda
  -- application, so the structural family recognizer cannot solve it.
  @0 open-index : Term (mempty ◂▸ recFieldScope pair)
  open-index = TVar (⟨ "f" ⟩ inThere inHere)
  @0 open-call : Type (mempty ◂▸ recFieldScope pair)
  open-call = El levelSort (inner open-index)
  @0 call-typed : source ⊢ unType open-call ∶ sortType levelSort
  call-typed = TyApp (TyAnn (TyLMax TyLZero (TyLSuc TyLZero)) (TyPi TyLZero (TyLSuc TyLZero) (TyData TyNil TyNil) (TyType TyLZero)) (TyLam (TyData TyNil (TyCons TyTVar TyNil)))) TyTVar
  @0 call-formed : TS.Formed CtxEmpty (El levelSort (inner no)) (El levelSort (inner annotated-no))
  call-formed = witness (TS.checked-images (fuel 8) substitutions open-call call-typed
    (((tt , tt) , (tt , tt , (tt , tt) , tt) , tt , tt , tt) , tt)) tt

  -- Compute the no branch with an open index still in its body.
  @0 choose-no : ∀ {@0 α} → Term α → Term α
  choose-no i = TCase {x = "z"} B (sing (dataIxScope B)) (TDataCon {d = B} falseC TSNil)
    (branches i) (sortType levelSort)
  @0 open-result : Term (mempty ◂▸ recFieldScope pair)
  open-result = TData D TSNil (TSCons open-index TSNil)
  @0 trace : TS.Uniform (choose-no open-index) open-result
  trace = snd (witness (TS.run (fuel 12) (choose-no open-index)) tt)
  @0 paired-run : SCG.Evaluated (choose-no no) (choose-no annotated-no)
  paired-run = TS.evaluations substitutions trace
    (witness (SCG.derive-head (TData D TSNil (TSCons open-index TSNil))) tt)
  @0 needs-index : present (TS.run (fuel 12) (select open-index)) → ⊥
  needs-index ()

  @0 computing-motive : Type (mempty ◂▸ dataIxScope D ▸ "z")
  computing-motive = El levelSort (choose-no (TVar (⟨ "i" ⟩ inThere inHere)))
  @0 computed-case : Term mempty → Set
  computed-case i = ok (runTCM
    (GC.Selected.result-conversion {y = "z"} {d = D} tag TSNil TSNil computing-motive only
      {u = only} (TSCons i TSNil) EvCDataCon)
    (MkTCEnv (sing sig) (fuel 24)))
  @0 computed-ok : computed-case annotated-no
  computed-ok = tt
  @0 computed-wrong : computed-case yes → ⊥
  computed-wrong ()

  @0 defined-call : Term (mempty ◂▸ recFieldScope pair)
  defined-call = TApp (TDef ident) (TDataCon {d = B} falseC TSNil)
  @0 defined-trace : present (TS.run (fuel 12) defined-call)
  defined-trace = tt

  -- Uniform evaluation stopped at this very scrutinee (needs-index).
  -- The left and right environments provide no and (no : B).
  @0 demanded : SCG.Evaluated (select no) (select annotated-no)
  demanded = witness (TS.paired (fuel 12) (select open-index) (TS.agreement substitutions)) tt

  @0 demanded-motive : Type (mempty ◂▸ dataIxScope D ▸ "z")
  demanded-motive = El levelSort (select (TVar (⟨ "i" ⟩ inThere inHere)))
  @0 demanded-case : Term mempty → Set
  demanded-case i = ok (runTCM
    (GC.Selected.result-conversion {y = "z"} {d = D} tag TSNil TSNil demanded-motive only
      {u = only} (TSCons i TSNil) EvCDataCon)
    (MkTCEnv (sing sig) (fuel 24)))
  @0 demanded-ok : demanded-case annotated-no
  demanded-ok = tt
  @0 demanded-wrong : demanded-case yes → ⊥
  demanded-wrong ()

  -- The outer case binds a field, which the inner case must inspect.
  @0 unpack : Term (mempty ▸ "p")
  unpack = TCase {x = "z"} pack (sing (dataIxScope pack)) (TVar (⟨ "p" ⟩ inHere))
    (BsCons (BBranch (sing put) (sing (dataFieldScope {d = pack} put))
      (TCase {x = "z"} D (sing (dataIxScope D)) (TVar (⟨ "f" ⟩ inHere))
        (BsCons (BBranch (sing tag) (sing (dataFieldScope {d = D} tag))
          (TData B TSNil TSNil)) BsNil) (sortType levelSort))) BsNil)
    (sortType levelSort)
  @0 packed : Term mempty
  packed = TDataCon {d = pack} put (TSCons only TSNil)
  @0 packed-ty : Type mempty
  packed-ty = El levelSort (TData pack (TSCons no TSNil) TSNil)
  @0 unpack-joins : SCG.Related CtxEmpty (SNil ▹ "p" ↦ packed)
    (SNil ▹ "p" ↦ TAnn packed packed-ty)
  unpack-joins = SCG.extend SCG.empty
    (common (evalC-reduces EvCDataCon) (evalC-reduces (EvCAnn EvCDataCon)) tt)
  @0 nested-selected : present (TS.paired (fuel 12) unpack unpack-joins)
  nested-selected = tt
  @0 insufficient-fuel : present (TS.paired (fuel 1) unpack unpack-joins) → ⊥
  insufficient-fuel ()

  -- The source contains an actual TyCase. Neither substituted case
  -- needs to go through the type checker again.
  @0 open-select : Type (mempty ◂▸ recFieldScope pair)
  open-select = El levelSort (select open-index)
  @0 select-typed : source ⊢ unType open-select ∶ sortType levelSort
  select-typed = TyCase {d = B} {pars = TSNil} {ixs = TSNil} refl
    (TyType TyLZero)
    (TyBsCons (TyBBranch falseC (inner open-index) call-typed)
      (TyBsCons (TyBBranch trueC (TData B TSNil TSNil) (TyData TyNil TyNil)) TyBsNil))
    TyTVar
  @0 selected-formed : TS.Formed CtxEmpty (El levelSort (select no)) (El levelSort (select annotated-no))
  selected-formed = extract (runTCM (CR.certify-images substitutions open-select select-typed)
    (MkTCEnv (sing sig) (fuel 24))) tt

  -- A lambda wrapping the case also replays, even when the argument
  -- is open and the branch choice must wait for substitution.
  @0 delayed : Type (mempty ◂▸ recFieldScope pair)
  delayed = El levelSort (TApp (TLam "i" (select (TVar (⟨ "i" ⟩ inHere)))) open-index)
  @0 delayed-run : present (TS.paired (fuel 16) (unType delayed) (TS.agreement substitutions))
  delayed-run = tt
