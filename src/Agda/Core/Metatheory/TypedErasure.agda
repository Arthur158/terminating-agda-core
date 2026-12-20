{-# OPTIONS --erasure #-}

-- | Mechanized Metatheory (Iteration 22): Type-Indexed Production Erasure (`TErases`).
--
--   Fixes Audit Finding 3.3 (`IsQOmegaFn-counterexample` in `Assumptions.agda`) COMPLETELY:
--     1. Eliminates `IsQOmegaFn` altogether by indexing erasure by the Core type `a : Type α`,
--        directly matching `Checkers/Erasure.agda` and `Verify.hs` (`TELam q` binds at the exact
--        quantity `q` of `TPi q x a b`).
--     2. Unifies ALL 4 production erasure mechanisms simultaneously:
--        `Prop` proof irrelevance (`TEBoxProp`), Type erasure (`TEBoxType`),
--        Universe-level erasure (`TEBoxLevel`), and `@0` QTT erasure (`TEApp0`, `TECons0`,
--        `TELet0`, `TECaseEmpty`, `TECaseForced`, `TDEFun0`).
--     3. Proves UNCONDITIONAL bridges (ZERO assumptions!):
--          • `TErases-to-Erases` (direct embedding into production `Rules/Erasure.agda`!)
--          • `TErases-to-TyTerm` (every `TErases` carries a valid `TyTerm`!)
--          • `TErases-Q0-unused` (no `@0` variable can appear free in `e`!)
--     4. Proves full weakening (`TErases-wk`), full substitution (`TErases-subst`), and
--        FULL Big-Step Core → `λ□` Erasure Simulation (`TErases-sim`) + `TErases-preserves-lit`
--        & `TErases-preserves-nullary` across ALL 4 erasure mechanisms (including `Prop`!).
--
--   ZERO postulates, ZERO `trustMe`, ZERO `{-# TERMINATING #-}`.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Syntax.Erased
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Unification
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.WellFormed
open import Agda.Core.Rules.Erasure
open import Agda.Core.Checkers.OptimizeErased using (isVarUsedE)
open import Agda.Core.Metatheory.ErasedCorrectness
  using ( ⊥-elim; coerce-subRefl; coerce-subTrans; coerce-subBindDrop-subRefl; coerce-subBindKeep-there
        ; _≈ES_; compESubst; lookupESubst-cons-there; lookupESubst-weaken; lookup-compESubst; compESubst-cons-lift
        ; substETerm-id; substETerm-comp; substETerm-ext; substETerm-wk; weakenETerm-subst
        ; EvalE; EvBox; EvCon; EvRecCon; EvLam; EvLit; EvDefSome; EvDefNone
        ; EvLet; EvAppBox; EvAppBeta; EvProjBox; EvProjRec; EvCaseBox; EvCaseBranch; EvCaseAbsurd )
open import Agda.Core.Metatheory.ErasureCorrectness
  using ( Erases-Q0-unused
        ; EvalC; EvCLam; EvCDataCon; EvCRecCon; EvCLit; EvCData; EvCRec; EvCPi
        ; EvCSort; EvCLevel; EvCLZero; EvCLSuc; EvCLMax; EvCPrimTy
        ; EvCDefSome; EvCDefNone; EvCLet; EvCAnn; EvCAppBeta; EvCProjRec; EvCCaseBranch
        ; allAbsurd-wk; allAbsurd-subst; weakenETerm-substEBoxes; substETerm-substEBoxes
        ; QtyWkPres; qtyWkPres-lift; qtyWkPres-extList; qtyWkPres-extR
        ; lookupSubst-cons-there; lookupSubst-weaken )
open import Agda.Core.Metatheory.CoreSyntaxAlgebra
open import Agda.Core.Metatheory.CoreTypingMetatheory
  using ( sing-eq; just-inj; cong₃; weaken-typeSort; weaken-unType; weaken-sortType
        ; lookup-weakenSubst-idSubst; lookupNameRinTermS-there; lookupNameRinTel-there
        ; ReducesTo-det; CtxWk; wkVar; wkLet )
open import Agda.Core.Metatheory.CoreSubjectReduction
  using ( TypeHead; HKSort; HKLevel; HKPrimTy; HKPi; HKData; HKRec
        ; ReducesToHead; ReducesToHead-unique
        ; ReducesTo-refl-Sort; ReducesTo-refl-Level; ReducesTo-refl-PrimTy
        ; ReducesTo-refl-Pi; ReducesTo-refl-Data; ReducesTo-refl-Rec
        ; ConvType-preserves-prop; piSort-isProp-inv
        ; Canonical-TLit; Canonical-TDataCon; Canonical-TRecCon; Canonical-TLam
        ; TyLit-not-prop; TyDataCon-nonprop-not-prop; propElimOk-prop-to-set-absurd
        ; substSort-preserves-prop; substSort-piSort; subst-typeSort; subst-sortType
        ; subst-getType; subst-instDataParTel; subst-instDataIxTel; subst-instDataSort
        ; subst-instConIndTel; subst-instConIx; subst-instRecParTel; subst-instRecConArgTel
        ; subst-instRecSort; subst-dataConstructorType; subst-recordConstructorType
        ; subst-propProjOk; subst-etaProjTermS; subst-projectionType; subst-caseReturnType
        ; substType-substTop; substTel-substTop; substTerm-extSubst; composeSubst-liftBind-cons
        ; substTerm-SNil-id; substType-SNil-id; substType-weaken-drop; subst-lookupNameRinTermS
        ; lookupNameRinTel-cons-step; TyTermS-lookup; SpineHeadSafe
        ; ctxWk-refl; ctxWk-drop-extend; ctxWk-drop-let; ctxWk-comp
        ; CtxSubst; substWk; ctxSubst-apply; ctxSubst-keep-extend; ctxSubst-keep-let; ctxSubst-empty )
open import Agda.Core.Metatheory.Assumptions
open import Agda.Core.Metatheory.ReductionSubst
  using ( ReducesTo-subst-TDataCon; ReducesTo-subst-TSort; ReducesTo-subst-TLevel )
open import Agda.Core.Metatheory.ConversionSubst

module Agda.Core.Metatheory.TypedErasure
  {{@0 globals : Globals}}
  {{@0 sig     : Signature}}
  where

private open module @0 G = Globals globals

private variable
  @0 x y z     : Name
  @0 α β γ     : Scope Name
  @0 rβ rγ     : RScope Name
  @0 d         : NameData
  @0 c         : NameDataCon d
  @0 cs        : RScope (NameDataCon d)
  @0 rn        : NameRec
  @0 u v w     : Term α
  @0 a b       : Type α
  @0 k l s     : Sort α

private
  infixr 2 _∧_
  _∧_ : Set → Set → Set
  A ∧ B = Σ A (λ _ → B)

  @0 transport₂ : ∀ {A B : Set} {x1 y1 : A} {x2 y2 : B} (P : A → B → Set)
                → x1 ≡ y1 → x2 ≡ y2 → P x1 x2 → P y1 y2
  transport₂ _ refl refl q = q

  @0 q0-neq-qomega : Q0 ≡ QOmega → ⊥
  q0-neq-qomega ()

  @0 true-neq-false : True ≡ False → ⊥
  true-neq-false ()

  @0 telQtys-subst : ∀ {@0 α' β' rδ} (σ : α' ⇒ β') (tel : Telescope α' rδ)
                   → telQtys (substTelescope σ tel) ≡ telQtys tel
  telQtys-subst _ EmptyTel = refl
  telQtys-subst σ (ExtendTel q _ _ rest) = cong (q ∷_) (telQtys-subst (liftBindSubst σ) rest)

  @0 telQtys-weaken : ∀ {@0 α' β' rδ} (p : α' ⊆ β') (tel : Telescope α' rδ)
                    → telQtys (weakenTel p tel) ≡ telQtys tel
  telQtys-weaken _ EmptyTel = refl
  telQtys-weaken p (ExtendTel q _ _ rest) = cong (q ∷_) (telQtys-weaken (subBindKeep p) rest)

---------------------------------------------------------------------------------------------------
                 {- Part 1: Type-Indexed Production Erasure Relation (`TErases`) -}
---------------------------------------------------------------------------------------------------

data TErases        (Γ : Context α) (qenv : QtyEnv α) : Term α → Type α → ETerm α → Set
data TErasesTermS   (Γ : Context α) (qenv : QtyEnv α) : {@0 rβ : RScope Name} → TermS α rβ → Telescope α rβ → List (ETerm α) → Set
data TErasesBranch  (Γ : Context α) (qenv : QtyEnv α) {@0 d : NameData} (pars : TermS α (dataParScope d))
                    (ixs : TermS α (dataIxScope d)) (u : Term α) (ret : Type (α ◂▸ dataIxScope d ▸ x))
                    : {@0 c : NameDataCon d} → Branch α c → EBranch α c → Set
data TErasesBrs     (Γ : Context α) (qenv : QtyEnv α) {@0 d : NameData} (pars : TermS α (dataParScope d))
                    (ixs : TermS α (dataIxScope d)) (u : Term α) (ret : Type (α ◂▸ dataIxScope d ▸ x))
                    : {@0 cs : RScope (NameDataCon d)} → Branches α d cs → EBranches α d cs → Set
data TForcedBranch  (Γ : Context α) (qenv : QtyEnv α) {@0 d : NameData} (pars : TermS α (dataParScope d))
                    (ixs : TermS α (dataIxScope d)) (u : Term α) (ret : Type (α ◂▸ dataIxScope d ▸ x))
                    : {@0 cs : RScope (NameDataCon d)} → Branches α d cs → ETerm α → Set

data TErases {α} Γ qenv where
  -- 1. `Prop` proof erasure:
  TEBoxProp :
      {s : Sort α} {ta : Term α}
    → Γ ⊢ u ∶ El s ta
    → isPropSort s ≡ True
    → TErases Γ qenv u (El s ta) EBox

  -- 2. Type erasure (`u : TSort l`):
  TEBoxType :
      {s : Sort α} {ta : Term α} {l : Sort α}
    → Γ ⊢ u ∶ El s ta
    → ReducesTo Γ ta (TSort l)
    → TErases Γ qenv u (El s ta) EBox

  -- 3. Universe-level erasure (`u : TLevel`):
  TEBoxLevel :
      {s : Sort α} {ta : Term α}
    → Γ ⊢ u ∶ El s ta
    → ReducesTo Γ ta TLevel
    → TErases Γ qenv u (El s ta) EBox

  -- 4. Runtime variable & top-level definition (MUST have quantity `QOmega`):
  TEVar :
      (z : NameIn α)
    → lookupQtyEnv qenv z ≡ QOmega
    → TErases Γ qenv (TVar z) (lookupVar Γ z) (EVar z)

  TEDef :
      (f : NameIn defScope)
    → getDefQty sig f ≡ QOmega
    → TErases Γ qenv (TDef f) (getType sig f) (EDef f)

  -- 5. Constructor & record constructor (respects per-field `@0` quantities):
  TEDataCon :
      (d : NameData) (c : NameDataCon d)
      {pars : TermS α (dataParScope d)}
      {us : TermS α (dataFieldScope c)} {es : List (ETerm α)}
    → TErasesTermS Γ qenv us (instConIndTel (sigCons sig d c) pars) es
    → TErases Γ qenv (TDataCon {d = d} c us) (dataConstructorType (sigData sig d) (sigCons sig d c) pars us) (ECon d c es)

  TERecCon :
      (rn : NameRec)
      {pars : TermS α (recParScope rn)}
      {us : TermS α (recFieldScope rn)} {es : List (ETerm α)}
    → TErasesTermS Γ qenv us (instRecConArgTel (sigRecs sig rn) pars) es
    → TErases Γ qenv (TRecCon rn us) (recordConstructorType (sigRecs sig rn) pars) (ERecCon rn es)

  -- 6. Lambda abstraction: quantity `q` is DIRECTLY tied to `TPi q x a b` (NO `IsQOmegaFn`!):
  TELam :
      {q : Qty} {a : Type α} {b : Type (α ▸ x)}
      {body : Term (α ▸ x)} {ebody : ETerm (α ▸ x)}
    → TErases (Γ , x ∶ a) (QEExtend q qenv) body b ebody
    → TErases Γ qenv (TLam x body) (El (piSort (typeSort a) (typeSort b)) (TPi q x a b)) (ELam x ebody)

  -- 7. Function application (relevant `QOmega` vs erased `Q0` argument):
  TEApp :
      {k : Sort α} {a : Type α} {b : Type (α ▸ x)}
      {u v : Term α} {eu ev : ETerm α}
    → TErases Γ qenv u (El k (TPi QOmega x a b)) eu
    → TErases Γ qenv v a ev
    → TErases Γ qenv (TApp u v) (substTop (singScope Γ) v b) (EApp eu ev)

  TEApp0 :
      {k : Sort α} {a : Type α} {b : Type (α ▸ x)}
      {u v : Term α} {eu : ETerm α}
    → TErases Γ qenv u (El k (TPi Q0 x a b)) eu
    → Γ ⊢ v ∶ a
    → TErases Γ qenv (TApp u v) (substTop (singScope Γ) v b) (EApp eu EBox)

  -- 8. Record projection (target field MUST have quantity `QOmega`, respects `propProjOk`):
  TEProj :
      {rn : NameRec} {rsort : Sort α} {pars : TermS α (recParScope rn)}
      (f : NameProj rn)
      (rfields : Singleton (recFieldScope rn))
      (let rt    = sigRecs sig rn
           cargs = etaProjTermS rfields (TProj {rn = rn} u)
           pty   = projectionType Γ cargs rt pars f)
      {eu : ETerm α}
    → telQtyAt (recConArgTel rt) f ≡ QOmega
    → propProjOk rsort (typeSort pty) ≡ True
    → TErases Γ qenv u (El rsort (TRec rn pars)) eu
    → TErases Γ qenv (TProj {rn = rn} u f) pty (EProj rn eu (value (proj₂ f)))

  -- 9. Pattern matching (relevant `TECase`, empty `TECaseEmpty`, forced `@0` `TECaseForced`):
  TECase :
      {@0 y : Name} (d : NameData)
      (let dt = sigData sig d; ri = sing (dataIxScope d))
      {pars : TermS α (dataParScope d)} {ixs : TermS α (dataIxScope d)}
      {u : Term α} {bs : Branches α d (AllNameCon d)}
      {ret : Type (α ◂▸ dataIxScope d ▸ y)}
      {eu : ETerm α} {ebs : EBranches α d (AllNameCon d)}
    → propElimOk (instDataSort dt pars) (typeSort ret) bs ≡ True
    → caseMotiveCtx Γ d dt ri pars y ⊢ unType ret ∶ sortType (typeSort ret)
    → TErases Γ qenv u (dataType d (instDataSort dt pars) pars ixs) eu
    → TErasesBrs Γ qenv pars ixs u ret bs ebs
    → TErases Γ qenv (TCase {x = y} d ri u bs ret) (caseReturnType Γ u ixs ret) (ECase d eu ebs)

  TECaseEmpty :
      {@0 y : Name} (d : NameData)
      (let dt = sigData sig d; ri = sing (dataIxScope d))
      {pars : TermS α (dataParScope d)} {ixs : TermS α (dataIxScope d)}
      {u : Term α} {bs : Branches α d (AllNameCon d)}
      {ret : Type (α ◂▸ dataIxScope d ▸ y)}
    → propElimOk (instDataSort dt pars) (typeSort ret) bs ≡ True
    → caseMotiveCtx Γ d dt ri pars y ⊢ unType ret ∶ sortType (typeSort ret)
    → AllAbsurdBranches d bs
    → TyBranches Γ dt pars ixs u ret bs
    → Γ ⊢ u ∶ dataType d (instDataSort dt pars) pars ixs
    → TErases Γ qenv (TCase {x = y} d ri u bs ret) (caseReturnType Γ u ixs ret) EBox

  TECaseForced :
      {@0 y : Name} (d : NameData)
      (let dt = sigData sig d; ri = sing (dataIxScope d))
      {pars : TermS α (dataParScope d)} {ixs : TermS α (dataIxScope d)}
      {u : Term α} {bs : Branches α d (AllNameCon d)}
      {ret : Type (α ◂▸ dataIxScope d ▸ y)}
      {e : ETerm α}
    → propElimOk (instDataSort dt pars) (typeSort ret) bs ≡ True
    → caseMotiveCtx Γ d dt ri pars y ⊢ unType ret ∶ sortType (typeSort ret)
    → TForcedBranch Γ qenv pars ixs u ret bs e
    → Γ ⊢ u ∶ dataType d (instDataSort dt pars) pars ixs
    → TErases Γ qenv (TCase {x = y} d ri u bs ret) (caseReturnType Γ u ixs ret) e

  -- 10. Primitives, `let` (`QOmega` & `Q0`), annotations, and type conversion:
  TELit :
      (lit : Literal)
    → TErases Γ qenv (TLit lit) (El levelSort (TPrimTy (litType lit))) (ELit lit)

  TELet :
      {a : Type α} {b : Type (α ▸ x)}
      {u : Term α} {body : Term (α ▸ x)}
      {eu : ETerm α} {ev : ETerm (α ▸ x)}
    → TErases Γ qenv u a eu
    → TErases (CtxLet Γ x u a) (QEExtend QOmega qenv) body b ev
    → TErases Γ qenv (TLet x u body) (substTop (singScope Γ) u b) (ELet x eu ev)

  TELet0 :
      {a : Type α} {b : Type (α ▸ x)}
      {u : Term α} {body : Term (α ▸ x)}
      {ev : ETerm (α ▸ x)}
    → Γ ⊢ u ∶ a
    → TErases (CtxLet Γ x u a) (QEExtend Q0 qenv) body b ev
    → TErases Γ qenv (TLet x u body) (substTop (singScope Γ) u b) (ELet x EBox ev)

  TEAnn :
      {eu : ETerm α}
    → Γ ⊢ annotationLevel (typeSort a) ∶ levelType
    → Γ ⊢ unType a ∶ sortType (typeSort a)
    → TErases Γ qenv u a eu
    → TErases Γ qenv (TAnn u a) a eu

  TEConv :
      {e : ETerm α}
    → TErases Γ qenv u a e
    → Γ ⊢ a ≅ᵀ b
    → TErases Γ qenv u b e

data TErasesTermS {α} Γ qenv where
  TENil   : TErasesTermS Γ qenv TSNil EmptyTel []
  TECons  : ∀ {@0 rβ y} {u : Term α} {us : TermS α rβ} {a : Type α} {tel : Telescope (α ▸ y) rβ}
            {e : ETerm α} {es : List (ETerm α)}
          → TErases Γ qenv u a e
          → TErasesTermS Γ qenv us (substTelescope (idSubst (singScope Γ) ▹ y ↦ u) tel) es
          → TErasesTermS Γ qenv (TSCons {x = y} u us) (ExtendTel QOmega y a tel) (e ∷ es)
  TECons0 : ∀ {@0 rβ y} {u : Term α} {us : TermS α rβ} {a : Type α} {tel : Telescope (α ▸ y) rβ}
            {es : List (ETerm α)}
          → Γ ⊢ u ∶ a
          → TErasesTermS Γ qenv us (substTelescope (idSubst (singScope Γ) ▹ y ↦ u) tel) es
          → TErasesTermS Γ qenv (TSCons {x = y} u us) (ExtendTel Q0 y a tel) (EBox ∷ es)

data TErasesBranch {α} {x} Γ qenv {d} pars ixs u ret where
  TEBBranch :
      (c : NameDataCon d)
      (let con = sigCons sig d c; rF = sing (dataFieldScope c))
      {rhs : Term (α ◂▸ dataFieldScope c)} {erhs : ETerm (α ◂▸ dataFieldScope c)}
    → TErases (branchCtx Γ con pars) (extendQtyEnvList rF (telQtys (conIndTel con)) qenv)
              rhs (branchReturnType Γ c con rF pars ret) erhs
    → TErasesBranch Γ qenv pars ixs u ret (BBranch (sing c) rF rhs) (EBBranch (sing c) rF erhs)

  TEBAbsurd :
      (c : NameDataCon d)
      (let dt = sigData sig d; con = sigCons sig d c; rF = sing (dataFieldScope c))
    → UnificationStops (branchCtx Γ con pars) (branchIndexEq Γ dt con rF pars ixs)
    → TErasesBranch Γ qenv pars ixs u ret (BAbsurd (sing c) rF) (EBAbsurd (sing c) rF)

  TEBAbsurdRed :
      (c : NameDataCon d)
      (let rF = sing (dataFieldScope c))
      (c₀ : NameDataCon d) {args₀ : TermS α (dataFieldScope c₀)}
    → ReducesTo Γ u (TDataCon {d = d} c₀ args₀)
    → (c₀ ≡ c → ⊥)
    → TErasesBranch Γ qenv pars ixs u ret (BAbsurd (sing c) rF) (EBAbsurd (sing c) rF)

data TErasesBrs {α} {x} Γ qenv {d} pars ixs u ret where
  TEBsNil  : TErasesBrs Γ qenv pars ixs u ret BsNil EBsNil
  TEBsCons : ∀ {@0 c cs} {b : Branch α c} {bs : Branches α d cs} {eb : EBranch α c} {ebs : EBranches α d cs}
           → TErasesBranch Γ qenv pars ixs u ret b eb
           → TErasesBrs Γ qenv pars ixs u ret bs ebs
           → TErasesBrs Γ qenv pars ixs u ret (BsCons b bs) (EBsCons eb ebs)

data TForcedBranch {α} {x} Γ qenv {d} pars ixs u ret where
  TFBHere :
      (c : NameDataCon d)
      (let dt = sigData sig d; con = sigCons sig d c; rF = sing (dataFieldScope c))
      {rhs : Term (α ◂▸ dataFieldScope c)} {erhs : ETerm (α ◂▸ dataFieldScope c)}
      {@0 cs : RScope (NameDataCon d)} {bs : Branches α d cs}
    → TErases (branchCtx Γ con pars) (extendQtyEnvR rF Q0 qenv) rhs (branchReturnType Γ c con rF pars ret) erhs
    → AllAbsurdBranches d bs
    → TyBranches Γ dt pars ixs u ret bs
    → TForcedBranch Γ qenv pars ixs u ret (BsCons (BBranch (sing c) rF rhs) bs) (substEBoxes rF erhs)

  TFBSkip :
      (c : NameDataCon d)
      (let dt = sigData sig d; rF = sing (dataFieldScope c))
      {@0 cs : RScope (NameDataCon d)} {bs : Branches α d cs} {e : ETerm α}
    → TyBranch Γ dt pars ixs u ret (BAbsurd (sing c) rF)
    → TForcedBranch Γ qenv pars ixs u ret bs e
    → TForcedBranch Γ qenv pars ixs u ret (BsCons (BAbsurd (sing c) rF) bs) e

-- | Closed signature certificate for `TErases`:
data TDefErased : NameIn defScope → Maybe (ETerm mempty) → Set where
  TDEFun   : (f : NameIn defScope) {body : Term mempty} {ebody : ETerm mempty}
           → getDefQty sig f ≡ QOmega
           → getDefinition sig f ≡ FunctionDef body
           → TErases CtxEmpty QEEmpty body (getType sig f) ebody
           → TDefErased f (Just ebody)
  TDEFun0  : (f : NameIn defScope) {body : Term mempty}
           → getDefQty sig f ≡ Q0
           → getDefinition sig f ≡ FunctionDef body
           → TDefErased f (Just EBox)
  TDEAxiom : (f : NameIn defScope)
           → getDefinition sig f ≡ AxiomDef
           → TDefErased f Nothing

---------------------------------------------------------------------------------------------------
        {- Part 2: UNCONDITIONAL Bridges to Production `TyTerm` & `Rules/Erasure.agda`! -}
---------------------------------------------------------------------------------------------------

-- | Theorem 2.1 (UNCONDITIONAL — ZERO Assumptions!):
--   Every `TErases` derivation directly embeds into `TyTerm`!
@0 TErases-to-TyTerm       : ∀ {Γ : Context α} {qenv : QtyEnv α} {u : Term α} {a : Type α} {e : ETerm α}
                           → TErases Γ qenv u a e → Γ ⊢ u ∶ a
@0 TErasesTermS-to-TyTermS : ∀ {Γ : Context α} {qenv : QtyEnv α} {us : TermS α rβ} {tel : Telescope α rβ} {es : List (ETerm α)}
                           → TErasesTermS Γ qenv us tel es → Γ ⊢ˢ us ∶ tel
@0 TErasesBranch-to-Ty     : ∀ {@0 d c x} {Γ : Context α} {qenv : QtyEnv α}
                               {pars : TermS α (dataParScope d)} {ixs : TermS α (dataIxScope d)}
                               {u : Term α} {ret : Type (α ◂▸ dataIxScope d ▸ x)}
                               {b : Branch α c} {eb : EBranch α c}
                           → TErasesBranch Γ qenv pars ixs u ret b eb → TyBranch Γ (sigData sig d) pars ixs u ret b
@0 TErasesBrs-to-Ty        : ∀ {@0 d cs x} {Γ : Context α} {qenv : QtyEnv α}
                               {pars : TermS α (dataParScope d)} {ixs : TermS α (dataIxScope d)}
                               {u : Term α} {ret : Type (α ◂▸ dataIxScope d ▸ x)}
                               {bs : Branches α d cs} {ebs : EBranches α d cs}
                           → TErasesBrs Γ qenv pars ixs u ret bs ebs → TyBranches Γ (sigData sig d) pars ixs u ret bs
@0 TForcedBranch-to-Ty     : ∀ {@0 d cs x} {Γ : Context α} {qenv : QtyEnv α}
                               {pars : TermS α (dataParScope d)} {ixs : TermS α (dataIxScope d)}
                               {u : Term α} {ret : Type (α ◂▸ dataIxScope d ▸ x)}
                               {bs : Branches α d cs} {e : ETerm α}
                           → TForcedBranch Γ qenv pars ixs u ret bs e → TyBranches Γ (sigData sig d) pars ixs u ret bs

TErases-to-TyTerm (TEBoxProp tu _)           = tu
TErases-to-TyTerm (TEBoxType tu _)           = tu
TErases-to-TyTerm (TEBoxLevel tu _)          = tu
TErases-to-TyTerm (TEVar _ _)                = TyTVar
TErases-to-TyTerm (TEDef _ _)                = TyDef
TErases-to-TyTerm (TEDataCon _ _ ers)        = TyDataCon (TErasesTermS-to-TyTermS ers)
TErases-to-TyTerm (TERecCon _ ers)           = TyRecCon (TErasesTermS-to-TyTermS ers)
TErases-to-TyTerm (TELam {q = q} er)         = TyLam {q = q} (TErases-to-TyTerm er)
TErases-to-TyTerm (TEApp eru erv)            = TyApp (TErases-to-TyTerm eru) (TErases-to-TyTerm erv)
TErases-to-TyTerm (TEApp0 eru tv)            = TyApp (TErases-to-TyTerm eru) tv
TErases-to-TyTerm (TEProj _ rfields _ pp er) = TyProj rfields pp (TErases-to-TyTerm er)
TErases-to-TyTerm (TECase _ pe tm eru erbs)  = TyCase pe tm (TErasesBrs-to-Ty erbs) (TErases-to-TyTerm eru)
TErases-to-TyTerm (TECaseEmpty _ pe tm _ tbs tu) = TyCase pe tm tbs tu
TErases-to-TyTerm (TECaseForced _ pe tm fb tu)   = TyCase pe tm (TForcedBranch-to-Ty fb) tu
TErases-to-TyTerm (TELit lit)                = TyLit lit
TErases-to-TyTerm (TELet eru erv)            = TyLet (TErases-to-TyTerm eru) (TErases-to-TyTerm erv)
TErases-to-TyTerm (TELet0 tu erv)            = TyLet tu (TErases-to-TyTerm erv)
TErases-to-TyTerm (TEAnn dl ta er)              = TyAnn dl ta (TErases-to-TyTerm er)
TErases-to-TyTerm (TEConv er cv)             = TyConv (TErases-to-TyTerm er) cv

TErasesTermS-to-TyTermS TENil            = TyNil
TErasesTermS-to-TyTermS (TECons er ers)  = TyCons (TErases-to-TyTerm er) (TErasesTermS-to-TyTermS ers)
TErasesTermS-to-TyTermS (TECons0 tu ers) = TyCons tu (TErasesTermS-to-TyTermS ers)

TErasesBranch-to-Ty (TEBBranch c er)            = TyBBranch c _ (TErases-to-TyTerm er)
TErasesBranch-to-Ty (TEBAbsurd c stops)         = TyBAbsurd c stops
TErasesBranch-to-Ty (TEBAbsurdRed c c₀ red neq) = TyBAbsurdRed c c₀ red neq

TErasesBrs-to-Ty TEBsNil           = TyBsNil
TErasesBrs-to-Ty (TEBsCons eb ebs) = TyBsCons (TErasesBranch-to-Ty eb) (TErasesBrs-to-Ty ebs)

TForcedBranch-to-Ty (TFBHere c er _ tbs) = TyBsCons (TyBBranch c _ (TErases-to-TyTerm er)) tbs
TForcedBranch-to-Ty (TFBSkip _ tb fb)    = TyBsCons tb (TForcedBranch-to-Ty fb)

-- | Theorem 2.2 (UNCONDITIONAL — ZERO Assumptions!):
--   Every `TErases` derivation DIRECTLY produces a production `Rules/Erasure.Erases` certificate!
@0 TErases-to-Erases        : ∀ {Γ : Context α} {qenv : QtyEnv α} {u : Term α} {a : Type α} {e : ETerm α}
                            → TErases Γ qenv u a e → Erases Γ qenv u e
@0 TErasesTermS-to-Erases   : ∀ {Γ : Context α} {qenv : QtyEnv α} {us : TermS α rβ} {tel : Telescope α rβ} {es : List (ETerm α)}
                            → TErasesTermS Γ qenv us tel es → ErasesTermS Γ qenv (telQtys tel) us es
@0 TErasesBranch-to-Erases  : ∀ {@0 d c x} {Γ : Context α} {qenv : QtyEnv α}
                                {pars : TermS α (dataParScope d)} {ixs : TermS α (dataIxScope d)}
                                {u : Term α} {ret : Type (α ◂▸ dataIxScope d ▸ x)}
                                {b : Branch α c} {eb : EBranch α c}
                            → TErasesBranch Γ qenv pars ixs u ret b eb → ErasesBranch Γ qenv (sigData sig d) pars b eb
@0 TErasesBrs-to-Erases     : ∀ {@0 d cs x} {Γ : Context α} {qenv : QtyEnv α}
                                {pars : TermS α (dataParScope d)} {ixs : TermS α (dataIxScope d)}
                                {u : Term α} {ret : Type (α ◂▸ dataIxScope d ▸ x)}
                                {bs : Branches α d cs} {ebs : EBranches α d cs}
                            → TErasesBrs Γ qenv pars ixs u ret bs ebs → ErasesBranches Γ qenv (sigData sig d) pars bs ebs
@0 TForcedBranch-to-Erases  : ∀ {@0 d cs x} {Γ : Context α} {qenv : QtyEnv α}
                                {pars : TermS α (dataParScope d)} {ixs : TermS α (dataIxScope d)}
                                {u : Term α} {ret : Type (α ◂▸ dataIxScope d ▸ x)}
                                {bs : Branches α d cs} {e : ETerm α}
                            → TForcedBranch Γ qenv pars ixs u ret bs e → ForcedBranchErased Γ qenv (sigData sig d) pars bs e

TErases-to-Erases (TEBoxProp tu hp)           = ErBoxProp tu hp
TErases-to-Erases (TEBoxType tu rta)          = ErBoxType tu rta
TErases-to-Erases (TEBoxLevel tu rta)         = ErBoxLevel tu rta
TErases-to-Erases (TEVar z eqΩ)               = ErVar z eqΩ
TErases-to-Erases (TEDef f eqΩ)               = ErDef f eqΩ
TErases-to-Erases (TEDataCon d c {pars = pars} ers) =
  ErDataCon d c (transport (λ qs → ErasesTermS _ _ qs _ _) (telQtys-subst (extSubst SNil pars) (conIndTel (sigCons sig d c))) (TErasesTermS-to-Erases ers))
TErases-to-Erases (TERecCon rn {pars = pars} ers) =
  ErRecCon rn (transport (λ qs → ErasesTermS _ _ qs _ _) (telQtys-subst (extSubst SNil pars) (recConArgTel (sigRecs sig rn))) (TErasesTermS-to-Erases ers))
TErases-to-Erases (TELam {q = q} er)          = ErLam q (TErases-to-Erases er)
TErases-to-Erases (TEApp eru erv)             = ErApp (TErases-to-Erases eru) (TErases-to-Erases erv)
TErases-to-Erases (TEApp0 eru _)              = ErApp0 (TErases-to-TyTerm eru) ReducesTo-refl-Pi (TErases-to-Erases eru)
TErases-to-Erases (TEProj f _ eqΩ _ eru)      = ErProj f eqΩ (TErases-to-Erases eru)
TErases-to-Erases (TECase d _ _ eru erbs)     = ErCase d (TErases-to-Erases eru) (TErasesBrs-to-Erases erbs)
TErases-to-Erases (TECaseEmpty d _ _ abs _ _) = ErCaseEmpty d abs
TErases-to-Erases (TECaseForced d _ _ fb _)   = ErCaseForced d (TForcedBranch-to-Erases fb)
TErases-to-Erases (TELit lit)                 = ErLit lit
TErases-to-Erases (TELet eru erv)             = ErLet (TErases-to-Erases eru) (TErases-to-Erases erv)
TErases-to-Erases (TELet0 _ erv)              = ErLet0 (TErases-to-Erases erv)
TErases-to-Erases (TEAnn _ _ eru)               = ErAnn (TErases-to-Erases eru)
TErases-to-Erases (TEConv er _)               = TErases-to-Erases er

TErasesTermS-to-Erases TENil = ErNil
TErasesTermS-to-Erases {Γ = Γ} (TECons {y = y} {u = u} {tel = tel} er ers) =
  ErCons (TErases-to-Erases er)
         (transport (λ qs → ErasesTermS _ _ qs _ _) (telQtys-subst (idSubst (singScope Γ) ▹ y ↦ u) tel) (TErasesTermS-to-Erases ers))
TErasesTermS-to-Erases {Γ = Γ} (TECons0 {y = y} {u = u} {tel = tel} _ ers) =
  ErCons0 (transport (λ qs → ErasesTermS _ _ qs _ _) (telQtys-subst (idSubst (singScope Γ) ▹ y ↦ u) tel) (TErasesTermS-to-Erases ers))

TErasesBranch-to-Erases (TEBBranch c er)       = ErBBranch c (sing (dataFieldScope c)) (TErases-to-Erases er)
TErasesBranch-to-Erases (TEBAbsurd c _)        = ErBAbsurd c (sing (dataFieldScope c))
TErasesBranch-to-Erases (TEBAbsurdRed c _ _ _) = ErBAbsurd c (sing (dataFieldScope c))

TErasesBrs-to-Erases TEBsNil           = ErBsNil
TErasesBrs-to-Erases (TEBsCons eb ebs) = ErBsCons (TErasesBranch-to-Erases eb) (TErasesBrs-to-Erases ebs)

TForcedBranch-to-Erases (TFBHere c er abs _) = FBHere c (sing (dataFieldScope c)) (TErases-to-Erases er) abs
TForcedBranch-to-Erases (TFBSkip c _ fb)     = FBSkip c (sing (dataFieldScope c)) (TForcedBranch-to-Erases fb)

@0 TDefErased-to-DefErased : ∀ {f me} → TDefErased f me → DefErased f me
TDefErased-to-DefErased (TDEFun f eqQ eqD er) = DEFun f _ _ eqQ eqD (TErases-to-Erases er)
TDefErased-to-DefErased (TDEFun0 f eqQ eqD)   = DEFun0 f _ eqQ eqD
TDefErased-to-DefErased (TDEAxiom f eqD)      = DEAxiom f eqD

-- | Corollary 2.3 (UNCONDITIONAL `@0` Static Non-Interference for `TErases`):
@0 TErases-Q0-unused :
    ∀ {Γ : Context α} {qenv : QtyEnv α} {u : Term α} {a : Type α} {e : ETerm α}
  → TErases Γ qenv u a e
  → ∀ (@0 z : Name) (k : z ∈ α) → lookupQtyEnv qenv (⟨ z ⟩ k) ≡ Q0
  → isVarUsedE (value k) e ≡ False
TErases-Q0-unused er = Erases-Q0-unused (TErases-to-Erases er)

---------------------------------------------------------------------------------------------------
                 {- Part 3: Type-Indexed Erasure Substitution (`TErases-subst`) -}
---------------------------------------------------------------------------------------------------

-- | Pointwise Kripke-style typed erasure substitution (`TSubstRel`):
--   ONLY requires `TErases` on `QOmega` variables — `@0` variables are VACUOUSLY FREE!
record TSubstRel {α β : Scope Name} (Γ : Context α) (Δ : Context β)
                 (q₁ : QtyEnv α) (q₂ : QtyEnv β)
                 (σ : α ⇒ β) (eσ : ESubst α β) : Set where
  field
    @0 tsCtx : CtxSubst σ Γ Δ
    @0 tsWk  : ∀ {@0 γ} {p : β ⊆ γ} {Δ' : Context γ} {q₂' : QtyEnv γ}
             → CtxWk p Δ Δ' → QtyWkPres q₂ q₂' p
             → ∀ (@0 w : Name) (k : w ∈ α) → lookupQtyEnv q₁ (⟨ w ⟩ k) ≡ QOmega
             → TErases Δ' q₂' (weakenTerm p (lookupSubst σ w k))
                              (weakenType p (substType σ (lookupVar Γ (⟨ w ⟩ k))))
                              (weakenETerm p (lookupESubst eσ w k))

open TSubstRel public

opaque
  unfolding ScopeThings RScope extScope subToSubst substExtScopeKeep lookupNameRinTel
            lookupQtyEnv extendQtyEnvR extendQtyEnvList QtyWkPres
            extESubstKeep extESubstList extESubstBoxes _≈ES_ _≈S_

  @0 qtyWkPres-refl : (q : QtyEnv α) → QtyWkPres q q subRefl
  qtyWkPres-refl q z k eq = transport (λ j → lookupQtyEnv q (⟨ z ⟩ j) ≡ QOmega) (sym (coerce-subRefl k)) eq

  @0 qtyWkPres-drop : ∀ {q} (qenv : QtyEnv α) → QtyWkPres qenv (QEExtend {x = y} q qenv) (subBindDrop {y = y} subRefl)
  qtyWkPres-drop {y = y} {q = q} qenv z k eq =
    transport (λ j → lookupQtyEnv (QEExtend {x = y} q qenv) (⟨ z ⟩ j) ≡ QOmega)
              (sym (coerce-subBindDrop-subRefl {y = y} k)) eq

  @0 qtyWkPres-comp : {p : α ⊆ β} {q : β ⊆ γ} {q₁ : QtyEnv α} {q₂ : QtyEnv β} {q₃ : QtyEnv γ}
                    → QtyWkPres q₁ q₂ p → QtyWkPres q₂ q₃ q → QtyWkPres q₁ q₃ (subTrans p q)
  qtyWkPres-comp {p = p} {q = q} {q₃ = q₃} h₁ h₂ z k eq =
    transport (λ j → lookupQtyEnv q₃ (⟨ z ⟩ j) ≡ QOmega) (coerce-subTrans p q k) (h₂ z (coerce p k) (h₁ z k eq))

  @0 tSubstRel-apply : {Γ : Context α} {Δ : Context β} {q₁ : QtyEnv α} {q₂ : QtyEnv β}
                       {σ : α ⇒ β} {eσ : ESubst α β}
                     → TSubstRel Γ Δ q₁ q₂ σ eσ
                     → ∀ (@0 w : Name) (k : w ∈ α) → lookupQtyEnv q₁ (⟨ w ⟩ k) ≡ QOmega
                     → TErases Δ q₂ (lookupSubst σ w k) (substType σ (lookupVar Γ (⟨ w ⟩ k))) (lookupESubst eσ w k)
  tSubstRel-apply {Γ = Γ} {Δ = Δ} {q₂ = q₂} {σ = σ} {eσ = eσ} ts w k eqΩ =
    transport₃ (TErases Δ q₂)
               (weakenTerm-id (lookupSubst σ w k))
               (weakenType-id (substType σ (lookupVar Γ (⟨ w ⟩ k))))
               (weakenETerm-id-loc (lookupESubst eσ w k))
               (tsWk ts (ctxWk-refl Δ) (qtyWkPres-refl q₂) w k eqΩ)
    where
      @0 transport₃ : ∀ {A B C : Set} {x1 y1 : A} {x2 y2 : B} {x3 y3 : C} (P : A → B → C → Set)
                    → x1 ≡ y1 → x2 ≡ y2 → x3 ≡ y3 → P x1 x2 x3 → P y1 y2 y3
      transport₃ _ refl refl refl p = p
      @0 weakenETerm-id-loc : ∀ {@0 γ'} (t : ETerm γ') → weakenETerm subRefl t ≡ t
      weakenETerm-id-loc t = trans (sym (substETerm-wk subRefl t)) (substETerm-id t)

  @0 weakenETerm-id-loc : (t : ETerm α) → weakenETerm subRefl t ≡ t
  weakenETerm-id-loc t = trans (sym (substETerm-wk subRefl t)) (substETerm-id t)

  @0 weakenETerm-comp-loc : (p : α ⊆ β) (q : β ⊆ γ) (t : ETerm α)
                          → weakenETerm q (weakenETerm p t) ≡ weakenETerm (subTrans p q) t
  weakenETerm-comp-loc p q t =
    trans (cong (weakenETerm q) (sym (substETerm-wk p t)))
          (trans (weakenETerm-subst q (ESWk p) t)
                 (trans (substETerm-ext (λ w k → trans (lookupESubst-weaken q (ESWk p) w k)
                                                       (cong (λ j → EVar (⟨ w ⟩ j)) (coerce-subTrans p q k))) t)
                        (substETerm-wk (subTrans p q) t)))

  @0 tSubstRel-keep-extend :
      {@0 x : Name} {q : Qty} {Γ : Context α} {Δ : Context β} {q₁ : QtyEnv α} {q₂ : QtyEnv β}
      {σ : α ⇒ β} {eσ : ESubst α β}
    → TSubstRel Γ Δ q₁ q₂ σ eσ → (a : Type α)
    → TSubstRel (Γ , x ∶ a) (Δ , x ∶ substType σ a) (QEExtend q q₁) (QEExtend q q₂)
                (liftBindSubst {x = x} {y = x} σ) (liftBindESubst {x = x} eσ)
  tSubstRel-keep-extend {α = α} {β = β} {x = x} {q = q} {Γ = Γ} {Δ = Δ} {q₁ = q₁} {q₂ = q₂} {σ = σ} {eσ = eσ} ts a = record
    { tsCtx = ctxSubst-keep-extend {x = x} (tsCtx ts) a
    ; tsWk  = go
    }
    where
      @0 transport₃ : ∀ {A B C : Set} {x1 y1 : A} {x2 y2 : B} {x3 y3 : C} (P : A → B → C → Set)
                    → x1 ≡ y1 → x2 ≡ y2 → x3 ≡ y3 → P x1 x2 x3 → P y1 y2 y3
      transport₃ _ refl refl refl p = p

      @0 go : ∀ {@0 γ} {p : (β ▸ x) ⊆ γ} {Δ' : Context γ} {q₂' : QtyEnv γ}
            → CtxWk p (Δ , x ∶ substType σ a) Δ' → QtyWkPres (QEExtend q q₂) q₂' p
            → ∀ (@0 w : Name) (k : w ∈ (α ▸ x)) → lookupQtyEnv (QEExtend q q₁) (⟨ w ⟩ k) ≡ QOmega
            → TErases Δ' q₂' (weakenTerm p (lookupSubst (liftBindSubst {x = x} {y = x} σ) w k))
                             (weakenType p (substType (liftBindSubst {x = x} {y = x} σ) (lookupVar (Γ , x ∶ a) (⟨ w ⟩ k))))
                             (weakenETerm p (lookupESubst (liftBindESubst {x = x} eσ) w k))
      go {p = p} {Δ' = Δ'} {q₂' = q₂'} cw qp _ (Zero ⟨ IsZero refl ⟩) eqΩ =
        let eqTy = trans (wkVar cw inHere) (cong (weakenType p) (sym (substType-weaken-lift-loc σ a)))
        in transport (λ ty → TErases Δ' q₂' (TVar (⟨ x ⟩ coerce p inHere)) ty (EVar (⟨ x ⟩ coerce p inHere)))
                     eqTy (TEVar (⟨ x ⟩ coerce p inHere) (qp x inHere eqΩ))
        where
          @0 substType-weaken-lift-loc : (τ : α ⇒ β) (ty : Type α)
                                       → substType (liftBindSubst {x = x} {y = x} τ) (weakenType (subBindDrop {y = x} subRefl) ty)
                                         ≡ weakenType (subBindDrop {y = x} subRefl) (substType τ ty)
          substType-weaken-lift-loc τ ty =
            trans (substType-weaken-gen {p = subBindDrop {y = x} subRefl}
                                        {σ = liftBindSubst {x = x} {y = x} τ}
                                        {τ = weakenSubst (subBindDrop {y = x} subRefl) τ}
                                        (λ v j → trans (cong (lookupSubst (liftBindSubst {x = x} {y = x} τ) v) (coerce-subBindDrop-subRefl {y = x} j))
                                                       (lookupSubst-cons-there-c {y = x} (weakenSubst (subBindDrop {y = x} subRefl) τ) (TVar (⟨ x ⟩ inHere)) v j))
                                        ty)
                  (sym (weakenType-subst (subBindDrop {y = x} subRefl) τ ty))
      go {p = p} {Δ' = Δ'} {q₂' = q₂'} cw qp w (Suc n ⟨ IsSuc k ⟩) eqΩ =
        let cw' = ctxWk-comp (ctxWk-drop-extend Δ (substType σ a)) cw
            qp' = qtyWkPres-comp {p = subBindDrop {y = x} subRefl} {q = p} {q₁ = q₂} {q₂ = QEExtend q q₂} {q₃ = q₂'} (qtyWkPres-drop {y = x} {q = q} q₂) qp
            eqT = trans (sym (weakenTerm-comp (subBindDrop {y = x} subRefl) p (lookupSubst σ w (n ⟨ k ⟩))))
                        (cong (weakenTerm p)
                              (sym (trans (lookupSubst-cons-there-c {y = x} (weakenSubst (subBindDrop {y = x} subRefl) σ) (TVar (⟨ x ⟩ inHere)) w (n ⟨ k ⟩))
                                          (lookupSubst-weaken-c (subBindDrop {y = x} subRefl) σ w (n ⟨ k ⟩)))))
            eqTy = trans (sym (weakenType-comp (subBindDrop {y = x} subRefl) p (substType σ (lookupVar Γ (⟨ w ⟩ (n ⟨ k ⟩))))))
                         (cong (weakenType p)
                               (trans (sym (substType-weaken-lift-loc σ (lookupVar Γ (⟨ w ⟩ (n ⟨ k ⟩)))))
                                      (cong (substType (liftBindSubst {x = x} {y = x} σ)) (sym (inBindCase-there-loc (n ⟨ k ⟩) _ _)))))
            eqE = trans (sym (weakenETerm-comp-loc (subBindDrop {y = x} subRefl) p (lookupESubst eσ w (n ⟨ k ⟩))))
                        (cong (weakenETerm p)
                              (sym (trans (lookupESubst-cons-there (weakenESubst (subBindDrop {y = x} subRefl) eσ) (EVar (⟨ x ⟩ inHere)) w (n ⟨ k ⟩))
                                          (lookupESubst-weaken (subBindDrop {y = x} subRefl) eσ w (n ⟨ k ⟩)))))
        in transport₃ (TErases Δ' q₂') eqT eqTy eqE (tsWk ts cw' qp' w (n ⟨ k ⟩) eqΩ)
        where
          @0 inBindCase-there-loc : ∀ {A : Set} {@0 α' : Scope Name} {@0 y' w' : Name} (j : w' ∈ α')
                                      (f : w' ∈ α' → A) (g : @0 w' ≡ y' → A)
                                  → inBindCase (inThere j) f g ≡ f j
          inBindCase-there-loc (Zero  ⟨ IsZero refl ⟩) _ _ = refl
          inBindCase-there-loc (Suc _ ⟨ IsSuc _ ⟩)     _ _ = refl
          @0 substType-weaken-lift-loc : (τ : α ⇒ β) (ty : Type α)
                                       → substType (liftBindSubst {x = x} {y = x} τ) (weakenType (subBindDrop {y = x} subRefl) ty)
                                         ≡ weakenType (subBindDrop {y = x} subRefl) (substType τ ty)
          substType-weaken-lift-loc τ ty =
            trans (substType-weaken-gen {p = subBindDrop {y = x} subRefl}
                                        {σ = liftBindSubst {x = x} {y = x} τ}
                                        {τ = weakenSubst (subBindDrop {y = x} subRefl) τ}
                                        (λ v j → trans (cong (lookupSubst (liftBindSubst {x = x} {y = x} τ) v) (coerce-subBindDrop-subRefl {y = x} j))
                                                       (lookupSubst-cons-there-c {y = x} (weakenSubst (subBindDrop {y = x} subRefl) τ) (TVar (⟨ x ⟩ inHere)) v j))
                                        ty)
                  (sym (weakenType-subst (subBindDrop {y = x} subRefl) τ ty))

  @0 tSubstRel-keep-let :
      {@0 x : Name} {q : Qty} {Γ : Context α} {Δ : Context β} {q₁ : QtyEnv α} {q₂ : QtyEnv β}
      {σ : α ⇒ β} {eσ : ESubst α β}
    → TSubstRel Γ Δ q₁ q₂ σ eσ → (u : Term α) (a : Type α)
    → TSubstRel (CtxLet Γ x u a) (CtxLet Δ x (substTerm σ u) (substType σ a)) (QEExtend q q₁) (QEExtend q q₂)
                (liftBindSubst {x = x} {y = x} σ) (liftBindESubst {x = x} eσ)
  tSubstRel-keep-let {α = α} {β = β} {x = x} {q = q} {Γ = Γ} {Δ = Δ} {q₁ = q₁} {q₂ = q₂} {σ = σ} {eσ = eσ} ts u a = record
    { tsCtx = ctxSubst-keep-let {x = x} (tsCtx ts) u a
    ; tsWk  = go
    }
    where
      @0 transport₃ : ∀ {A B C : Set} {x1 y1 : A} {x2 y2 : B} {x3 y3 : C} (P : A → B → C → Set)
                    → x1 ≡ y1 → x2 ≡ y2 → x3 ≡ y3 → P x1 x2 x3 → P y1 y2 y3
      transport₃ _ refl refl refl p = p

      @0 substType-weaken-lift-loc : (τ : α ⇒ β) (ty : Type α)
                                   → substType (liftBindSubst {x = x} {y = x} τ) (weakenType (subBindDrop {y = x} subRefl) ty)
                                     ≡ weakenType (subBindDrop {y = x} subRefl) (substType τ ty)
      substType-weaken-lift-loc τ ty =
        trans (substType-weaken-gen {p = subBindDrop {y = x} subRefl}
                                    {σ = liftBindSubst {x = x} {y = x} τ}
                                    {τ = weakenSubst (subBindDrop {y = x} subRefl) τ}
                                    (λ v j → trans (cong (lookupSubst (liftBindSubst {x = x} {y = x} τ) v) (coerce-subBindDrop-subRefl {y = x} j))
                                                   (lookupSubst-cons-there-c {y = x} (weakenSubst (subBindDrop {y = x} subRefl) τ) (TVar (⟨ x ⟩ inHere)) v j))
                                    ty)
              (sym (weakenType-subst (subBindDrop {y = x} subRefl) τ ty))

      @0 inBindCase-there-loc : ∀ {A : Set} {@0 α' : Scope Name} {@0 y' w' : Name} (j : w' ∈ α')
                                  (f : w' ∈ α' → A) (g : @0 w' ≡ y' → A)
                              → inBindCase (inThere j) f g ≡ f j
      inBindCase-there-loc (Zero  ⟨ IsZero refl ⟩) _ _ = refl
      inBindCase-there-loc (Suc _ ⟨ IsSuc _ ⟩)     _ _ = refl

      @0 go : ∀ {@0 γ} {p : (β ▸ x) ⊆ γ} {Δ' : Context γ} {q₂' : QtyEnv γ}
            → CtxWk p (CtxLet Δ x (substTerm σ u) (substType σ a)) Δ' → QtyWkPres (QEExtend q q₂) q₂' p
            → ∀ (@0 w : Name) (k : w ∈ (α ▸ x)) → lookupQtyEnv (QEExtend q q₁) (⟨ w ⟩ k) ≡ QOmega
            → TErases Δ' q₂' (weakenTerm p (lookupSubst (liftBindSubst {x = x} {y = x} σ) w k))
                             (weakenType p (substType (liftBindSubst {x = x} {y = x} σ) (lookupVar (CtxLet Γ x u a) (⟨ w ⟩ k))))
                             (weakenETerm p (lookupESubst (liftBindESubst {x = x} eσ) w k))
      go {p = p} {Δ' = Δ'} {q₂' = q₂'} cw qp _ (Zero ⟨ IsZero refl ⟩) eqΩ =
        let eqTy = trans (wkVar cw inHere) (cong (weakenType p) (sym (substType-weaken-lift-loc σ a)))
        in transport (λ ty → TErases Δ' q₂' (TVar (⟨ x ⟩ coerce p inHere)) ty (EVar (⟨ x ⟩ coerce p inHere)))
                     eqTy (TEVar (⟨ x ⟩ coerce p inHere) (qp x inHere eqΩ))
      go {p = p} {Δ' = Δ'} {q₂' = q₂'} cw qp w (Suc n ⟨ IsSuc k ⟩) eqΩ =
        let cw' = ctxWk-comp (ctxWk-drop-let Δ (substTerm σ u) (substType σ a)) cw
            qp' = qtyWkPres-comp {p = subBindDrop {y = x} subRefl} {q = p} {q₁ = q₂} {q₂ = QEExtend q q₂} {q₃ = q₂'} (qtyWkPres-drop {y = x} {q = q} q₂) qp
            eqT = trans (sym (weakenTerm-comp (subBindDrop {y = x} subRefl) p (lookupSubst σ w (n ⟨ k ⟩))))
                        (cong (weakenTerm p)
                              (sym (trans (lookupSubst-cons-there-c {y = x} (weakenSubst (subBindDrop {y = x} subRefl) σ) (TVar (⟨ x ⟩ inHere)) w (n ⟨ k ⟩))
                                          (lookupSubst-weaken-c (subBindDrop {y = x} subRefl) σ w (n ⟨ k ⟩)))))
            eqTy = trans (sym (weakenType-comp (subBindDrop {y = x} subRefl) p (substType σ (lookupVar Γ (⟨ w ⟩ (n ⟨ k ⟩))))))
                         (cong (weakenType p)
                               (trans (sym (substType-weaken-lift-loc σ (lookupVar Γ (⟨ w ⟩ (n ⟨ k ⟩)))))
                                      (cong (substType (liftBindSubst {x = x} {y = x} σ)) (sym (inBindCase-there-loc (n ⟨ k ⟩) _ _)))))
            eqE = trans (sym (weakenETerm-comp-loc (subBindDrop {y = x} subRefl) p (lookupESubst eσ w (n ⟨ k ⟩))))
                        (cong (weakenETerm p)
                              (sym (trans (lookupESubst-cons-there (weakenESubst (subBindDrop {y = x} subRefl) eσ) (EVar (⟨ x ⟩ inHere)) w (n ⟨ k ⟩))
                                          (lookupESubst-weaken (subBindDrop {y = x} subRefl) eσ w (n ⟨ k ⟩)))))
        in transport₃ (TErases Δ' q₂') eqT eqTy eqE (tsWk ts cw' qp' w (n ⟨ k ⟩) eqΩ)

  @0 tSubstRel-addContextTel-list :
      {Γ : Context α} {Δ : Context β} {q₁ : QtyEnv α} {q₂ : QtyEnv β}
      {σ : α ⇒ β} {eσ : ESubst α β}
      (r : Singleton rγ) (tel : Telescope α rγ) (qs : List Qty)
    → TSubstRel Γ Δ q₁ q₂ σ eσ
    → TSubstRel (addContextTel Γ tel) (addContextTel Δ (substTelescope σ tel))
                (extendQtyEnvList r qs q₁) (extendQtyEnvList r qs q₂)
                (substExtScopeKeep r σ) (extESubstKeep r eσ)
  tSubstRel-addContextTel-list ([] ⟨ refl ⟩) EmptyTel _ ts = ts
  tSubstRel-addContextTel-list ((Erased y ∷ s) ⟨ refl ⟩) (ExtendTel _ _ a tel) [] ts =
    tSubstRel-addContextTel-list (s ⟨ refl ⟩) tel [] (tSubstRel-keep-extend {x = y} {q = QOmega} ts a)
  tSubstRel-addContextTel-list ((Erased y ∷ s) ⟨ refl ⟩) (ExtendTel _ _ a tel) (q ∷ qs) ts =
    tSubstRel-addContextTel-list (s ⟨ refl ⟩) tel qs (tSubstRel-keep-extend {x = y} {q = q} ts a)

  @0 tSubstRel-addContextTel-R :
      {Γ : Context α} {Δ : Context β} {q₁ : QtyEnv α} {q₂ : QtyEnv β}
      {σ : α ⇒ β} {eσ : ESubst α β}
      (r : Singleton rγ) (tel : Telescope α rγ) (q : Qty)
    → TSubstRel Γ Δ q₁ q₂ σ eσ
    → TSubstRel (addContextTel Γ tel) (addContextTel Δ (substTelescope σ tel))
                (extendQtyEnvR r q q₁) (extendQtyEnvR r q q₂)
                (substExtScopeKeep r σ) (extESubstKeep r eσ)
  tSubstRel-addContextTel-R ([] ⟨ refl ⟩) EmptyTel _ ts = ts
  tSubstRel-addContextTel-R ((Erased y ∷ s) ⟨ refl ⟩) (ExtendTel _ _ a tel) q ts =
    tSubstRel-addContextTel-R (s ⟨ refl ⟩) tel q (tSubstRel-keep-extend {x = y} {q = q} ts a)

  @0 tSubstRel-branchCtx-list :
      {@0 d : NameData} {@0 c : NameDataCon d}
      {Γ : Context α} {Δ : Context β} {q₁ : QtyEnv α} {q₂ : QtyEnv β}
      {σ : α ⇒ β} {eσ : ESubst α β}
      (con : DataConstructor c) (rf : Singleton (dataFieldScope c))
      (pars : TermS α (dataParScope d)) (qs : List Qty)
    → TSubstRel Γ Δ q₁ q₂ σ eσ
    → TSubstRel (branchCtx Γ con pars) (branchCtx Δ con (substTermS σ pars))
                (extendQtyEnvList rf qs q₁) (extendQtyEnvList rf qs q₂)
                (substExtScopeKeep rf σ) (extESubstKeep rf eσ)
  tSubstRel-branchCtx-list {Δ = Δ} {σ = σ} con rf pars qs ts =
    transport (λ tel → TSubstRel (addContextTel _ (instConIndTel con pars)) (addContextTel Δ tel) _ _ _ _)
              (subst-instConIndTel σ con pars)
              (tSubstRel-addContextTel-list rf (instConIndTel con pars) qs ts)

  @0 tSubstRel-branchCtx-R :
      {@0 d : NameData} {@0 c : NameDataCon d}
      {Γ : Context α} {Δ : Context β} {q₁ : QtyEnv α} {q₂ : QtyEnv β}
      {σ : α ⇒ β} {eσ : ESubst α β}
      (con : DataConstructor c) (rf : Singleton (dataFieldScope c))
      (pars : TermS α (dataParScope d)) (q : Qty)
    → TSubstRel Γ Δ q₁ q₂ σ eσ
    → TSubstRel (branchCtx Γ con pars) (branchCtx Δ con (substTermS σ pars))
                (extendQtyEnvR rf q q₁) (extendQtyEnvR rf q q₂)
                (substExtScopeKeep rf σ) (extESubstKeep rf eσ)
  tSubstRel-branchCtx-R {Δ = Δ} {σ = σ} con rf pars q ts =
    transport (λ tel → TSubstRel (addContextTel _ (instConIndTel con pars)) (addContextTel Δ tel) _ _ _ _)
              (subst-instConIndTel σ con pars)
              (tSubstRel-addContextTel-R rf (instConIndTel con pars) q ts)

  @0 tSubstRel-empty : {Δ : Context β} {q₂ : QtyEnv β} {eσ : ESubst mempty β} → TSubstRel CtxEmpty Δ QEEmpty q₂ SNil eσ
  tSubstRel-empty = record
    { tsCtx = ctxSubst-empty
    ; tsWk  = λ where _ _ _ (_ ⟨ () ⟩) _
    }

  -- | Theorem 3.1 (Full Type-Indexed Erasure Substitution `TErases-subst`!):
  @0 TErases-subst :
      (CS : ConvSubstHyp) (OUS : OpenUnifSubstHyp)
      {Γ : Context α} {Δ : Context β} {q₁ : QtyEnv α} {q₂ : QtyEnv β}
      {σ : α ⇒ β} {eσ : ESubst α β} {u : Term α} {a : Type α} {e : ETerm α}
    → TSubstRel Γ Δ q₁ q₂ σ eσ → TErases Γ q₁ u a e
    → TErases Δ q₂ (substTerm σ u) (substType σ a) (substETerm eσ e)

  @0 TErasesTermS-subst :
      (CS : ConvSubstHyp) (OUS : OpenUnifSubstHyp)
      {Γ : Context α} {Δ : Context β} {q₁ : QtyEnv α} {q₂ : QtyEnv β}
      {σ : α ⇒ β} {eσ : ESubst α β} {us : TermS α rβ} {tel : Telescope α rβ} {es : List (ETerm α)}
    → TSubstRel Γ Δ q₁ q₂ σ eσ → TErasesTermS Γ q₁ us tel es
    → TErasesTermS Δ q₂ (substTermS σ us) (substTelescope σ tel) (substETermList eσ es)

  @0 TErasesBranch-subst :
      (CS : ConvSubstHyp) (OUS : OpenUnifSubstHyp)
      {@0 d : NameData} {@0 c : NameDataCon d} {@0 x : Name}
      {Γ : Context α} {Δ : Context β} {q₁ : QtyEnv α} {q₂ : QtyEnv β}
      {σ : α ⇒ β} {eσ : ESubst α β}
      {pars : TermS α (dataParScope d)} {ixs : TermS α (dataIxScope d)}
      {u : Term α} {ret : Type (α ◂▸ dataIxScope d ▸ x)}
      {b : Branch α c} {eb : EBranch α c}
    → TSubstRel Γ Δ q₁ q₂ σ eσ → TErasesBranch Γ q₁ pars ixs u ret b eb
    → TErasesBranch Δ q₂ (substTermS σ pars) (substTermS σ ixs) (substTerm σ u)
                    (substType (liftBindSubst {x = x} {y = x} (substExtScopeKeep (sing (dataIxScope d)) σ)) ret)
                    (substBranch σ b) (substEBranch eσ eb)

  @0 TErasesBrs-subst :
      (CS : ConvSubstHyp) (OUS : OpenUnifSubstHyp)
      {@0 d : NameData} {@0 cs : RScope (NameDataCon d)} {@0 x : Name}
      {Γ : Context α} {Δ : Context β} {q₁ : QtyEnv α} {q₂ : QtyEnv β}
      {σ : α ⇒ β} {eσ : ESubst α β}
      {pars : TermS α (dataParScope d)} {ixs : TermS α (dataIxScope d)}
      {u : Term α} {ret : Type (α ◂▸ dataIxScope d ▸ x)}
      {bs : Branches α d cs} {ebs : EBranches α d cs}
    → TSubstRel Γ Δ q₁ q₂ σ eσ → TErasesBrs Γ q₁ pars ixs u ret bs ebs
    → TErasesBrs Δ q₂ (substTermS σ pars) (substTermS σ ixs) (substTerm σ u)
                 (substType (liftBindSubst {x = x} {y = x} (substExtScopeKeep (sing (dataIxScope d)) σ)) ret)
                 (substBranches σ bs) (substEBranches eσ ebs)

  @0 TForcedBranch-subst :
      (CS : ConvSubstHyp) (OUS : OpenUnifSubstHyp)
      {@0 d : NameData} {@0 cs : RScope (NameDataCon d)} {@0 x : Name}
      {Γ : Context α} {Δ : Context β} {q₁ : QtyEnv α} {q₂ : QtyEnv β}
      {σ : α ⇒ β} {eσ : ESubst α β}
      {pars : TermS α (dataParScope d)} {ixs : TermS α (dataIxScope d)}
      {u : Term α} {ret : Type (α ◂▸ dataIxScope d ▸ x)}
      {bs : Branches α d cs} {e : ETerm α}
    → TSubstRel Γ Δ q₁ q₂ σ eσ → TForcedBranch Γ q₁ pars ixs u ret bs e
    → TForcedBranch Δ q₂ (substTermS σ pars) (substTermS σ ixs) (substTerm σ u)
                    (substType (liftBindSubst {x = x} {y = x} (substExtScopeKeep (sing (dataIxScope d)) σ)) ret)
                    (substBranches σ bs) (substETerm eσ e)

  TErases-subst CS OUS {σ = σ} ts (TEBoxProp {s = s} tu hp) =
    TEBoxProp (TyTerm-subst-full CS OUS (tsCtx ts) tu) (trans (substSort-preserves-prop σ s) hp)
  TErases-subst CS OUS ts (TEBoxType tu rta) =
    TEBoxType (TyTerm-subst-full CS OUS (tsCtx ts) tu) (ReducesTo-subst-TSort (tsCtx ts) rta)
  TErases-subst CS OUS ts (TEBoxLevel tu rta) =
    TEBoxLevel (TyTerm-subst-full CS OUS (tsCtx ts) tu) (ReducesTo-subst-TLevel (tsCtx ts) rta)
  TErases-subst _ _ ts (TEVar (⟨ w ⟩ k) eqΩ) = tSubstRel-apply ts w k eqΩ
  TErases-subst _ _ {Δ = Δ} {q₂ = q₂} {σ = σ} _ (TEDef f eqΩ) =
    transport (λ ty → TErases Δ q₂ (TDef f) ty (EDef f)) (sym (subst-getType σ f)) (TEDef f eqΩ)
  TErases-subst CS OUS {Δ = Δ} {q₂ = q₂} {σ = σ} {eσ = eσ} ts (TEDataCon d c {pars = pars} {us = us} {es = es} ers) =
    transport (λ ty → TErases Δ q₂ (TDataCon {d = d} c (substTermS σ us)) ty (ECon d c (substETermList eσ es)))
              (sym (subst-dataConstructorType σ (sigData sig d) (sigCons sig d c) pars us))
              (TEDataCon d c (transport (λ tel → TErasesTermS Δ q₂ (substTermS σ us) tel (substETermList eσ es)) (subst-instConIndTel σ (sigCons sig d c) pars) (TErasesTermS-subst CS OUS ts ers)))
  TErases-subst CS OUS {Δ = Δ} {q₂ = q₂} {σ = σ} {eσ = eσ} ts (TERecCon rn {pars = pars} {us = us} {es = es} ers) =
    transport (λ ty → TErases Δ q₂ (TRecCon rn (substTermS σ us)) ty (ERecCon rn (substETermList eσ es)))
              (sym (subst-recordConstructorType σ (sigRecs sig rn) pars))
              (TERecCon rn (transport (λ tel → TErasesTermS Δ q₂ (substTermS σ us) tel (substETermList eσ es)) (subst-instRecConArgTel σ (sigRecs sig rn) pars) (TErasesTermS-subst CS OUS ts ers)))
  TErases-subst CS OUS {Δ = Δ} {q₂ = q₂} {σ = σ} ts (TELam {x = x} {q = q} {a = a@(El _ _)} {b = b@(El _ _)} er) =
    transport (λ s → TErases Δ q₂ (TLam x _) (El s (TPi q x (substType σ a) (substType (liftBindSubst {x = x} {y = x} σ) b))) (ELam x _))
              (sym (substSort-piSort {x = x} σ (typeSort a) (typeSort b)))
              (TELam (TErases-subst CS OUS (tSubstRel-keep-extend {x = x} {q = q} ts a) er))
  TErases-subst CS OUS {Γ = Γ} {Δ = Δ} {q₂ = q₂} {σ = σ} ts (TEApp {x = x} {b = b} {v = v} eru erv) =
    transport (λ ty → TErases Δ q₂ (TApp _ _) ty (EApp _ _))
              (sym (substType-substTop {x = x} σ (singScope Γ) (singScope Δ) v b))
              (TEApp (TErases-subst CS OUS ts eru) (TErases-subst CS OUS ts erv))
  TErases-subst CS OUS {Γ = Γ} {Δ = Δ} {q₂ = q₂} {σ = σ} ts (TEApp0 {x = x} {b = b} {v = v} eru tv) =
    transport (λ ty → TErases Δ q₂ (TApp _ _) ty (EApp _ EBox))
              (sym (substType-substTop {x = x} σ (singScope Γ) (singScope Δ) v b))
              (TEApp0 (TErases-subst CS OUS ts eru) (TyTerm-subst-full CS OUS (tsCtx ts) tv))
  TErases-subst CS OUS {Γ = Γ} {Δ = Δ} {q₂ = q₂} {σ = σ} {u = TProj {rn = rn} u f} ts (TEProj {rsort = rsort} {pars = pars} _ rfields eqΩ pp eru) =
    let rt    = sigRecs sig rn
        pty0  = projectionType Γ (etaProjTermS rfields (TProj {rn = rn} u)) rt pars f
        ptyEq : substType σ pty0
                ≡ projectionType Δ (etaProjTermS rfields (TProj {rn = rn} (substTerm σ u))) rt (substTermS σ pars) f
        ptyEq = trans (subst-projectionType σ Γ Δ (etaProjTermS rfields (TProj {rn = rn} u)) rt pars f)
                      (cong (λ ts' → projectionType Δ ts' rt (substTermS σ pars) f)
                            (subst-etaProjTermS σ rfields (TProj {rn = rn} u)))
        pp'   : propProjOk (substSort σ rsort) (typeSort (projectionType Δ (etaProjTermS rfields (TProj {rn = rn} (substTerm σ u))) rt (substTermS σ pars) f)) ≡ True
        pp'   = trans (cong (λ ty → propProjOk (substSort σ rsort) (typeSort ty)) (sym ptyEq))
                      (trans (cong (propProjOk (substSort σ rsort)) (sym (subst-typeSort σ pty0)))
                             (trans (subst-propProjOk σ rsort (typeSort pty0)) pp))
    in transport (λ ty → TErases Δ q₂ (TProj (substTerm σ u) f) ty (EProj rn _ (value (proj₂ f)))) (sym ptyEq)
                 (TEProj f rfields eqΩ pp' (TErases-subst CS OUS ts eru))
  TErases-subst CS OUS {Γ = Γ} {Δ = Δ} {q₂ = q₂} {σ = σ} {eσ = eσ} ts (TECase {y = y} d {pars = pars} {ixs = ixs} {u = scrut} {bs = cases} {ret = ret@(El sret tret)} {eu = eu} {ebs = ebs} pe tm eru erbs) =
    let dt  = sigData sig d
        ri  = sing (dataIxScope d)
        τm  = liftBindSubst {x = y} {y = y} (substExtScopeKeep ri σ)
        pe' : propElimOk (instDataSort dt (substTermS σ pars)) (typeSort (substType τm ret)) (substBranches σ cases) ≡ True
        pe' = trans (cong (λ s → propElimOk s (typeSort (substType τm ret)) (substBranches σ cases)) (sym (subst-instDataSort σ dt pars)))
                    (trans (subst-propElimOk σ τm (instDataSort dt pars) sret cases) pe)
        tm' = transport (λ ty → caseMotiveCtx Δ d dt ri (substTermS σ pars) y ⊢ substTerm τm tret ∶ ty)
                        (subst-sortType τm sret)
                        (TyTerm-subst-full CS OUS (ctxSubst-caseMotiveCtx {x = y} d dt ri pars (tsCtx ts)) tm)
        eru' = transport (λ s → TErases Δ q₂ (substTerm σ scrut) (El s (TData d (substTermS σ pars) (substTermS σ ixs))) (substETerm eσ eu))
                         (subst-instDataSort σ dt pars)
                         (TErases-subst CS OUS ts eru)
    in transport (λ ty → TErases Δ q₂ (TCase {x = y} d ri (substTerm σ scrut) (substBranches σ cases) (substType τm ret)) ty (ECase d (substETerm eσ eu) (substEBranches eσ ebs)))
                 (sym (subst-caseReturnType {x = y} σ Γ Δ ri scrut ixs ret))
                 (TECase d pe' tm' eru' (TErasesBrs-subst CS OUS ts erbs))
  TErases-subst CS OUS {Γ = Γ} {Δ = Δ} {q₂ = q₂} {σ = σ} ts (TECaseEmpty {y = y} d {pars = pars} {ixs = ixs} {u = scrut} {bs = cases} {ret = ret@(El sret tret)} pe tm abs tbs tu) =
    let dt  = sigData sig d
        ri  = sing (dataIxScope d)
        τm  = liftBindSubst {x = y} {y = y} (substExtScopeKeep ri σ)
        pe' : propElimOk (instDataSort dt (substTermS σ pars)) (typeSort (substType τm ret)) (substBranches σ cases) ≡ True
        pe' = trans (cong (λ s → propElimOk s (typeSort (substType τm ret)) (substBranches σ cases)) (sym (subst-instDataSort σ dt pars)))
                    (trans (subst-propElimOk σ τm (instDataSort dt pars) sret cases) pe)
        tm' = transport (λ ty → caseMotiveCtx Δ d dt ri (substTermS σ pars) y ⊢ substTerm τm tret ∶ ty)
                        (subst-sortType τm sret)
                        (TyTerm-subst-full CS OUS (ctxSubst-caseMotiveCtx {x = y} d dt ri pars (tsCtx ts)) tm)
        tu' = transport (λ s → Δ ⊢ substTerm σ scrut ∶ El s (TData d (substTermS σ pars) (substTermS σ ixs)))
                        (subst-instDataSort σ dt pars)
                        (TyTerm-subst-full CS OUS (tsCtx ts) tu)
    in transport (λ ty → TErases Δ q₂ (TCase {x = y} d ri (substTerm σ scrut) (substBranches σ cases) (substType τm ret)) ty EBox)
                 (sym (subst-caseReturnType {x = y} σ Γ Δ ri scrut ixs ret))
                 (TECaseEmpty d pe' tm' (allAbsurd-subst σ abs) (TyBranches-subst-full CS OUS (tsCtx ts) tbs) tu')
  TErases-subst CS OUS {Γ = Γ} {Δ = Δ} {q₂ = q₂} {σ = σ} {eσ = eσ} ts (TECaseForced {y = y} d {pars = pars} {ixs = ixs} {u = scrut} {bs = cases} {ret = ret@(El sret tret)} {e = ef} pe tm fb tu) =
    let dt  = sigData sig d
        ri  = sing (dataIxScope d)
        τm  = liftBindSubst {x = y} {y = y} (substExtScopeKeep ri σ)
        pe' : propElimOk (instDataSort dt (substTermS σ pars)) (typeSort (substType τm ret)) (substBranches σ cases) ≡ True
        pe' = trans (cong (λ s → propElimOk s (typeSort (substType τm ret)) (substBranches σ cases)) (sym (subst-instDataSort σ dt pars)))
                    (trans (subst-propElimOk σ τm (instDataSort dt pars) sret cases) pe)
        tm' = transport (λ ty → caseMotiveCtx Δ d dt ri (substTermS σ pars) y ⊢ substTerm τm tret ∶ ty)
                        (subst-sortType τm sret)
                        (TyTerm-subst-full CS OUS (ctxSubst-caseMotiveCtx {x = y} d dt ri pars (tsCtx ts)) tm)
        tu' = transport (λ s → Δ ⊢ substTerm σ scrut ∶ El s (TData d (substTermS σ pars) (substTermS σ ixs)))
                        (subst-instDataSort σ dt pars)
                        (TyTerm-subst-full CS OUS (tsCtx ts) tu)
    in transport (λ ty → TErases Δ q₂ (TCase {x = y} d ri (substTerm σ scrut) (substBranches σ cases) (substType τm ret)) ty (substETerm eσ ef))
                 (sym (subst-caseReturnType {x = y} σ Γ Δ ri scrut ixs ret))
                 (TECaseForced d pe' tm' (TForcedBranch-subst CS OUS ts fb) tu')
  TErases-subst _ _ _ (TELit lit) = TELit lit
  TErases-subst CS OUS {Γ = Γ} {Δ = Δ} {q₂ = q₂} {σ = σ} ts (TELet {x = x} {a = a} {b = b} {u = u} eru erv) =
    transport (λ ty → TErases Δ q₂ (TLet x _ _) ty (ELet x _ _))
              (sym (substType-substTop {x = x} σ (singScope Γ) (singScope Δ) u b))
              (TELet (TErases-subst CS OUS ts eru) (TErases-subst CS OUS (tSubstRel-keep-let {x = x} {q = QOmega} ts u a) erv))
  TErases-subst CS OUS {Γ = Γ} {Δ = Δ} {q₂ = q₂} {σ = σ} ts (TELet0 {x = x} {a = a} {b = b} {u = u} tu erv) =
    transport (λ ty → TErases Δ q₂ (TLet x _ _) ty (ELet x EBox _))
              (sym (substType-substTop {x = x} σ (singScope Γ) (singScope Δ) u b))
              (TELet0 (TyTerm-subst-full CS OUS (tsCtx ts) tu) (TErases-subst CS OUS (tSubstRel-keep-let {x = x} {q = Q0} ts u a) erv))
  TErases-subst CS OUS {Δ = Δ} {σ = σ} ts (TEAnn {a = El s v} dl ta eru) =
    TEAnn (transport (λ l → Δ ⊢ l ∶ levelType) (Agda.Core.Metatheory.CoreSubjectReduction.subst-annotationLevel σ s) (TyTerm-subst-full CS OUS (tsCtx ts) dl))
    (transport (λ ty → Δ ⊢ substTerm σ v ∶ ty) (subst-sortType σ s)
            (TyTerm-subst-full CS OUS (tsCtx ts) ta)) (TErases-subst CS OUS ts eru)
  TErases-subst CS OUS ts (TEConv er cv) = TEConv (TErases-subst CS OUS ts er) (cs-convType-subst CS (tsCtx ts) cv)

  TErasesTermS-subst _ _ _ TENil = TENil
  TErasesTermS-subst CS OUS {Γ = Γ} {Δ = Δ} {q₂ = q₂} {σ = σ} ts (TECons {y = y} {u = u} {tel = tel} er ers) =
    TECons (TErases-subst CS OUS ts er)
           (transport (λ tl → TErasesTermS Δ q₂ _ tl _)
                      (substTel-substTop {x = y} σ (singScope Γ) (singScope Δ) u tel)
                      (TErasesTermS-subst CS OUS ts ers))
  TErasesTermS-subst CS OUS {Γ = Γ} {Δ = Δ} {q₂ = q₂} {σ = σ} ts (TECons0 {y = y} {u = u} {tel = tel} tu ers) =
    TECons0 (TyTerm-subst-full CS OUS (tsCtx ts) tu)
            (transport (λ tl → TErasesTermS Δ q₂ _ tl _)
                       (substTel-substTop {x = y} σ (singScope Γ) (singScope Δ) u tel)
                       (TErasesTermS-subst CS OUS ts ers))

  TErasesBranch-subst CS OUS {d = d} {x = x} {Γ = Γ} {Δ = Δ} {q₂ = q₂} {σ = σ} {pars = pars} {ret = ret} ts (TEBBranch c er) =
    let con = sigCons sig d c
        rf  = sing (dataFieldScope c)
        ri  = sing (dataIxScope d)
    in TEBBranch c
         (transport (λ ty → TErases (branchCtx Δ con (substTermS σ pars)) _ _ ty _)
                    (subst-branchReturnType {x = x} σ Γ Δ c con rf ri pars ret)
                    (TErases-subst CS OUS (tSubstRel-branchCtx-list con rf pars (telQtys (conIndTel con)) ts) er))
  TErasesBranch-subst _ OUS {d = d} {x = x} {pars = pars} {ixs = ixs} {u = u} {ret = ret} ts (TEBAbsurd c stops) with ous-tyBranch-absurd OUS {y = x} c {pars = pars} {ixs = ixs} {u = u} {ret = ret} (tsCtx ts) stops
  ... | TyBAbsurd _ stops' = TEBAbsurd c stops'
  ... | TyBAbsurdRed _ c₀ r neq = TEBAbsurdRed c c₀ r neq
  TErasesBranch-subst CS _ ts (TEBAbsurdRed c c₀ r neq) =
    TEBAbsurdRed c c₀ (ReducesTo-subst-TDataCon (tsCtx ts) r) neq

  TErasesBrs-subst _ _ _ TEBsNil = TEBsNil
  TErasesBrs-subst CS OUS ts (TEBsCons eb ebs) =
    TEBsCons (TErasesBranch-subst CS OUS ts eb) (TErasesBrs-subst CS OUS ts ebs)

  TForcedBranch-subst CS OUS {d = d} {x = x} {Γ = Γ} {Δ = Δ} {q₂ = q₂} {σ = σ} {eσ = eσ} {pars = pars} {ret = ret} ts (TFBHere c {erhs = erhs} er abs tbs) =
    let con = sigCons sig d c
        rf  = sing (dataFieldScope c)
        ri  = sing (dataIxScope d)
        er' = transport (λ ty → TErases (branchCtx Δ con (substTermS σ pars)) _ _ ty _)
                        (subst-branchReturnType {x = x} σ Γ Δ c con rf ri pars ret)
                        (TErases-subst CS OUS (tSubstRel-branchCtx-R con rf pars Q0 ts) er)
    in transport (TForcedBranch Δ q₂ _ _ _ _ _)
                 (sym (trans (substETerm-substEBoxes rf eσ erhs)
                             (sym (trans (substETerm-comp (extESubstBoxes rf (ESWk subRefl)) (extESubstKeep rf eσ) erhs)
                                         (substETerm-ext (comp-boxes-keep rf eσ) erhs)))))
                 (TFBHere c er' (allAbsurd-subst σ abs) (TyBranches-subst-full CS OUS (tsCtx ts) tbs))
    where
      @0 extBoxes-keep-comp-gen :
          ∀ {@0 α' β' γ' : Scope Name} {@0 rδ : RScope Name}
          (r : Singleton rδ) (τ : ESubst β' γ') (σ' : ESubst α' β') (ρ : ESubst α' γ')
        → compESubst τ σ' ≈ES ρ
        → compESubst (extESubstBoxes r τ) (extESubstKeep r σ') ≈ES extESubstBoxes r ρ
      extBoxes-keep-comp-gen ([] ⟨ refl ⟩) _ _ _ eq = eq
      extBoxes-keep-comp-gen ((Erased y ∷ s) ⟨ refl ⟩) τ σ' ρ eq =
        extBoxes-keep-comp-gen (s ⟨ refl ⟩) (ESCons {x = y} τ EBox) (liftBindESubst {x = y} σ') (ESCons {x = y} ρ EBox)
          (compESubst-cons-lift τ σ' ρ EBox eq)

      @0 comp-boxes-keep : ∀ {@0 α' β' : Scope Name} {@0 rδ : RScope Name} (r : Singleton rδ) (τ : ESubst α' β')
                         → compESubst (extESubstBoxes r (ESWk {α = β'} subRefl)) (extESubstKeep r τ)
                           ≈ES extESubstBoxes r τ
      comp-boxes-keep r τ =
        extBoxes-keep-comp-gen r (ESWk subRefl) τ τ (λ w m →
          trans (lookup-compESubst (ESWk subRefl) τ w m) (substETerm-id (lookupESubst τ w m)))
  TForcedBranch-subst CS OUS ts (TFBSkip c tb fb) =
    TFBSkip c (TyBranch-subst-full CS OUS (tsCtx ts) tb) (TForcedBranch-subst CS OUS ts fb)

---------------------------------------------------------------------------------------------------
      {- Part 4: Weakening, Cons/Ext Substitution Combinators, & Full `TErases-sim` Simulation! -}
---------------------------------------------------------------------------------------------------

  @0 tSubstRel-from-wk : {p : α ⊆ β} {Γ : Context α} {Δ : Context β} {q₁ : QtyEnv α} {q₂ : QtyEnv β}
                       → CtxWk p Γ Δ → QtyWkPres q₁ q₂ p
                       → TSubstRel Γ Δ q₁ q₂ (subToSubst (singScope Γ) p) (ESWk p)
  tSubstRel-from-wk {α = α} {β = β} {p = p} {Γ = Γ} {Δ = Δ} {q₁ = q₁} {q₂ = q₂} cw qp = record
    { tsCtx = ctxSubst-from-wk cw
    ; tsWk  = go
    }
    where
      @0 transport₃ : ∀ {A B C : Set} {x1 y1 : A} {x2 y2 : B} {x3 y3 : C} (P : A → B → C → Set)
                    → x1 ≡ y1 → x2 ≡ y2 → x3 ≡ y3 → P x1 x2 x3 → P y1 y2 y3
      transport₃ _ refl refl refl h = h

      @0 go : ∀ {@0 γ} {q : β ⊆ γ} {Δ' : Context γ} {q₂' : QtyEnv γ}
            → CtxWk q Δ Δ' → QtyWkPres q₂ q₂' q
            → ∀ (@0 w : Name) (k : w ∈ α) → lookupQtyEnv q₁ (⟨ w ⟩ k) ≡ QOmega
            → TErases Δ' q₂' (weakenTerm q (lookupSubst (subToSubst (singScope Γ) p) w k))
                             (weakenType q (substType (subToSubst (singScope Γ) p) (lookupVar Γ (⟨ w ⟩ k))))
                             (weakenETerm q (lookupESubst (ESWk p) w k))
      go {q = q} {Δ' = Δ'} {q₂' = q₂'} cw' qp' w k eqΩ =
        let cwAll = ctxWk-comp cw cw'
            qpAll = qtyWkPres-comp {p = p} {q = q} {q₁ = q₁} {q₂ = q₂} {q₃ = q₂'} qp qp'
            eqTm : weakenTerm q (lookupSubst (subToSubst (singScope Γ) p) w k) ≡ TVar (⟨ w ⟩ coerce (subTrans p q) k)
            eqTm = trans (cong (weakenTerm q) (lookup-subToSubst (singScope Γ) p w k))
                         (cong (λ j → TVar (⟨ w ⟩ j)) (coerce-subTrans p q k))
            eqTy : weakenType q (substType (subToSubst (singScope Γ) p) (lookupVar Γ (⟨ w ⟩ k)))
                   ≡ lookupVar Δ' (⟨ w ⟩ coerce (subTrans p q) k)
            eqTy = trans (cong (weakenType q) (substType-subToSubst-gen (lookup-subToSubst (singScope Γ) p) (lookupVar Γ (⟨ w ⟩ k))))
                         (trans (weakenType-comp p q (lookupVar Γ (⟨ w ⟩ k)))
                                (sym (wkVar cwAll k)))
            eqE : weakenETerm q (EVar (⟨ w ⟩ coerce p k)) ≡ EVar (⟨ w ⟩ coerce (subTrans p q) k)
            eqE = cong (λ j → EVar (⟨ w ⟩ j)) (coerce-subTrans p q k)
        in transport₃ (TErases Δ' q₂') (sym eqTm) (sym eqTy) (sym eqE)
                      (TEVar (⟨ w ⟩ coerce (subTrans p q) k) (qpAll w k eqΩ))

  @0 TErases-wk-full :
      (CS : ConvSubstHyp) (OUS : OpenUnifSubstHyp)
      {p : α ⊆ β} {Γ : Context α} {Δ : Context β} {q₁ : QtyEnv α} {q₂ : QtyEnv β}
      {u : Term α} {a : Type α} {e : ETerm α}
    → CtxWk p Γ Δ → QtyWkPres q₁ q₂ p → TErases Γ q₁ u a e
    → TErases Δ q₂ (weakenTerm p u) (weakenType p a) (weakenETerm p e)
  TErases-wk-full CS OUS {p = p} {Γ = Γ} {Δ = Δ} {q₂ = q₂} {u = u} {a = a} {e = e} cw qp er =
    transport₃ (TErases Δ q₂)
               (substTerm-subToSubst (singScope Γ) p u)
               (substType-subToSubst-gen (lookup-subToSubst (singScope Γ) p) a)
               (substETerm-wk p e)
               (TErases-subst CS OUS (tSubstRel-from-wk cw qp) er)
    where
      @0 transport₃ : ∀ {A B C : Set} {x1 y1 : A} {x2 y2 : B} {x3 y3 : C} (P : A → B → C → Set)
                    → x1 ≡ y1 → x2 ≡ y2 → x3 ≡ y3 → P x1 x2 x3 → P y1 y2 y3
      transport₃ _ refl refl refl h = h

  @0 tSubstRel-cons-extend-Ω :
      (CS : ConvSubstHyp) (OUS : OpenUnifSubstHyp)
      {@0 x : Name} {Γ : Context α} {Δ : Context β} {q₁ : QtyEnv α} {q₂ : QtyEnv β}
      {σ : α ⇒ β} {eσ : ESubst α β} {u : Term β} {a : Type α} {eu : ETerm β}
    → TSubstRel Γ Δ q₁ q₂ σ eσ
    → TErases Δ q₂ u (substType σ a) eu
    → TSubstRel (Γ , x ∶ a) Δ (QEExtend QOmega q₁) q₂ (σ ▹ x ↦ u) (ESCons {x = x} eσ eu)
  tSubstRel-cons-extend-Ω {α = α} {β = β} CS OUS {x = x} {Γ = Γ} {Δ = Δ} {q₁ = q₁} {q₂ = q₂} {σ = σ} {eσ = eσ} {u = u} {a = a} {eu = eu} ts eru = record
    { tsCtx = ctxSubst-cons-extend-full CS OUS {x = x} (tsCtx ts) (TErases-to-TyTerm eru)
    ; tsWk  = go
    }
    where
      @0 transport₃ : ∀ {A B C : Set} {x1 y1 : A} {x2 y2 : B} {x3 y3 : C} (P : A → B → C → Set)
                    → x1 ≡ y1 → x2 ≡ y2 → x3 ≡ y3 → P x1 x2 x3 → P y1 y2 y3
      transport₃ _ refl refl refl h = h
      @0 inBindCase-there-loc : ∀ {A : Set} {@0 α' : Scope Name} {@0 y' w' : Name} (j : w' ∈ α')
                                  (f : w' ∈ α' → A) (g : @0 w' ≡ y' → A)
                              → inBindCase (inThere j) f g ≡ f j
      inBindCase-there-loc (Zero  ⟨ IsZero refl ⟩) _ _ = refl
      inBindCase-there-loc (Suc _ ⟨ IsSuc _ ⟩)     _ _ = refl

      @0 go : ∀ {@0 γ} {p : β ⊆ γ} {Δ' : Context γ} {q₂' : QtyEnv γ}
            → CtxWk p Δ Δ' → QtyWkPres q₂ q₂' p
            → ∀ (@0 w : Name) (k : w ∈ (α ▸ x)) → lookupQtyEnv (QEExtend QOmega q₁) (⟨ w ⟩ k) ≡ QOmega
            → TErases Δ' q₂' (weakenTerm p (lookupSubst (σ ▹ x ↦ u) w k))
                             (weakenType p (substType (σ ▹ x ↦ u) (lookupVar (Γ , x ∶ a) (⟨ w ⟩ k))))
                             (weakenETerm p (lookupESubst (ESCons {x = x} eσ eu) w k))
      go {p = p} {Δ' = Δ'} {q₂' = q₂'} cw qp _ (Zero ⟨ IsZero refl ⟩) _ =
        transport (λ ty → TErases Δ' q₂' (weakenTerm p u) (weakenType p ty) (weakenETerm p eu))
                  (sym (substType-weaken-drop {x = x} σ u a))
                  (TErases-wk-full CS OUS cw qp eru)
      go {p = p} {Δ' = Δ'} {q₂' = q₂'} cw qp w (Suc n ⟨ IsSuc k ⟩) eqΩ =
        transport₃ (λ t ty e → TErases Δ' q₂' (weakenTerm p t) (weakenType p ty) (weakenETerm p e))
                   (sym (lookupSubst-cons-there-c {y = x} σ u w (n ⟨ k ⟩)))
                   (trans (sym (substType-weaken-drop {x = x} σ u (lookupVar Γ (⟨ w ⟩ (n ⟨ k ⟩)))))
                          (cong (substType (σ ▹ x ↦ u)) (sym (inBindCase-there-loc (n ⟨ k ⟩) _ _))))
                   (sym (lookupESubst-cons-there eσ eu w (n ⟨ k ⟩)))
                   (tsWk ts cw qp w (n ⟨ k ⟩) eqΩ)

  @0 tSubstRel-cons-extend-0 :
      (CS : ConvSubstHyp) (OUS : OpenUnifSubstHyp)
      {@0 x : Name} {Γ : Context α} {Δ : Context β} {q₁ : QtyEnv α} {q₂ : QtyEnv β}
      {σ : α ⇒ β} {eσ : ESubst α β} {u : Term β} {a : Type α} {eu : ETerm β}
    → TSubstRel Γ Δ q₁ q₂ σ eσ
    → Δ ⊢ u ∶ substType σ a
    → TSubstRel (Γ , x ∶ a) Δ (QEExtend Q0 q₁) q₂ (σ ▹ x ↦ u) (ESCons {x = x} eσ eu)
  tSubstRel-cons-extend-0 {α = α} {β = β} CS OUS {x = x} {Γ = Γ} {Δ = Δ} {q₁ = q₁} {q₂ = q₂} {σ = σ} {eσ = eσ} {u = u} {a = a} {eu = eu} ts tu = record
    { tsCtx = ctxSubst-cons-extend-full CS OUS {x = x} (tsCtx ts) tu
    ; tsWk  = go
    }
    where
      @0 transport₃ : ∀ {A B C : Set} {x1 y1 : A} {x2 y2 : B} {x3 y3 : C} (P : A → B → C → Set)
                    → x1 ≡ y1 → x2 ≡ y2 → x3 ≡ y3 → P x1 x2 x3 → P y1 y2 y3
      transport₃ _ refl refl refl h = h
      @0 inBindCase-there-loc : ∀ {A : Set} {@0 α' : Scope Name} {@0 y' w' : Name} (j : w' ∈ α')
                                  (f : w' ∈ α' → A) (g : @0 w' ≡ y' → A)
                              → inBindCase (inThere j) f g ≡ f j
      inBindCase-there-loc (Zero  ⟨ IsZero refl ⟩) _ _ = refl
      inBindCase-there-loc (Suc _ ⟨ IsSuc _ ⟩)     _ _ = refl

      @0 go : ∀ {@0 γ} {p : β ⊆ γ} {Δ' : Context γ} {q₂' : QtyEnv γ}
            → CtxWk p Δ Δ' → QtyWkPres q₂ q₂' p
            → ∀ (@0 w : Name) (k : w ∈ (α ▸ x)) → lookupQtyEnv (QEExtend Q0 q₁) (⟨ w ⟩ k) ≡ QOmega
            → TErases Δ' q₂' (weakenTerm p (lookupSubst (σ ▹ x ↦ u) w k))
                             (weakenType p (substType (σ ▹ x ↦ u) (lookupVar (Γ , x ∶ a) (⟨ w ⟩ k))))
                             (weakenETerm p (lookupESubst (ESCons {x = x} eσ eu) w k))
      go _ _ _ (Zero ⟨ IsZero refl ⟩) ()
      go {p = p} {Δ' = Δ'} {q₂' = q₂'} cw qp w (Suc n ⟨ IsSuc k ⟩) eqΩ =
        transport₃ (λ t ty e → TErases Δ' q₂' (weakenTerm p t) (weakenType p ty) (weakenETerm p e))
                   (sym (lookupSubst-cons-there-c {y = x} σ u w (n ⟨ k ⟩)))
                   (trans (sym (substType-weaken-drop {x = x} σ u (lookupVar Γ (⟨ w ⟩ (n ⟨ k ⟩)))))
                          (cong (substType (σ ▹ x ↦ u)) (sym (inBindCase-there-loc (n ⟨ k ⟩) _ _))))
                   (sym (lookupESubst-cons-there eσ eu w (n ⟨ k ⟩)))
                   (tsWk ts cw qp w (n ⟨ k ⟩) eqΩ)

  @0 tSubstRel-cons-let-Ω :
      (CS : ConvSubstHyp) (OUS : OpenUnifSubstHyp)
      {@0 x : Name} {Γ : Context α} {Δ : Context β} {q₁ : QtyEnv α} {q₂ : QtyEnv β}
      {σ : α ⇒ β} {eσ : ESubst α β} {u : Term α} {a : Type α} {eu : ETerm β}
    → TSubstRel Γ Δ q₁ q₂ σ eσ
    → TErases Δ q₂ (substTerm σ u) (substType σ a) eu
    → TSubstRel (CtxLet Γ x u a) Δ (QEExtend QOmega q₁) q₂ (σ ▹ x ↦ substTerm σ u) (ESCons {x = x} eσ eu)
  tSubstRel-cons-let-Ω {α = α} {β = β} CS OUS {x = x} {Γ = Γ} {Δ = Δ} {q₁ = q₁} {q₂ = q₂} {σ = σ} {eσ = eσ} {u = u} {a = a} {eu = eu} ts eru = record
    { tsCtx = ctxSubst-cons-let-full CS OUS {x = x} (tsCtx ts) (TErases-to-TyTerm eru)
    ; tsWk  = go
    }
    where
      @0 transport₃ : ∀ {A B C : Set} {x1 y1 : A} {x2 y2 : B} {x3 y3 : C} (P : A → B → C → Set)
                    → x1 ≡ y1 → x2 ≡ y2 → x3 ≡ y3 → P x1 x2 x3 → P y1 y2 y3
      transport₃ _ refl refl refl h = h
      @0 inBindCase-there-loc : ∀ {A : Set} {@0 α' : Scope Name} {@0 y' w' : Name} (j : w' ∈ α')
                                  (f : w' ∈ α' → A) (g : @0 w' ≡ y' → A)
                              → inBindCase (inThere j) f g ≡ f j
      inBindCase-there-loc (Zero  ⟨ IsZero refl ⟩) _ _ = refl
      inBindCase-there-loc (Suc _ ⟨ IsSuc _ ⟩)     _ _ = refl

      @0 go : ∀ {@0 γ} {p : β ⊆ γ} {Δ' : Context γ} {q₂' : QtyEnv γ}
            → CtxWk p Δ Δ' → QtyWkPres q₂ q₂' p
            → ∀ (@0 w : Name) (k : w ∈ (α ▸ x)) → lookupQtyEnv (QEExtend QOmega q₁) (⟨ w ⟩ k) ≡ QOmega
            → TErases Δ' q₂' (weakenTerm p (lookupSubst (σ ▹ x ↦ substTerm σ u) w k))
                             (weakenType p (substType (σ ▹ x ↦ substTerm σ u) (lookupVar (CtxLet Γ x u a) (⟨ w ⟩ k))))
                             (weakenETerm p (lookupESubst (ESCons {x = x} eσ eu) w k))
      go {p = p} {Δ' = Δ'} {q₂' = q₂'} cw qp _ (Zero ⟨ IsZero refl ⟩) _ =
        transport (λ ty → TErases Δ' q₂' (weakenTerm p (substTerm σ u)) (weakenType p ty) (weakenETerm p eu))
                  (sym (substType-weaken-drop {x = x} σ (substTerm σ u) a))
                  (TErases-wk-full CS OUS cw qp eru)
      go {p = p} {Δ' = Δ'} {q₂' = q₂'} cw qp w (Suc n ⟨ IsSuc k ⟩) eqΩ =
        transport₃ (λ t ty e → TErases Δ' q₂' (weakenTerm p t) (weakenType p ty) (weakenETerm p e))
                   (sym (lookupSubst-cons-there-c {y = x} σ (substTerm σ u) w (n ⟨ k ⟩)))
                   (trans (sym (substType-weaken-drop {x = x} σ (substTerm σ u) (lookupVar Γ (⟨ w ⟩ (n ⟨ k ⟩)))))
                          (cong (substType (σ ▹ x ↦ substTerm σ u)) (sym (inBindCase-there-loc (n ⟨ k ⟩) _ _))))
                   (sym (lookupESubst-cons-there eσ eu w (n ⟨ k ⟩)))
                   (tsWk ts cw qp w (n ⟨ k ⟩) eqΩ)

  @0 tSubstRel-cons-let-0 :
      (CS : ConvSubstHyp) (OUS : OpenUnifSubstHyp)
      {@0 x : Name} {Γ : Context α} {Δ : Context β} {q₁ : QtyEnv α} {q₂ : QtyEnv β}
      {σ : α ⇒ β} {eσ : ESubst α β} {u : Term α} {a : Type α} {eu : ETerm β}
    → TSubstRel Γ Δ q₁ q₂ σ eσ
    → Δ ⊢ substTerm σ u ∶ substType σ a
    → TSubstRel (CtxLet Γ x u a) Δ (QEExtend Q0 q₁) q₂ (σ ▹ x ↦ substTerm σ u) (ESCons {x = x} eσ eu)
  tSubstRel-cons-let-0 {α = α} {β = β} CS OUS {x = x} {Γ = Γ} {Δ = Δ} {q₁ = q₁} {q₂ = q₂} {σ = σ} {eσ = eσ} {u = u} {a = a} {eu = eu} ts tu = record
    { tsCtx = ctxSubst-cons-let-full CS OUS {x = x} (tsCtx ts) tu
    ; tsWk  = go
    }
    where
      @0 transport₃ : ∀ {A B C : Set} {x1 y1 : A} {x2 y2 : B} {x3 y3 : C} (P : A → B → C → Set)
                    → x1 ≡ y1 → x2 ≡ y2 → x3 ≡ y3 → P x1 x2 x3 → P y1 y2 y3
      transport₃ _ refl refl refl h = h
      @0 inBindCase-there-loc : ∀ {A : Set} {@0 α' : Scope Name} {@0 y' w' : Name} (j : w' ∈ α')
                                  (f : w' ∈ α' → A) (g : @0 w' ≡ y' → A)
                              → inBindCase (inThere j) f g ≡ f j
      inBindCase-there-loc (Zero  ⟨ IsZero refl ⟩) _ _ = refl
      inBindCase-there-loc (Suc _ ⟨ IsSuc _ ⟩)     _ _ = refl

      @0 go : ∀ {@0 γ} {p : β ⊆ γ} {Δ' : Context γ} {q₂' : QtyEnv γ}
            → CtxWk p Δ Δ' → QtyWkPres q₂ q₂' p
            → ∀ (@0 w : Name) (k : w ∈ (α ▸ x)) → lookupQtyEnv (QEExtend Q0 q₁) (⟨ w ⟩ k) ≡ QOmega
            → TErases Δ' q₂' (weakenTerm p (lookupSubst (σ ▹ x ↦ substTerm σ u) w k))
                             (weakenType p (substType (σ ▹ x ↦ substTerm σ u) (lookupVar (CtxLet Γ x u a) (⟨ w ⟩ k))))
                             (weakenETerm p (lookupESubst (ESCons {x = x} eσ eu) w k))
      go _ _ _ (Zero ⟨ IsZero refl ⟩) ()
      go {p = p} {Δ' = Δ'} {q₂' = q₂'} cw qp w (Suc n ⟨ IsSuc k ⟩) eqΩ =
        transport₃ (λ t ty e → TErases Δ' q₂' (weakenTerm p t) (weakenType p ty) (weakenETerm p e))
                   (sym (lookupSubst-cons-there-c {y = x} σ (substTerm σ u) w (n ⟨ k ⟩)))
                   (trans (sym (substType-weaken-drop {x = x} σ (substTerm σ u) (lookupVar Γ (⟨ w ⟩ (n ⟨ k ⟩)))))
                          (cong (substType (σ ▹ x ↦ substTerm σ u)) (sym (inBindCase-there-loc (n ⟨ k ⟩) _ _))))
                   (sym (lookupESubst-cons-there eσ eu w (n ⟨ k ⟩)))
                   (tsWk ts cw qp w (n ⟨ k ⟩) eqΩ)

  -- | Building `TSubstRel` for `extSubst` + `extESubstList` from `TErasesTermS`!
  @0 tSubstRel-extSubst-list :
      (CS : ConvSubstHyp) (OUS : OpenUnifSubstHyp)
      {Γ : Context α} {Δ : Context β} {q₁ : QtyEnv α} {q₂ : QtyEnv β}
      {σ : α ⇒ β} {eσ : ESubst α β}
      (r : Singleton rγ) {args : TermS β rγ} {tel : Telescope α rγ} {eargs : List (ETerm β)}
    → TSubstRel Γ Δ q₁ q₂ σ eσ
    → TErasesTermS Δ q₂ args (substTelescope σ tel) eargs
    → Σ[ eσ' ∈ ESubst (α ◂▸ rγ) β ]
        (extESubstList r eσ eargs ≡ Just eσ'
         ∧ TSubstRel (addContextTel Γ tel) Δ (extendQtyEnvList r (telQtys tel) q₁) q₂ (extSubst σ args) eσ')
  tSubstRel-extSubst-list _ _ ([] ⟨ refl ⟩) {tel = EmptyTel} ts TENil = _ , (refl , ts)
  tSubstRel-extSubst-list CS OUS {Δ = Δ} {σ = σ} {eσ = eσ} ((Erased y ∷ s) ⟨ refl ⟩) {args = TSCons arg args} {tel = ExtendTel QOmega _ a tel} ts (TECons er ers) =
    let ts' = tSubstRel-cons-extend-Ω CS OUS {x = y} ts er
        eqTel : substTelescope (idSubst (singScope Δ) ▹ y ↦ arg) (substTelescope (liftBindSubst {x = y} {y = y} σ) tel)
                ≡ substTelescope (σ ▹ y ↦ arg) tel
        eqTel = trans (substTelescope-comp (liftBindSubst {x = y} {y = y} σ) (idSubst (singScope Δ) ▹ y ↦ arg) tel)
                      (substTelescope-ext (agree y σ Δ arg) tel)
    in tSubstRel-extSubst-list CS OUS (s ⟨ refl ⟩) ts' (transport (λ t → TErasesTermS Δ _ args t _) eqTel ers)
    where
      @0 agree : ∀ {@0 α' β'} (@0 z : Name) (τ : α' ⇒ β') (Δ' : Context β') (t : Term β')
                 → ∀ (@0 w) (k : w ∈ (α' ▸ z))
                 → lookupSubst (composeSubst (liftBindSubst {x = z} {y = z} τ) (idSubst (singScope Δ') ▹ z ↦ t)) w k
                   ≡ lookupSubst (τ ▹ z ↦ t) w k
      agree _ _ _ _ _ (Zero ⟨ IsZero refl ⟩) = refl
      agree z τ Δ' t w (Suc n ⟨ IsSuc k ⟩) =
        trans (composeSubst-liftBind-cons {y = z} τ (idSubst (singScope Δ')) t w (inThere (n ⟨ k ⟩)))
              (trans (lookupSubst-cons-there-c {y = z} (composeSubst τ (idSubst (singScope Δ'))) t w (n ⟨ k ⟩))
                     (trans (lookup-composeSubst τ (idSubst (singScope Δ')) w (n ⟨ k ⟩))
                            (trans (substTerm-id (singScope Δ') (lookupSubst τ w (n ⟨ k ⟩)))
                                   (sym (lookupSubst-cons-there-c {y = z} τ t w (n ⟨ k ⟩))))))
  tSubstRel-extSubst-list CS OUS {Δ = Δ} {σ = σ} {eσ = eσ} ((Erased y ∷ s) ⟨ refl ⟩) {args = TSCons arg args} {tel = ExtendTel Q0 _ a tel} ts (TECons0 tu ers) =
    let ts' = tSubstRel-cons-extend-0 CS OUS {x = y} {eu = EBox} ts tu
        eqTel : substTelescope (idSubst (singScope Δ) ▹ y ↦ arg) (substTelescope (liftBindSubst {x = y} {y = y} σ) tel)
                ≡ substTelescope (σ ▹ y ↦ arg) tel
        eqTel = trans (substTelescope-comp (liftBindSubst {x = y} {y = y} σ) (idSubst (singScope Δ) ▹ y ↦ arg) tel)
                      (substTelescope-ext (agree y σ Δ arg) tel)
    in tSubstRel-extSubst-list CS OUS (s ⟨ refl ⟩) ts' (transport (λ t → TErasesTermS Δ _ args t _) eqTel ers)
    where
      @0 agree : ∀ {@0 α' β'} (@0 z : Name) (τ : α' ⇒ β') (Δ' : Context β') (t : Term β')
                 → ∀ (@0 w) (k : w ∈ (α' ▸ z))
                 → lookupSubst (composeSubst (liftBindSubst {x = z} {y = z} τ) (idSubst (singScope Δ') ▹ z ↦ t)) w k
                   ≡ lookupSubst (τ ▹ z ↦ t) w k
      agree _ _ _ _ _ (Zero ⟨ IsZero refl ⟩) = refl
      agree z τ Δ' t w (Suc n ⟨ IsSuc k ⟩) =
        trans (composeSubst-liftBind-cons {y = z} τ (idSubst (singScope Δ')) t w (inThere (n ⟨ k ⟩)))
              (trans (lookupSubst-cons-there-c {y = z} (composeSubst τ (idSubst (singScope Δ'))) t w (n ⟨ k ⟩))
                     (trans (lookup-composeSubst τ (idSubst (singScope Δ')) w (n ⟨ k ⟩))
                            (trans (substTerm-id (singScope Δ') (lookupSubst τ w (n ⟨ k ⟩)))
                                   (sym (lookupSubst-cons-there-c {y = z} τ t w (n ⟨ k ⟩))))))

  -- | Building `TSubstRel` for `extSubst` + `extESubstBoxes` when all fields are `Q0` (`TECaseForced`)!
  @0 tSubstRel-extSubst-boxes :
      (CS : ConvSubstHyp) (OUS : OpenUnifSubstHyp)
      {Γ : Context α} {Δ : Context β} {q₁ : QtyEnv α} {q₂ : QtyEnv β}
      {σ : α ⇒ β} {eσ : ESubst α β}
      (r : Singleton rγ) {args : TermS β rγ} {tel : Telescope α rγ}
    → TSubstRel Γ Δ q₁ q₂ σ eσ
    → Δ ⊢ˢ args ∶ substTelescope σ tel
    → TSubstRel (addContextTel Γ tel) Δ (extendQtyEnvR r Q0 q₁) q₂ (extSubst σ args) (extESubstBoxes r eσ)
  tSubstRel-extSubst-boxes _ _ ([] ⟨ refl ⟩) {tel = EmptyTel} ts TyNil = ts
  tSubstRel-extSubst-boxes CS OUS {Δ = Δ} {σ = σ} ((Erased y ∷ s) ⟨ refl ⟩) {args = TSCons arg args} {tel = ExtendTel _ _ a tel} ts (TyCons tu tus) =
    let ts' = tSubstRel-cons-extend-0 CS OUS {x = y} {eu = EBox} ts tu
        eqTel : substTelescope (idSubst (singScope Δ) ▹ y ↦ arg) (substTelescope (liftBindSubst {x = y} {y = y} σ) tel)
                ≡ substTelescope (σ ▹ y ↦ arg) tel
        eqTel = trans (substTelescope-comp (liftBindSubst {x = y} {y = y} σ) (idSubst (singScope Δ) ▹ y ↦ arg) tel)
                      (substTelescope-ext (agree y σ Δ arg) tel)
    in tSubstRel-extSubst-boxes CS OUS (s ⟨ refl ⟩) ts' (transport (λ t → Δ ⊢ˢ args ∶ t) eqTel tus)
    where
      @0 agree : ∀ {@0 α' β'} (@0 z : Name) (τ : α' ⇒ β') (Δ' : Context β') (t : Term β')
                 → ∀ (@0 w) (k : w ∈ (α' ▸ z))
                 → lookupSubst (composeSubst (liftBindSubst {x = z} {y = z} τ) (idSubst (singScope Δ') ▹ z ↦ t)) w k
                   ≡ lookupSubst (τ ▹ z ↦ t) w k
      agree _ _ _ _ _ (Zero ⟨ IsZero refl ⟩) = refl
      agree z τ Δ' t w (Suc n ⟨ IsSuc k ⟩) =
        trans (composeSubst-liftBind-cons {y = z} τ (idSubst (singScope Δ')) t w (inThere (n ⟨ k ⟩)))
              (trans (lookupSubst-cons-there-c {y = z} (composeSubst τ (idSubst (singScope Δ'))) t w (n ⟨ k ⟩))
                     (trans (lookup-composeSubst τ (idSubst (singScope Δ')) w (n ⟨ k ⟩))
                            (trans (substTerm-id (singScope Δ') (lookupSubst τ w (n ⟨ k ⟩)))
                                   (sym (lookupSubst-cons-there-c {y = z} τ t w (n ⟨ k ⟩))))))

  @0 telQtyAt-there : ∀ {@0 α' rδ y} (q : Qty) (a : Type α') (tl' : Telescope (α' ▸ y) rδ) (@0 v : Name) (j : InR v rδ)
                    → telQtyAt (ExtendTel q y a tl') (⟨ v ⟩ inRThere j) ≡ telQtyAt tl' (⟨ v ⟩ j)
  telQtyAt-there _ _ _ _ (Zero  ⟨ IsZeroR refl ⟩) = refl
  telQtyAt-there _ _ _ _ (Suc _ ⟨ IsSucR _ ⟩)     = refl

  @0 telQtyAt-subst : ∀ {@0 α' β' rδ} (τ : α' ⇒ β') (tl' : Telescope α' rδ) (g' : NameInR rδ)
                    → telQtyAt (substTelescope τ tl') g' ≡ telQtyAt tl' g'
  telQtyAt-subst _ EmptyTel (⟨ _ ⟩ (_ ⟨ () ⟩))
  telQtyAt-subst _ (ExtendTel _ _ _ _) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) = refl
  telQtyAt-subst τ (ExtendTel q y a tl') (⟨ v ⟩ (Suc m ⟨ IsSucR j ⟩)) =
    trans (telQtyAt-there q (substType τ a) (substTelescope (liftBindSubst {x = y} {y = y} τ) tl') v (m ⟨ j ⟩))
          (trans (telQtyAt-subst (liftBindSubst {x = y} {y = y} τ) tl' (⟨ v ⟩ (m ⟨ j ⟩)))
                 (sym (telQtyAt-there q a tl' v (m ⟨ j ⟩))))

  -- | Extracting the erased field at `f` from `TErasesTermS` when `telQtyAt tel f ≡ QOmega`!
  @0 TErasesTermS-lookup :
      ∀ {Γ : Context α} {qenv : QtyEnv α} {args : TermS α rγ} {tel : Telescope α rγ} {eargs : List (ETerm α)}
    → TErasesTermS Γ qenv args tel eargs
    → (f : NameInR rγ) → telQtyAt tel f ≡ QOmega
    → Σ[ ef ∈ ETerm α ]
        (lookupEListIdx eargs (value (proj₂ f)) ≡ Just ef
         ∧ TErases Γ qenv (lookupNameRinTermS args f) (lookupNameRinTel (singScope Γ) args tel f) ef)
  TErasesTermS-lookup {α = α} {rγ = rγ} {Γ = Γ} {qenv = qenv} ers f eqΩ = go rγ ers f eqΩ
    where
      @0 go : (@0 r : RScope Name) {ts : TermS α r} {tl : Telescope α r} {es : List (ETerm α)}
            → TErasesTermS Γ qenv ts tl es → (g : NameInR r) → telQtyAt tl g ≡ QOmega
            → Σ[ ef ∈ ETerm α ]
                (lookupEListIdx es (value (proj₂ g)) ≡ Just ef
                 ∧ TErases Γ qenv (lookupNameRinTermS ts g) (lookupNameRinTel (singScope Γ) ts tl g) ef)
      go _ TENil (⟨ _ ⟩ (_ ⟨ () ⟩)) _
      go _ {ts = TSCons arg _} {tl = ExtendTel QOmega z ty _} (TECons er _) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) _ =
        _ , (refl , transport (λ t → TErases Γ qenv arg t _) (sym eqTy) er)
        where
          @0 eqTy : substTop (singScope Γ) arg (weakenType (subBindDrop {y = z} subRefl) ty) ≡ ty
          eqTy = trans (substType-weaken-gen {p = subBindDrop {y = z} subRefl}
                                             {σ = idSubst (singScope Γ) ▹ z ↦ arg}
                                             {τ = idSubst (singScope Γ)}
                                             (λ w k → trans (cong (lookupSubst (idSubst (singScope Γ) ▹ z ↦ arg) w) (coerce-subBindDrop-subRefl {y = z} k))
                                                            (lookupSubst-cons-there-c {y = z} (idSubst (singScope Γ)) arg w k))
                                             ty)
                       (substType-id (singScope Γ) ty)
      go _ (TECons0 _ _) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) ()
      go _ {ts = TSCons arg ts'} {tl = ExtendTel QOmega z ty tl} (TECons _ ers') (⟨ w ⟩ (Suc n ⟨ IsSucR k ⟩)) eqΩ' =
        let eqQty = trans (telQtyAt-subst (idSubst (singScope Γ) ▹ z ↦ arg) tl (⟨ w ⟩ (n ⟨ k ⟩)))
                          (trans (sym (telQtyAt-there QOmega ty tl w (n ⟨ k ⟩))) eqΩ')
            (ef , lk , erf) = go _ ers' (⟨ w ⟩ (n ⟨ k ⟩)) eqQty
        in ef , (lk , transport₂ (λ t ty' → TErases Γ qenv t ty' ef)
                                 (sym (lookupNameRinTermS-there arg ts' w (n ⟨ k ⟩)))
                                 (sym (trans (lookupNameRinTel-there (singScope Γ) arg ts' QOmega ty tl w (n ⟨ k ⟩))
                                             (lookupNameRinTel-cons-step {z = z} (singScope Γ) arg ts' tl (⟨ w ⟩ (n ⟨ k ⟩)))))
                                 erf)
      go _ {ts = TSCons arg ts'} {tl = ExtendTel Q0 z ty tl} (TECons0 _ ers') (⟨ w ⟩ (Suc n ⟨ IsSucR k ⟩)) eqΩ' =
        let eqQty = trans (telQtyAt-subst (idSubst (singScope Γ) ▹ z ↦ arg) tl (⟨ w ⟩ (n ⟨ k ⟩)))
                          (trans (sym (telQtyAt-there Q0 ty tl w (n ⟨ k ⟩))) eqΩ')
            (ef , lk , erf) = go _ ers' (⟨ w ⟩ (n ⟨ k ⟩)) eqQty
        in ef , (lk , transport₂ (λ t ty' → TErases Γ qenv t ty' ef)
                                 (sym (lookupNameRinTermS-there arg ts' w (n ⟨ k ⟩)))
                                 (sym (trans (lookupNameRinTel-there (singScope Γ) arg ts' Q0 ty tl w (n ⟨ k ⟩))
                                             (lookupNameRinTel-cons-step {z = z} (singScope Γ) arg ts' tl (⟨ w ⟩ (n ⟨ k ⟩)))))
                                 erf)

  -- | Closed Inversion Lemmas for `TErases` (using `Canonical-*` + `ReducesToHead-unique`, ZERO `IsQOmegaFn`!):
  @0 inv-TErases-TLam :
      (CI : ConvInvHyp) {@0 y : Name} {body : Term (mempty ▸ y)} {a : Type mempty} {e : ETerm mempty}
    → TErases CtxEmpty QEEmpty (TLam y body) a e
    → Either (e ≡ EBox ∧ isPropSort (typeSort a) ≡ True)
             (Σ[ q ∈ Qty ] Σ[ dom ∈ Type mempty ] Σ[ cod ∈ Type (mempty ▸ y) ] Σ[ ebody ∈ ETerm (mempty ▸ y) ]
               (e ≡ ELam y ebody
                ∧ TErases (CtxEmpty , y ∶ dom) (QEExtend q QEEmpty) body cod ebody
                ∧ CtxEmpty ⊢ El (piSort (typeSort dom) (typeSort cod)) (TPi q y dom cod) ≅ᵀ a))
  inv-TErases-TLam _ (TEBoxProp _ hp) = Left (refl , hp)
  inv-TErases-TLam CI (TEBoxType tu rta) =
    let (q , hPi) = Canonical-TLam tu (closed-SpineHeadSafe CI tu)
    in ⊥-elim (pi-neq-sort hPi (_ , rta))
    where
      @0 pi-neq-sort : ∀ {t q'} → ReducesToHead CtxEmpty t (HKPi q') → ReducesToHead CtxEmpty t HKSort → ⊥
      pi-neq-sort h1 h2 with ReducesToHead-unique {H₁ = HKPi _} {H₂ = HKSort} h1 h2
      ... | ()
  inv-TErases-TLam CI (TEBoxLevel tu rta) =
    let (q , hPi) = Canonical-TLam tu (closed-SpineHeadSafe CI tu)
    in ⊥-elim (pi-neq-lvl hPi rta)
    where
      @0 pi-neq-lvl : ∀ {t q'} → ReducesToHead CtxEmpty t (HKPi q') → ReducesToHead CtxEmpty t HKLevel → ⊥
      pi-neq-lvl h1 h2 with ReducesToHead-unique {H₁ = HKPi _} {H₂ = HKLevel} h1 h2
      ... | ()
  inv-TErases-TLam _ (TELam {q = q} {a = dom} {b = cod} {ebody = ebody} er) =
    Right (q , dom , cod , ebody , (refl , (er , CTypeRefl)))
  inv-TErases-TLam CI (TEConv er cv) with inv-TErases-TLam CI er
  ... | Left (eqE , hp) = Left (eqE , trans (sym (ConvType-preserves-prop cv)) hp)
  ... | Right (q , dom , cod , ebody , eqE , er' , cv₀) =
    Right (q , dom , cod , ebody , (eqE , (er' , ci-convType-trans CI cv₀ cv)))

  @0 inv-TErases-TRecCon :
      (CI : ConvInvHyp) {rn : NameRec} {args : TermS mempty (recFieldScope rn)} {a : Type mempty} {e : ETerm mempty}
    → TErases CtxEmpty QEEmpty (TRecCon rn args) a e
    → Either (e ≡ EBox ∧ isPropSort (typeSort a) ≡ True)
             (Σ[ pars ∈ TermS mempty (recParScope rn) ] Σ[ eargs ∈ List (ETerm mempty) ]
               (e ≡ ERecCon rn eargs
                ∧ TErasesTermS CtxEmpty QEEmpty args (instRecConArgTel (sigRecs sig rn) pars) eargs
                ∧ CtxEmpty ⊢ recordConstructorType (sigRecs sig rn) pars ≅ᵀ a))
  inv-TErases-TRecCon _ (TEBoxProp _ hp) = Left (refl , hp)
  inv-TErases-TRecCon CI (TEBoxType tu rta) =
    ⊥-elim (rec-neq-sort (Canonical-TRecCon tu (closed-SpineHeadSafe CI tu)) (_ , rta))
    where
      @0 rec-neq-sort : ∀ {t rn'} → ReducesToHead CtxEmpty t (HKRec rn') → ReducesToHead CtxEmpty t HKSort → ⊥
      rec-neq-sort h1 h2 with ReducesToHead-unique {H₁ = HKRec _} {H₂ = HKSort} h1 h2
      ... | ()
  inv-TErases-TRecCon CI (TEBoxLevel tu rta) =
    ⊥-elim (rec-neq-lvl (Canonical-TRecCon tu (closed-SpineHeadSafe CI tu)) rta)
    where
      @0 rec-neq-lvl : ∀ {t rn'} → ReducesToHead CtxEmpty t (HKRec rn') → ReducesToHead CtxEmpty t HKLevel → ⊥
      rec-neq-lvl h1 h2 with ReducesToHead-unique {H₁ = HKRec _} {H₂ = HKLevel} h1 h2
      ... | ()
  inv-TErases-TRecCon _ (TERecCon rn {pars = pars} {es = eargs} ers) =
    Right (pars , eargs , (refl , (ers , CTypeRefl)))
  inv-TErases-TRecCon CI (TEConv er cv) with inv-TErases-TRecCon CI er
  ... | Left (eqE , hp) = Left (eqE , trans (sym (ConvType-preserves-prop cv)) hp)
  ... | Right (pars , eargs , eqE , ers , cv₀) =
    Right (pars , eargs , (eqE , (ers , ci-convType-trans CI cv₀ cv)))

  @0 inv-TErases-TDataCon :
      (CI : ConvInvHyp) {@0 d : NameData} {c : NameDataCon d}
      {args : TermS mempty (dataFieldScope c)} {a : Type mempty} {e : ETerm mempty}
    → TErases CtxEmpty QEEmpty (TDataCon {d = d} c args) a e
    → Either (e ≡ EBox ∧ isPropSort (typeSort a) ≡ True)
             (Σ[ pars ∈ TermS mempty (dataParScope d) ] Σ[ eargs ∈ List (ETerm mempty) ]
               (e ≡ ECon d c eargs
                ∧ TErasesTermS CtxEmpty QEEmpty args (instConIndTel (sigCons sig d c) pars) eargs
                ∧ CtxEmpty ⊢ dataConstructorType (sigData sig d) (sigCons sig d c) pars args ≅ᵀ a))
  inv-TErases-TDataCon _ (TEBoxProp _ hp) = Left (refl , hp)
  inv-TErases-TDataCon CI (TEBoxType tu rta) =
    ⊥-elim (data-neq-sort (Canonical-TDataCon tu (closed-SpineHeadSafe CI tu)) (_ , rta))
    where
      @0 data-neq-sort : ∀ {t d'} → ReducesToHead CtxEmpty t (HKData d') → ReducesToHead CtxEmpty t HKSort → ⊥
      data-neq-sort h1 h2 with ReducesToHead-unique {H₁ = HKData _} {H₂ = HKSort} h1 h2
      ... | ()
  inv-TErases-TDataCon CI (TEBoxLevel tu rta) =
    ⊥-elim (data-neq-lvl (Canonical-TDataCon tu (closed-SpineHeadSafe CI tu)) rta)
    where
      @0 data-neq-lvl : ∀ {t d'} → ReducesToHead CtxEmpty t (HKData d') → ReducesToHead CtxEmpty t HKLevel → ⊥
      data-neq-lvl h1 h2 with ReducesToHead-unique {H₁ = HKData _} {H₂ = HKLevel} h1 h2
      ... | ()
  inv-TErases-TDataCon _ (TEDataCon d c {pars = pars} {es = eargs} ers) =
    Right (pars , eargs , (refl , (ers , CTypeRefl)))
  inv-TErases-TDataCon CI (TEConv er cv) with inv-TErases-TDataCon CI er
  ... | Left (eqE , hp) = Left (eqE , trans (sym (ConvType-preserves-prop cv)) hp)
  ... | Right (pars , eargs , eqE , ers , cv₀) =
    Right (pars , eargs , (eqE , (ers , ci-convType-trans CI cv₀ cv)))

  @0 inv-TErases-TLit :
      (CI : ConvInvHyp) {lit : Literal} {a : Type mempty} {e : ETerm mempty}
    → TErases CtxEmpty QEEmpty (TLit lit) a e → e ≡ ELit lit
  inv-TErases-TLit _ (TEBoxProp tu hp) = ⊥-elim (TyLit-not-prop tu hp)
  inv-TErases-TLit CI (TEBoxType tu rta) =
    ⊥-elim (lit-neq-sort (Canonical-TLit tu (closed-SpineHeadSafe CI tu)) (_ , rta))
    where
      @0 lit-neq-sort : ∀ {t pt} → ReducesToHead CtxEmpty t (HKPrimTy pt) → ReducesToHead CtxEmpty t HKSort → ⊥
      lit-neq-sort h1 h2 with ReducesToHead-unique {H₁ = HKPrimTy _} {H₂ = HKSort} h1 h2
      ... | ()
  inv-TErases-TLit CI (TEBoxLevel tu rta) =
    ⊥-elim (lit-neq-lvl (Canonical-TLit tu (closed-SpineHeadSafe CI tu)) rta)
    where
      @0 lit-neq-lvl : ∀ {t pt} → ReducesToHead CtxEmpty t (HKPrimTy pt) → ReducesToHead CtxEmpty t HKLevel → ⊥
      lit-neq-lvl h1 h2 with ReducesToHead-unique {H₁ = HKPrimTy _} {H₂ = HKLevel} h1 h2
      ... | ()
  inv-TErases-TLit _ (TELit _) = refl
  inv-TErases-TLit CI (TEConv er _) = inv-TErases-TLit CI er

  -- | Helpers for branch lookup on `AllAbsurdBranches`, `TErasesBrs`, `TForcedBranch`, `TDefErased`:
  @0 allAbsurd-lookup-nothing : ∀ {@0 d : NameData} {@0 cs : RScope (NameDataCon d)} {bs : Branches α d cs}
                              → AllAbsurdBranches d bs
                              → (c : NameDataCon d) → lookupBranch bs c ≡ Nothing
  allAbsurd-lookup-nothing AAbsNil _ = refl
  allAbsurd-lookup-nothing (AAbsCons {c = c'} abs) c with decNamesInR c' c
  ... | True  ⟨ refl ⟩ = refl
  ... | False ⟨ _ ⟩    = allAbsurd-lookup-nothing abs c

  @0 lookupBranch-TErasesBrs :
      ∀ {@0 d cs y} {Γ : Context α} {qenv : QtyEnv α}
        {pars : TermS α (dataParScope d)} {ixs : TermS α (dataIxScope d)}
        {u : Term α} {ret : Type (α ◂▸ dataIxScope d ▸ y)}
        {bs : Branches α d cs} {ebs : EBranches α d cs}
        (c : NameDataCon d) {rF : Singleton (dataFieldScope c)} {body : Term (α ◂▸ dataFieldScope c)}
    → TErasesBrs Γ qenv pars ixs u ret bs ebs
    → lookupBranch bs c ≡ Just (rF , body)
    → Σ[ ebody ∈ ETerm (α ◂▸ dataFieldScope c) ]
        (lookupEBranch c ebs ≡ Just (EBBranch (sing c) rF ebody)
         ∧ TErases (branchCtx Γ (sigCons sig d c) pars) (extendQtyEnvList rF (telQtys (conIndTel (sigCons sig d c))) qenv)
                   body (branchReturnType Γ c (sigCons sig d c) rF pars ret) ebody)
  lookupBranch-TErasesBrs _ TEBsNil ()
  lookupBranch-TErasesBrs c (TEBsCons (TEBBranch c' er) ebs) eq with decNamesInR c' c | decNamesInR c c' | eq
  ... | True  ⟨ refl ⟩ | True  ⟨ refl ⟩ | refl = _ , (refl , er)
  ... | True  ⟨ refl ⟩ | False ⟨ neq ⟩  | _    = ⊥-elim (neq refl)
  ... | False ⟨ neq ⟩  | True  ⟨ refl ⟩ | _    = ⊥-elim (neq refl)
  ... | False ⟨ _ ⟩    | False ⟨ _ ⟩    | eq'  = lookupBranch-TErasesBrs c ebs eq'
  lookupBranch-TErasesBrs c (TEBsCons (TEBAbsurd c' _) ebs) eq with decNamesInR c' c | decNamesInR c c' | eq
  ... | True  ⟨ refl ⟩ | _              | ()
  ... | False ⟨ neq ⟩  | True  ⟨ refl ⟩ | _    = ⊥-elim (neq refl)
  ... | False ⟨ _ ⟩    | False ⟨ _ ⟩    | eq'  = lookupBranch-TErasesBrs c ebs eq'
  lookupBranch-TErasesBrs c (TEBsCons (TEBAbsurdRed c' _ _ _) ebs) eq with decNamesInR c' c | decNamesInR c c' | eq
  ... | True  ⟨ refl ⟩ | _              | ()
  ... | False ⟨ neq ⟩  | True  ⟨ refl ⟩ | _    = ⊥-elim (neq refl)
  ... | False ⟨ _ ⟩    | False ⟨ _ ⟩    | eq'  = lookupBranch-TErasesBrs c ebs eq'

  @0 lookupBranch-TForcedBranch :
      ∀ {@0 d cs y} {Γ : Context α} {qenv : QtyEnv α}
        {pars : TermS α (dataParScope d)} {ixs : TermS α (dataIxScope d)}
        {u : Term α} {ret : Type (α ◂▸ dataIxScope d ▸ y)}
        {bs : Branches α d cs} {e : ETerm α}
        (c : NameDataCon d) {rF : Singleton (dataFieldScope c)} {body : Term (α ◂▸ dataFieldScope c)}
    → TForcedBranch Γ qenv pars ixs u ret bs e
    → lookupBranch bs c ≡ Just (rF , body)
    → Σ[ ebody ∈ ETerm (α ◂▸ dataFieldScope c) ]
        (e ≡ substEBoxes rF ebody
         ∧ TErases (branchCtx Γ (sigCons sig d c) pars) (extendQtyEnvR rF Q0 qenv)
                   body (branchReturnType Γ c (sigCons sig d c) rF pars ret) ebody)
  lookupBranch-TForcedBranch c (TFBHere c' er abs _) eq with decNamesInR c' c | eq
  ... | True  ⟨ refl ⟩ | refl = _ , (refl , er)
  ... | False ⟨ _ ⟩    | eq'  with trans (sym eq') (allAbsurd-lookup-nothing abs c)
  ...   | ()
  lookupBranch-TForcedBranch c (TFBSkip c' _ fb) eq with decNamesInR c' c | eq
  ... | True  ⟨ refl ⟩ | ()
  ... | False ⟨ _ ⟩    | eq'  = lookupBranch-TForcedBranch c fb eq'

  @0 TDefErased-just :
      ∀ {f : NameIn defScope} {m : Maybe (ETerm mempty)} {body : Term mempty}
    → TDefErased f m → getDefQty sig f ≡ QOmega → getBody sig f ≡ Just body
    → Σ[ eb ∈ ETerm mempty ] (m ≡ Just eb ∧ TErases CtxEmpty QEEmpty body (getType sig f) eb)
  TDefErased-just (TDEFun _ _ eqD er) _ eqB with just-inj (trans (sym (cong defBody eqD)) eqB)
  ... | refl = _ , (refl , er)
  TDefErased-just (TDEFun0 _ eq0 _) eqΩ _ = ⊥-elim (q0-neq-qomega (trans (sym eq0) eqΩ))
  TDefErased-just (TDEAxiom _ eqD) _ eqB with trans (sym (cong defBody eqD)) eqB
  ... | ()

  @0 TDefErased-nothing :
      ∀ {f : NameIn defScope} {m : Maybe (ETerm mempty)}
    → TDefErased f m → getDefQty sig f ≡ QOmega → getBody sig f ≡ Nothing → m ≡ Nothing
  TDefErased-nothing (TDEFun _ _ eqD _) _ eqN with trans (sym (cong defBody eqD)) eqN
  ... | ()
  TDefErased-nothing (TDEFun0 _ eq0 _) eqΩ _ = ⊥-elim (q0-neq-qomega (trans (sym eq0) eqΩ))
  TDefErased-nothing (TDEAxiom _ _) _ _ = refl

  @0 TErasesTermS-cast-tel :
      (CI : ConvInvHyp) {Γ : Context mempty} {qenv : QtyEnv mempty}
      {d : NameData} {c : NameDataCon d}
      {pars₁ pars₂ : TermS mempty (dataParScope d)}
      {args : TermS mempty (dataFieldScope c)} {eargs : List (ETerm mempty)}
    → (∀ {c' : NameDataCon d} {as : TermS mempty (dataFieldScope c')}
       → CtxEmpty ⊢ˢ as ∶ instConIndTel (sigCons sig d c') pars₁
       → CtxEmpty ⊢ˢ as ∶ instConIndTel (sigCons sig d c') pars₂)
    → TErasesTermS CtxEmpty QEEmpty args (instConIndTel (sigCons sig d c) pars₁) eargs
    → CtxEmpty ⊢ˢ args ∶ instConIndTel (sigCons sig d c) pars₂
  TErasesTermS-cast-tel _ cast ers = cast (TErasesTermS-to-TyTermS ers)

  @0 mkTEBoxProp : ∀ {Γ : Context α} {qenv : QtyEnv α} {u : Term α} {ty : Type α}
                 → Γ ⊢ u ∶ ty → isPropSort (typeSort ty) ≡ True → TErases Γ qenv u ty EBox
  mkTEBoxProp {ty = El _ _} tu hp = TEBoxProp tu hp

  @0 propProjOk-extract : ∀ {rs fs : Sort mempty} → propProjOk rs fs ≡ True → isPropSort rs ≡ True → isPropSort fs ≡ True
  propProjOk-extract {rs = rs} eq hp with isPropSort rs | hp
  ... | True | refl = eq

  -- | Theorem 4.1 (FULL Type-Indexed Big-Step Erasure Simulation `TErases-sim`!):
  --   Unifies ALL 4 erasure mechanisms (`Prop` + `Type` + `Level` + `@0`) with ZERO `IsQOmegaFn`!
  @0 TErases-sim :
      (wfDefs : (f : NameIn defScope) → WfDef f)
      (M : CoreMetaHyp)
      {esig : ESignature}
    → ((f : NameIn defScope) → TDefErased f (esig f))
    → ∀ {u v : Term mempty} {a : Type mempty} {e : ETerm mempty}
    → EvalC u v
    → TErases CtxEmpty QEEmpty u a e
    → Σ[ vₑ ∈ ETerm mempty ] (EvalE esig e vₑ ∧ TErases CtxEmpty QEEmpty v a vₑ)
  -- 1. Boxed erasure rules (`Prop` + `Type` + `Level`) — ALL handled in 1 line each via `EvalC-SR`!
  TErases-sim wf M _ ev (TEBoxProp tu hp)  = EBox , (EvBox , TEBoxProp (EvalC-SR wf M ev tu) hp)
  TErases-sim wf M _ ev (TEBoxType tu rta) = EBox , (EvBox , TEBoxType (EvalC-SR wf M ev tu) rta)
  TErases-sim wf M _ ev (TEBoxLevel tu rta) = EBox , (EvBox , TEBoxLevel (EvalC-SR wf M ev tu) rta)
  -- 2. Type conversion rule:
  TErases-sim wf M hEr ev (TEConv er cv) =
    let (vₑ , evE , erv) = TErases-sim wf M hEr ev er
    in vₑ , (evE , TEConv erv cv)
  -- 3. Closed values:
  TErases-sim _ _ _ EvCLam     (TELam er)       = _ , (EvLam    , TELam er)
  TErases-sim _ _ _ EvCDataCon (TEDataCon d c ers) = _ , (EvCon    , TEDataCon d c ers)
  TErases-sim _ _ _ EvCRecCon  (TERecCon rn ers)   = _ , (EvRecCon , TERecCon rn ers)
  TErases-sim _ _ _ EvCLit     (TELit lit)      = _ , (EvLit    , TELit lit)
  -- 4. Top-level definitions:
  TErases-sim wf M hEr (EvCDefSome {f = f} eqB ev) (TEDef _ eqΩ) =
    let (eb , eqE , erB) = TDefErased-just (hEr f) eqΩ eqB
        (vₑ , evE , erv) = TErases-sim wf M hEr ev erB
    in vₑ , (EvDefSome eqE evE , erv)
  TErases-sim _ _ hEr (EvCDefNone {f = f} eqN) (TEDef _ eqΩ) =
    EDef f , (EvDefNone (TDefErased-nothing (hEr f) eqΩ eqN) , TEDef f eqΩ)
  -- 5. Annotations:
  TErases-sim wf M hEr (EvCAnn ev) (TEAnn _ _ er) = TErases-sim wf M hEr ev er
  -- 6. Local `let` (`QOmega` & `Q0`):
  TErases-sim wf M hEr (EvCLet {y = y} {u = u} {body = body} ev) (TELet {a = a} {b = b} {eu = eu} {ev = evBody} eru erv) =
    let CS  = convSubst M
        OUS = openUnifSubst M
        eru' : TErases CtxEmpty QEEmpty (substTerm SNil u) (substType SNil a) eu
        eru' = transport₂ (λ t ty → TErases CtxEmpty QEEmpty t ty eu) (sym (substTerm-SNil-id u)) (sym (substType-SNil-id a)) eru
        ts   = tSubstRel-cons-let-Ω CS OUS {x = y} (tSubstRel-empty {eσ = ESWk subRefl}) eru'
        erSub = TErases-subst CS OUS ts erv
        erSub' : TErases CtxEmpty QEEmpty (substTerm (SNil ▹ y ↦ u) body) (substTop (singScope CtxEmpty) u b) (substETop eu evBody)
        erSub' = transport₂ (λ t ty → TErases CtxEmpty QEEmpty t ty (substETop eu evBody))
                            (cong (λ w → substTerm (SNil ▹ y ↦ w) body) (substTerm-SNil-id u))
                            (cong (λ w → substType (SNil ▹ y ↦ w) b) (substTerm-SNil-id u))
                            erSub
        (vₑ , evE , erRes) = TErases-sim wf M hEr ev erSub'
    in vₑ , (EvLet evE , erRes)
  TErases-sim wf M hEr (EvCLet {y = y} {u = u} {body = body} ev) (TELet0 {a = a} {b = b} {ev = evBody} tu erv) =
    let CS  = convSubst M
        OUS = openUnifSubst M
        tu' : CtxEmpty ⊢ substTerm SNil u ∶ substType SNil a
        tu' = transport₂ (λ t ty → CtxEmpty ⊢ t ∶ ty) (sym (substTerm-SNil-id u)) (sym (substType-SNil-id a)) tu
        ts   = tSubstRel-cons-let-0 CS OUS {x = y} {eu = EBox} (tSubstRel-empty {eσ = ESWk subRefl}) tu'
        erSub = TErases-subst CS OUS ts erv
        erSub' : TErases CtxEmpty QEEmpty (substTerm (SNil ▹ y ↦ u) body) (substTop (singScope CtxEmpty) u b) (substETop EBox evBody)
        erSub' = transport₂ (λ t ty → TErases CtxEmpty QEEmpty t ty (substETop EBox evBody))
                            (cong (λ w → substTerm (SNil ▹ y ↦ w) body) (substTerm-SNil-id u))
                            (cong (λ w → substType (SNil ▹ y ↦ w) b) (substTerm-SNil-id u))
                            erSub
        (vₑ , evE , erRes) = TErases-sim wf M hEr ev erSub'
    in vₑ , (EvLet evE , erRes)
  -- 7. Relevant function application (`TEApp`, ZERO `IsQOmegaFn`!):
  TErases-sim wf M hEr (EvCAppBeta {y = y} {a = arg} {b = body} evU evB) erApp@(TEApp {x = x} {k = k} {a = dom} {b = cod} {ev = earg} eru erv)
    with TErases-sim wf M hEr evU eru
  ... | (uₑ , evEu , erLam) with inv-TErases-TLam (convInv M) erLam
  ...   | Left (refl , hpPi) =
          let hpCod : isPropSort (typeSort (substTop (singScope CtxEmpty) arg cod)) ≡ True
              hpCod = trans (cong isPropSort (sym (subst-typeSort (SNil ▹ x ↦ arg) cod)))
                            (trans (substSort-preserves-prop (SNil ▹ x ↦ arg) (typeSort cod))
                                   (piSort-isProp-inv-from-app hpPi))
              tv = EvalC-SR wf M (EvCAppBeta evU evB) (TErases-to-TyTerm erApp)
          in EBox , (EvAppBox evEu , mkTEBoxProp tv hpCod)
          where
            @0 piSort-isProp-inv-from-app : isPropSort k ≡ True → isPropSort (typeSort cod) ≡ True
            piSort-isProp-inv-from-app hpK =
              let (_ , dom0 , cod0 , _ , cv0) = inv-TyLam (convInv M) (EvalC-SR wf M evU (TErases-to-TyTerm eru))
                  (_ , _ , cvCod0) = proved-ci-pi-inj M cv0
                  hp0 : isPropSort (piSort (typeSort dom0) (typeSort cod0)) ≡ True
                  hp0 = trans (ConvType-preserves-prop cv0) hpK
                  hpCod0 = piSort-isProp-inv (typeSort dom0) (typeSort cod0) hp0
                  eqSub0 : isPropSort (typeSort (substType (SNil ▹ y ↦ arg) cod0)) ≡ True
                  eqSub0 = trans (cong isPropSort (sym (subst-typeSort (SNil ▹ y ↦ arg) cod0)))
                                 (trans (substSort-preserves-prop (SNil ▹ y ↦ arg) (typeSort cod0)) hpCod0)
                  eqSub1 : isPropSort (typeSort (substType (SNil ▹ x ↦ arg) cod)) ≡ True
                  eqSub1 = trans (sym (ConvType-preserves-prop (cvCod0 (TErases-to-TyTerm erv)))) eqSub0
              in trans (sym (substSort-preserves-prop (SNil ▹ x ↦ arg) (typeSort cod)))
                       (trans (cong isPropSort (subst-typeSort (SNil ▹ x ↦ arg) cod)) eqSub1)
  ...   | Right (q' , dom' , cod' , ebody , refl , erBody , cvPi) =
          let CS  = convSubst M
              CI  = convInv M
              OUS = openUnifSubst M
              (_ , cvDom , cvCodFn) = proved-ci-pi-inj M cvPi
              erArg' : TErases CtxEmpty QEEmpty arg (substType SNil dom') earg
              erArg' = transport (λ ty → TErases CtxEmpty QEEmpty arg ty earg) (sym (substType-SNil-id dom')) (TEConv erv cvDom)
              ts = mkConsSubst q' erArg'
              erSub = TEConv (TErases-subst CS OUS ts erBody) (cvCodFn (TErases-to-TyTerm erv))
              (vₑ , evE , erRes) = TErases-sim wf M hEr evB erSub
          in vₑ , (EvAppBeta evEu evE , erRes)
          where
            @0 mkConsSubst : ∀ {dom''} (q'' : Qty) → TErases CtxEmpty QEEmpty arg (substType SNil dom'') earg
                           → TSubstRel (CtxEmpty , y ∶ dom'') CtxEmpty (QEExtend q'' QEEmpty) QEEmpty (SNil ▹ y ↦ arg) (ESCons {x = y} (ESWk subRefl) earg)
            mkConsSubst QOmega erA = tSubstRel-cons-extend-Ω (convSubst M) (openUnifSubst M) {x = y} (tSubstRel-empty {eσ = ESWk subRefl}) erA
            mkConsSubst Q0     erA = tSubstRel-cons-extend-0 (convSubst M) (openUnifSubst M) {x = y} {eu = earg} (tSubstRel-empty {eσ = ESWk subRefl}) (TErases-to-TyTerm erA)
  -- 8. `@0` Erased function application (`TEApp0` — `q' ≡ Q0` forced directly by `ci-pi-inj`, ZERO `IsQOmegaFn`!):
  TErases-sim wf M hEr (EvCAppBeta {y = y} {a = arg} {b = body} evU evB) erApp@(TEApp0 {x = x} {k = k} {a = dom} {b = cod} eru targ)
    with TErases-sim wf M hEr evU eru
  ... | (uₑ , evEu , erLam) with inv-TErases-TLam (convInv M) erLam
  ...   | Left (refl , hpPi) =
          let hpCod : isPropSort (typeSort (substTop (singScope CtxEmpty) arg cod)) ≡ True
              hpCod = trans (cong isPropSort (sym (subst-typeSort (SNil ▹ x ↦ arg) cod)))
                            (trans (substSort-preserves-prop (SNil ▹ x ↦ arg) (typeSort cod))
                                   (piSort-isProp-inv-from-app0 hpPi))
              tv = EvalC-SR wf M (EvCAppBeta evU evB) (TErases-to-TyTerm erApp)
          in EBox , (EvAppBox evEu , mkTEBoxProp tv hpCod)
          where
            @0 piSort-isProp-inv-from-app0 : isPropSort k ≡ True → isPropSort (typeSort cod) ≡ True
            piSort-isProp-inv-from-app0 hpK =
              let (_ , dom0 , cod0 , _ , cv0) = inv-TyLam (convInv M) (EvalC-SR wf M evU (TErases-to-TyTerm eru))
                  (_ , _ , cvCod0) = proved-ci-pi-inj M cv0
                  hp0 = trans (ConvType-preserves-prop cv0) hpK
                  hpCod0 = piSort-isProp-inv (typeSort dom0) (typeSort cod0) hp0
                  eqSub0 = trans (cong isPropSort (sym (subst-typeSort (SNil ▹ y ↦ arg) cod0)))
                                 (trans (substSort-preserves-prop (SNil ▹ y ↦ arg) (typeSort cod0)) hpCod0)
                  eqSub1 = trans (sym (ConvType-preserves-prop (cvCod0 targ))) eqSub0
              in trans (sym (substSort-preserves-prop (SNil ▹ x ↦ arg) (typeSort cod)))
                       (trans (cong isPropSort (subst-typeSort (SNil ▹ x ↦ arg) cod)) eqSub1)
  ...   | Right (q' , dom' , cod' , ebody , refl , erBody , cvPi) =
          let CS  = convSubst M
              CI  = convInv M
              OUS = openUnifSubst M
              (eqQ , cvDom , cvCodFn) = proved-ci-pi-inj M cvPi
              erBody0 : TErases (CtxEmpty , y ∶ dom') (QEExtend Q0 QEEmpty) body cod' ebody
              erBody0 = transport (λ q → TErases (CtxEmpty , y ∶ dom') (QEExtend q QEEmpty) body cod' ebody) eqQ erBody
              targ' : CtxEmpty ⊢ arg ∶ substType SNil dom'
              targ' = transport (λ ty → CtxEmpty ⊢ arg ∶ ty) (sym (substType-SNil-id dom')) (TyConv targ cvDom)
              ts = tSubstRel-cons-extend-0 CS OUS {x = y} {eu = EBox} (tSubstRel-empty {eσ = ESWk subRefl}) targ'
              erSub = TEConv (TErases-subst CS OUS ts erBody0) (cvCodFn targ)
              (vₑ , evE , erRes) = TErases-sim wf M hEr evB erSub
          in vₑ , (EvAppBeta evEu evE , erRes)
  -- 9. Record projection (`TEProj`, handles both `Prop`-records via `propProjOk` and relevant records!):
  TErases-sim wf M hEr (EvCProjRec {rn = rn} {args = args} {f = f} evU evF) erPr@(TEProj _ rfields eqΩ pp eru)
    with TErases-sim wf M hEr evU eru
  ... | (uₑ , evEu , erRec) with inv-TErases-TRecCon (convInv M) erRec
  ...   | Left (refl , hpRec) =
          let hpPty = propProjOk-extract pp hpRec
              tv = EvalC-SR wf M (EvCProjRec evU evF) (TErases-to-TyTerm erPr)
          in EBox , (EvProjBox evEu , mkTEBoxProp tv hpPty)
  ...   | Right (pars' , eargs , refl , ers , cvRec) =
          let CI = convInv M
              eqQty' : telQtyAt (instRecConArgTel (sigRecs sig rn) pars') f ≡ QOmega
              eqQty' = trans (telQtyAt-subst (extSubst SNil pars') (recConArgTel (sigRecs sig rn)) f) eqΩ
              (efld , lk , erFld) = TErasesTermS-lookup ers f eqQty'
              cvFld = ci-rec-proj CI cvRec rfields args f evU (TErasesTermS-to-TyTermS ers)
              (vₑ , evE , erRes) = TErases-sim wf M hEr evF (TEConv erFld cvFld)
          in vₑ , (EvProjRec evEu lk evE , erRes)
  -- 10. Pattern matching (`TECase`, `TECaseEmpty`, `TECaseForced`):
  TErases-sim wf M {esig = esig} hEr {v = v} (EvCCaseBranch {y = y} {d = d} {u = scrut} {c = c} {args = args} {rF = ._ ⟨ refl ⟩} evU lb evB)
              erCs@(TECase _ {pars = pars} {ixs = ixs} {bs = bs} {ret = ret} {eu = eu} {ebs = ebs} pe tm eru erbs)
    with TErases-sim wf M hEr evU eru
  ... | (uₑ , evEu , erCon) with inv-TErases-TDataCon (convInv M) erCon
  ...   | Left (refl , hpData) = goProp (isPropSort (typeSort ret)) refl hpData evEu
          where
            @0 goProp : (b : Bool) → isPropSort (typeSort ret) ≡ b
                      → isPropSort (instDataSort (sigData sig d) pars) ≡ True
                      → EvalE esig eu EBox
                      → Σ[ vₑ ∈ ETerm [] ] (EvalE esig (ECase d eu ebs) vₑ ∧ TErases CtxEmpty QEEmpty v (caseReturnType CtxEmpty scrut ixs ret) vₑ)
            goProp True eqRet _ evEu' =
              let hpCase : isPropSort (typeSort (caseReturnType CtxEmpty scrut ixs ret)) ≡ True
                  hpCase = trans (cong isPropSort (sym (subst-typeSort (extSubst SNil ixs ▹ y ↦ scrut) ret)))
                                 (trans (substSort-preserves-prop (extSubst SNil ixs ▹ y ↦ scrut) (typeSort ret)) eqRet)
                  tv = EvalC-SR wf M (EvCCaseBranch evU lb evB) (TErases-to-TyTerm erCs)
              in EBox , (EvCaseBox evEu' , mkTEBoxProp tv hpCase)
            goProp False eqRet hpData' _ =
              ⊥-elim (just-neq-nothing (trans (sym lb) (propElimOk-prop-to-set-absurd {bs = bs} pe hpData' eqRet c)))
              where
                @0 just-neq-nothing : ∀ {A : Set} {z : A} → Just z ≡ Nothing → ⊥
                just-neq-nothing ()
  ...   | Right (pars' , eargs , refl , ers , cvData) =
          let CS  = convSubst M
              CI  = convInv M
              OUS = openUnifSubst M
              (telEq , cvBr , cvScr) = case-transport CI {y = y} c {ps = pars'} {qs = pars} ret cvData
                                         (TErasesTermS-to-TyTermS ers) tm (TErases-to-TyTerm eru) evU
              (ebody , lbE , erBody) = lookupBranch-TErasesBrs c erbs lb
              (eσ' , exE , tsBr) = buildBranchSubst pars' pars ers telEq
              erSub = TErases-subst CS OUS tsBr erBody
              (vₑ , evE , erRes) = TErases-sim wf M hEr evB (TEConv erSub (ci-convType-trans CI cvBr cvScr))
          in vₑ , (EvCaseBranch evEu lbE exE evE , erRes)
          where
            @0 castTErasesTermS : ∀ {Γ : Context []} {qenv : QtyEnv []} {us : TermS [] rβ} {t₁ t₂ : Telescope [] rβ} {es : List (ETerm [])}
                                → ConvTelEq Γ us t₁ t₂ → TErasesTermS Γ qenv us t₁ es → TErasesTermS Γ qenv us t₂ es
            castTErasesTermS CTENil            TENil            = TENil
            castTErasesTermS (CTECons cv rest) (TECons er ers')  = TECons (TEConv er cv) (castTErasesTermS rest ers')
            castTErasesTermS (CTECons cv rest) (TECons0 tu ers') = TECons0 (TyConv tu cv) (castTErasesTermS rest ers')

            @0 buildBranchSubst :
                ∀ (pars'' pars0 : TermS [] (dataParScope d)) {eargs' : List (ETerm [])}
              → TErasesTermS CtxEmpty QEEmpty args (instConIndTel (sigCons sig d c) pars'') eargs'
              → ConvTelEq CtxEmpty args (instConIndTel (sigCons sig d c) pars'') (instConIndTel (sigCons sig d c) pars0)
              → Σ[ eσ' ∈ ESubst ([] ◂▸ dataFieldScope c) [] ]
                  (extESubstList (sing (dataFieldScope c)) ESNil eargs' ≡ Just eσ'
                   ∧ TSubstRel (branchCtx CtxEmpty (sigCons sig d c) pars0) CtxEmpty
                               (extendQtyEnvList (sing (dataFieldScope c)) (telQtys (conIndTel (sigCons sig d c))) QEEmpty) QEEmpty
                               (extSubst SNil args) eσ')
            buildBranchSubst pars'' pars0 {eargs' = eargs'} ers' telEq' =
              let con   = sigCons sig d c
                  rF    = sing (dataFieldScope c)
                  ersP  = castTErasesTermS telEq' ers'
                  ers0  : TErasesTermS CtxEmpty QEEmpty args (substTelescope SNil (instConIndTel con pars0)) eargs'
                  ers0  = transport (λ tel → TErasesTermS CtxEmpty QEEmpty args tel eargs')
                                    (sym (substTelescope-id-loc (singScope CtxEmpty) (instConIndTel con pars0))) ersP
                  (eσ' , exE , ts) = tSubstRel-extSubst-list (convSubst M) (openUnifSubst M) rF (tSubstRel-empty {eσ = ESNil}) ers0
                  eqQs : telQtys (instConIndTel con pars0) ≡ telQtys (conIndTel con)
                  eqQs = telQtys-subst (extSubst SNil pars0) (conIndTel con)
              in eσ' , (exE , transport (λ qs → TSubstRel (branchCtx CtxEmpty con pars0) CtxEmpty (extendQtyEnvList rF qs QEEmpty) QEEmpty (extSubst SNil args) eσ') eqQs ts)
  TErases-sim _ _ _ (EvCCaseBranch {c = c} _ lb _) (TECaseEmpty _ _ _ abs _ _) with trans (sym lb) (allAbsurd-lookup-nothing abs c)
  ... | ()
  TErases-sim wf M hEr (EvCCaseBranch {y = y} {d = d} {u = scrut} {c = c} {args = args} {rF = ._ ⟨ refl ⟩} evU lb evB)
              (TECaseForced _ {pars = pars} {ixs = ixs} {ret = ret} _ tm fb tscrut) =
    let CS  = convSubst M
        CI  = convInv M
        OUS = openUnifSubst M
        con = sigCons sig d c
        rF  = sing (dataFieldScope c)
        tcon = EvalC-SR wf M evU tscrut
        (pars' , targs' , cvData) = inv-TyDataCon CI tcon
        (telEq , cvBr , cvScr) = case-transport CI {y = y} c {ps = pars'} {qs = pars} ret cvData targs' tm tscrut evU
        targs : CtxEmpty ⊢ˢ args ∶ substTelescope SNil (instConIndTel con pars)
        targs = transport (λ tel → CtxEmpty ⊢ˢ args ∶ tel) (sym (substTelescope-id-loc (singScope CtxEmpty) (instConIndTel con pars))) (castTyTermS telEq targs')
        (ebody , eqE , erBody) = lookupBranch-TForcedBranch c fb lb
        ts = tSubstRel-extSubst-boxes CS OUS rF (tSubstRel-empty {eσ = ESWk subRefl}) targs
        erSub = TErases-subst CS OUS ts erBody
        (vₑ , evE , erRes) = TErases-sim wf M hEr evB (TEConv erSub (ci-convType-trans CI cvBr cvScr))
    in vₑ , (transport (λ t → EvalE _ t vₑ) (sym eqE) evE , erRes)

  -- | Corollary 4.2: Exact Literal Preservation across `Prop + Type + Level + @0` Erasure!
  @0 TErases-preserves-lit :
      (wfDefs : (f : NameIn defScope) → WfDef f)
      (M : CoreMetaHyp)
      {esig : ESignature}
    → ((f : NameIn defScope) → TDefErased f (esig f))
    → ∀ {u : Term mempty} {a : Type mempty} {e : ETerm mempty} {lit : Literal}
    → TErases CtxEmpty QEEmpty u a e
    → EvalC u (TLit lit)
    → EvalE esig e (ELit lit)
  TErases-preserves-lit wf M hEr er ev with TErases-sim wf M hEr ev er
  ... | (vₑ , evE , erv) = transport (EvalE _ _) (inv-TErases-TLit (convInv M) erv) evE

  -- | Corollary 4.3: Exact Nullary-Constructor Preservation for ANY non-`Prop` Datatype!
  @0 TErases-preserves-nullary :
      (wfDefs : (f : NameIn defScope) → WfDef f)
      (M : CoreMetaHyp)
      {esig : ESignature}
    → ((f : NameIn defScope) → TDefErased f (esig f))
    → ∀ {d : NameData} (c : NameDataCon d) {args : TermS mempty (dataFieldScope c)}
    → isPropSort (dataSort (sigData sig d)) ≡ False
    → dataFieldScope c ≡ mempty
    → ∀ {u : Term mempty} {a : Type mempty} {e : ETerm mempty}
    → TErases CtxEmpty QEEmpty u a e
    → EvalC u (TDataCon {d = d} c args)
    → EvalE esig e (ECon d c [])
  TErases-preserves-nullary wf M hEr {d = d} c hnp nullary er ev with TErases-sim wf M hEr ev er
  ... | (vₑ , evE , erv) with inv-TErases-TDataCon (convInv M) erv
  ...   | Left (_ , hp) = ⊥-elim (TyDataCon-nonprop-not-prop hnp (TErases-to-TyTerm erv) hp)
  ...   | Right (_ , eargs , eqE , ers , _) =
    transport (EvalE _ _) (trans eqE (cong (ECon d c) (nullary-ers-nil nullary ers))) evE
    where
      @0 nullary-ers-nil : ∀ {rF : RScope Name} {us : TermS [] rF} {tel : Telescope [] rF} {es : List (ETerm [])}
                         → rF ≡ [] → TErasesTermS CtxEmpty QEEmpty us tel es → es ≡ []
      nullary-ers-nil _ TENil = refl
      nullary-ers-nil () (TECons _ _)
      nullary-ers-nil () (TECons0 _ _)

