open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Syntax.Erased
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing

-- | Formal Trusted Theory Base (TTB) Erasure & `@0` Quantity Soundness Rules (`Γ ; qenv ⊢ u ⇝ₑ e`),
--   combining MetaRocq's `PCUICErasure` with Agda's QTT (`--erasure`) `@0` runtime quantity discipline.
--
--   A term `u` erases to `EBox` (`□`) whenever:
--     1. `u` inhabits a `Prop ℓ` or `Propωₙ` type (`ErBoxProp` — definitional proof irrelevance),
--     2. `u` is a type (`u : TSort l`, `ErBoxType`),
--     3. `u` is a universe level (`u : TLevel`, `ErBoxLevel`),
--     4. `u` is passed to an `@0`-quantified function (`ErApp0`), `@0` constructor/record field (`ErCons0`),
--        or `@0` local `let` binding (`ErLet0`), or
--     5. `u` is a top-level `@0` definition (`DEFun0`).
--
--   In runtime (`QOmega`) positions, every variable (`ErVar`), definition (`ErDef`), and record
--   projection (`ErProj`) MUST have quantity `QOmega`. Forced single-branch/empty splits on `@0`
--   scrutinees (`ErCaseForced`, `ErCaseEmpty`) bind unpacked fields at `Q0` and eliminate the dead
--   case split completely via `substEBoxes`.
module Agda.Core.Rules.Erasure
    {{@0 globals : Globals}}
    {{@0 sig     : Signature}}
  where

private open module @0 G = Globals globals

private variable
  @0 x      : Name
  @0 α      : Scope Name
  @0 rβ     : RScope Name
  @0 u v    : Term α
  @0 a b    : Type α
  @0 s      : Sort α
  @0 d      : NameData
  @0 c      : NameDataCon d
  @0 cs     : RScope (NameDataCon d)

---------------------------------------------------------------------------------------------------
                               {- Scoped Runtime Quantity Environment -}
---------------------------------------------------------------------------------------------------

data QtyEnv : (@0 α : Scope Name) → Set where
  QEEmpty  : QtyEnv mempty
  QEExtend : Qty → QtyEnv α → QtyEnv (α ▸ x)
{-# COMPILE AGDA2HS QtyEnv #-}

opaque
  unfolding ScopeThings RScope

  lookupQtyEnv : QtyEnv α → NameIn α → Qty
  lookupQtyEnv (QEExtend q _)    (⟨ _ ⟩ (Zero ⟨ _ ⟩))        = q
  lookupQtyEnv (QEExtend _ rest) (⟨ y ⟩ (Suc k ⟨ IsSuc p ⟩)) = lookupQtyEnv rest (⟨ y ⟩ (k ⟨ p ⟩))
  lookupQtyEnv QEEmpty           (⟨ _ ⟩ (_ ⟨ () ⟩))
  {-# COMPILE AGDA2HS lookupQtyEnv #-}

  extendQtyEnvR : (r : Singleton rβ) → Qty → QtyEnv α → QtyEnv (α ◂▸ rβ)
  extendQtyEnvR (sing rβ) q env =
    caseRScope rβ
      (λ where {{refl}} → env)
      (λ y ys → λ where
        {{refl}} → extendQtyEnvR (sing ys) q (QEExtend {x = y} q env))
  {-# COMPILE AGDA2HS extendQtyEnvR #-}

  extendQtyEnvList : (r : Singleton rβ) → List Qty → QtyEnv α → QtyEnv (α ◂▸ rβ)
  extendQtyEnvList (sing rβ) qs env =
    caseRScope rβ
      (λ where {{refl}} → env)
      (λ y ys → λ where
        {{refl}} → case qs of λ where
          []        → extendQtyEnvList (sing ys) [] (QEExtend {x = y} QOmega env)
          (q ∷ qs') → extendQtyEnvList (sing ys) qs' (QEExtend {x = y} q env))
  {-# COMPILE AGDA2HS extendQtyEnvList #-}

---------------------------------------------------------------------------------------------------
                             {- Formal TTB Erasure & QTT Rules -}
---------------------------------------------------------------------------------------------------

data AllAbsurdBranches (@0 d : NameData) : {@0 α : Scope Name} {@0 cs : RScope (NameDataCon d)} → @0 Branches α d cs → Set where
  AAbsNil  : ∀ {@0 α} → AllAbsurdBranches d {α = α} BsNil
  AAbsCons : ∀ {@0 α} {@0 c : NameDataCon d} {@0 cs : RScope (NameDataCon d)}
               {@0 rF : Singleton (dataFieldScope c)} {@0 bs : Branches α d cs}
           → AllAbsurdBranches d bs
           → AllAbsurdBranches d (BsCons (BAbsurd (sing c) rF) bs)

data Erases         (@0 Γ : Context α) (@0 qenv : QtyEnv α) : @0 Term α → @0 ETerm α → Set
data ErasesTermS    (@0 Γ : Context α) (@0 qenv : QtyEnv α) : {@0 rβ : RScope Name} → @0 List Qty → @0 TermS α rβ → @0 List (ETerm α) → Set
data ErasesBranch   (@0 Γ : Context α) (@0 qenv : QtyEnv α) {@0 d : NameData} (@0 dt : Datatype d) (@0 ps : TermS α (dataParScope d))
                    : {@0 c : NameDataCon d} → @0 Branch α c → @0 EBranch α c → Set
data ErasesBranches (@0 Γ : Context α) (@0 qenv : QtyEnv α) {@0 d : NameData} (@0 dt : Datatype d) (@0 ps : TermS α (dataParScope d))
                    : {@0 cs : RScope (NameDataCon d)} → @0 Branches α d cs → @0 EBranches α d cs → Set
data ForcedBranchErased (@0 Γ : Context α) (@0 qenv : QtyEnv α) {@0 d : NameData} (@0 dt : Datatype d) (@0 ps : TermS α (dataParScope d))
                    : {@0 cs : RScope (NameDataCon d)} → @0 Branches α d cs → @0 ETerm α → Set

data Erases {α} Γ qenv where
  -- 1. Proof erasure: any term of a `Prop ℓ` or `Propωₙ` type erases to `□`!
  ErBoxProp :
      {@0 s : Sort α} {@0 ta : Term α}
    → Γ ⊢ u ∶ El s ta
    → @0 isPropSort s ≡ True
    -------------------------
    → Erases Γ qenv u EBox

  -- 2. Type erasure: any term whose type reduces to a universe `TSort l` erases to `□`!
  ErBoxType :
      {@0 s : Sort α} {@0 ta : Term α} {@0 l : Sort α}
    → Γ ⊢ u ∶ El s ta
    → @0 ReducesTo Γ ta (TSort l)
    ------------------------------
    → Erases Γ qenv u EBox

  -- 3. Universe-level erasure: any term whose type reduces to `TLevel` erases to `□`!
  ErBoxLevel :
      {@0 s : Sort α} {@0 ta : Term α}
    → Γ ⊢ u ∶ El s ta
    → @0 ReducesTo Γ ta TLevel
    ---------------------------
    → Erases Γ qenv u EBox

  -- 4. Runtime variable/definition use (MUST have quantity `QOmega`!)
  ErVar :
      (y : NameIn α)
    → @0 lookupQtyEnv qenv y ≡ QOmega
    ---------------------------------
    → Erases Γ qenv (TVar y) (EVar y)

  ErDef :
      (f : NameIn defScope)
    → @0 getDefQty sig f ≡ QOmega
    ---------------------------------
    → Erases Γ qenv (TDef f) (EDef f)

  -- 5. Constructor & record-constructor erasure (respects per-field `@0` quantities!)
  ErDataCon :
      (d : NameData) (c : NameDataCon d)
      (let con = sigCons sig d c)
      {@0 us : TermS α (dataFieldScope c)}
      {@0 es : List (ETerm α)}
    → ErasesTermS Γ qenv (telQtys (conIndTel con)) us es
    -----------------------------------------------------
    → Erases Γ qenv (TDataCon {d = d} c us) (ECon d c es)

  ErRecCon :
      (rn : NameRec)
      (let rt = sigRecs sig rn)
      {@0 us : TermS α (recFieldScope rn)}
      {@0 es : List (ETerm α)}
    → ErasesTermS Γ qenv (telQtys (recConArgTel rt)) us es
    -------------------------------------------------------
    → Erases Γ qenv (TRecCon rn us) (ERecCon rn es)

  -- 6. Lambda abstraction (extends `qenv` with parameter quantity `q`)
  ErLam :
      (q : Qty)
      {@0 dom : Type α}
      {@0 body : Term (α ▸ x)}
      {@0 ebody : ETerm (α ▸ x)}
    → Erases (Γ , x ∶ dom) (QEExtend q qenv) body ebody
    ----------------------------------------------------
    → Erases Γ qenv (TLam x body) (ELam x ebody)

  -- 7. Function application (relevant `ErApp` vs `@0`-erased argument `ErApp0`)
  ErApp :
      {@0 eu ev : ETerm α}
    → Erases Γ qenv u eu
    → Erases Γ qenv v ev
    -----------------------------------------
    → Erases Γ qenv (TApp u v) (EApp eu ev)

  ErApp0 :
      {@0 s : Sort α} {@0 ta : Term α} {@0 dom : Type α} {@0 cod : Type (α ▸ x)}
      {@0 eu : ETerm α}
    → Γ ⊢ u ∶ El s ta
    → @0 ReducesTo Γ ta (TPi Q0 x dom cod)
    → Erases Γ qenv u eu
    -------------------------------------------
    → Erases Γ qenv (TApp u v) (EApp eu EBox)

  -- 8. Record projection (target field MUST have quantity `QOmega`!)
  ErProj :
      {rn : NameRec} (f : NameProj rn)
      (let rt = sigRecs sig rn)
      {@0 eu : ETerm α}
    → @0 telQtyAt (recConArgTel rt) f ≡ QOmega
    → Erases Γ qenv u eu
    -----------------------------------------------------------------------
    → Erases Γ qenv (TProj {rn = rn} u f) (EProj rn eu (value (proj₂ f)))

  -- 9. Pattern matching: relevant scrutinee (`ErCase`), all-absurd empty case (`ErCaseEmpty`),
  --    and forced single-branch split on an `@0` scrutinee (`ErCaseForced`, eliminated at runtime!)
  ErCase :
      ∀ {@0 y}
      (d : NameData)
      (let dt = sigData sig d)
      {@0 r : Singleton (dataIxScope d)}
      {@0 ps : TermS α (dataParScope d)}
      {@0 bs : Branches α d (AllNameCon d)}
      {@0 m : Type (α ◂▸ dataIxScope d ▸ y)}
      {@0 eu : ETerm α}
      {@0 ebs : EBranches α d (AllNameCon d)}
    → Erases Γ qenv u eu
    → ErasesBranches Γ qenv dt ps bs ebs
    -----------------------------------------------------------
    → Erases Γ qenv (TCase {x = y} d r u bs m) (ECase d eu ebs)

  ErCaseEmpty :
      ∀ {@0 y}
      (d : NameData)
      {@0 r : Singleton (dataIxScope d)}
      {@0 bs : Branches α d (AllNameCon d)}
      {@0 m : Type (α ◂▸ dataIxScope d ▸ y)}
    → AllAbsurdBranches d bs
    --------------------------------------------------
    → Erases Γ qenv (TCase {x = y} d r u bs m) EBox

  ErCaseForced :
      ∀ {@0 y}
      (d : NameData)
      (let dt = sigData sig d)
      {@0 r : Singleton (dataIxScope d)}
      {@0 ps : TermS α (dataParScope d)}
      {@0 bs : Branches α d (AllNameCon d)}
      {@0 m : Type (α ◂▸ dataIxScope d ▸ y)}
      {@0 e : ETerm α}
    → ForcedBranchErased Γ qenv dt ps bs e
    --------------------------------------------------
    → Erases Γ qenv (TCase {x = y} d r u bs m) e

  ErLit :
      (lit : Literal)
    -----------------------------------
    → Erases Γ qenv (TLit lit) (ELit lit)

  -- 10. Local `let` binding (relevant `ErLet` vs erased `ErLet0`)
  ErLet :
      {@0 ty : Type α}
      {@0 body : Term (α ▸ x)}
      {@0 eu : ETerm α} {@0 ev : ETerm (α ▸ x)}
    → Erases Γ qenv u eu
    → Erases (CtxLet Γ x u ty) (QEExtend QOmega qenv) body ev
    ---------------------------------------------------------
    → Erases Γ qenv (TLet x u body) (ELet x eu ev)

  ErLet0 :
      {@0 ty : Type α}
      {@0 body : Term (α ▸ x)}
      {@0 ev : ETerm (α ▸ x)}
    → Erases (CtxLet Γ x u ty) (QEExtend Q0 qenv) body ev
    -------------------------------------------------------
    → Erases Γ qenv (TLet x u body) (ELet x EBox ev)

  ErAnn :
      {@0 eu : ETerm α}
    → Erases Γ qenv u eu
    ----------------------------
    → Erases Γ qenv (TAnn u a) eu

data ErasesTermS {α} Γ qenv where
  ErNil   : ErasesTermS Γ qenv [] TSNil []
  ErCons  :
      {@0 rβ : RScope Name} {@0 y : Name} {@0 qs : List Qty}
      {@0 u : Term α} {@0 us : TermS α rβ}
      {@0 e : ETerm α} {@0 es : List (ETerm α)}
    → Erases Γ qenv u e
    → ErasesTermS Γ qenv qs us es
    ------------------------------------------------------------------
    → ErasesTermS Γ qenv (QOmega ∷ qs) (TSCons {x = y} u us) (e ∷ es)
  ErCons0 :
      {@0 rβ : RScope Name} {@0 y : Name} {@0 qs : List Qty}
      {@0 u : Term α} {@0 us : TermS α rβ}
      {@0 es : List (ETerm α)}
    → ErasesTermS Γ qenv qs us es
    -------------------------------------------------------------------
    → ErasesTermS Γ qenv (Q0 ∷ qs) (TSCons {x = y} u us) (EBox ∷ es)

data ErasesBranch {α} Γ qenv {d} dt ps where
  ErBBranch :
      (c : NameDataCon d)
      (let con = sigCons sig d c)
      (rF : Singleton (dataFieldScope c))
      {@0 rhs : Term (α ◂▸ dataFieldScope c)}
      {@0 erhs : ETerm (α ◂▸ dataFieldScope c)}
    → Erases (branchCtx Γ con ps) (extendQtyEnvList rF (telQtys (conIndTel con)) qenv) rhs erhs
    --------------------------------------------------------------------------------------------
    → ErasesBranch Γ qenv dt ps (BBranch (sing c) rF rhs) (EBBranch (sing c) rF erhs)

  ErBAbsurd :
      (c : NameDataCon d)
      (rF : Singleton (dataFieldScope c))
    ----------------------------------------------------------------------
    → ErasesBranch Γ qenv dt ps (BAbsurd (sing c) rF) (EBAbsurd (sing c) rF)

data ErasesBranches {α} Γ qenv {d} dt ps where
  ErBsNil  : ErasesBranches Γ qenv dt ps BsNil EBsNil
  ErBsCons :
      {@0 c : NameDataCon d} {@0 cs : RScope (NameDataCon d)}
      {@0 b : Branch α c} {@0 bs : Branches α d cs}
      {@0 eb : EBranch α c} {@0 ebs : EBranches α d cs}
    → ErasesBranch Γ qenv dt ps b eb
    → ErasesBranches Γ qenv dt ps bs ebs
    ---------------------------------------------------------------
    → ErasesBranches Γ qenv dt ps (BsCons b bs) (EBsCons eb ebs)

data ForcedBranchErased {α} Γ qenv {d} dt ps where
  FBHere :
      (c : NameDataCon d)
      (let con = sigCons sig d c)
      (rF : Singleton (dataFieldScope c))
      {@0 rhs : Term (α ◂▸ dataFieldScope c)}
      {@0 erhs : ETerm (α ◂▸ dataFieldScope c)}
      {@0 cs : RScope (NameDataCon d)} {@0 bs : Branches α d cs}
    → Erases (branchCtx Γ con ps) (extendQtyEnvR rF Q0 qenv) rhs erhs
    → AllAbsurdBranches d bs
    --------------------------------------------------------------------------------------------
    → ForcedBranchErased Γ qenv dt ps (BsCons (BBranch (sing c) rF rhs) bs) (substEBoxes rF erhs)

  FBSkip :
      (c : NameDataCon d)
      (rF : Singleton (dataFieldScope c))
      {@0 cs : RScope (NameDataCon d)} {@0 bs : Branches α d cs}
      {@0 e : ETerm α}
    → ForcedBranchErased Γ qenv dt ps bs e
    ------------------------------------------------------------------------
    → ForcedBranchErased Γ qenv dt ps (BsCons (BAbsurd (sing c) rF) bs) e

-- | Erasure certificate for a top-level definition (`QOmega` FunctionDef, `@0` FunctionDef, or AxiomDef).
data DefErased : @0 NameIn defScope → @0 Maybe (ETerm mempty) → Set where
  DEFun :
      (f : NameIn defScope)
      (@0 body : Term mempty)
      (@0 ebody : ETerm mempty)
    → @0 getDefQty sig f ≡ QOmega
    → @0 getDefinition sig f ≡ FunctionDef body
    → Erases CtxEmpty QEEmpty body ebody
    ---------------------------------------------
    → DefErased f (Just ebody)

  DEFun0 :
      (f : NameIn defScope)
      (@0 body : Term mempty)
    → @0 getDefQty sig f ≡ Q0
    → @0 getDefinition sig f ≡ FunctionDef body
    ---------------------------------------------
    → DefErased f (Just EBox)

  DEAxiom :
      (f : NameIn defScope)
    → @0 getDefinition sig f ≡ AxiomDef
    -------------------------------------
    → DefErased f Nothing

{-# COMPILE AGDA2HS AllAbsurdBranches  #-}
{-# COMPILE AGDA2HS Erases             #-}
{-# COMPILE AGDA2HS ErasesTermS        #-}
{-# COMPILE AGDA2HS ErasesBranch       #-}
{-# COMPILE AGDA2HS ErasesBranches     #-}
{-# COMPILE AGDA2HS ForcedBranchErased #-}
{-# COMPILE AGDA2HS DefErased          #-}

---------------------------------------------------------------------------------------------------
                          {- Erased-signature helper constructors -}
---------------------------------------------------------------------------------------------------

erDataCon' : ∀ {@0 α} {@0 Γ : Context α} {@0 qenv : QtyEnv α}
           → (d : NameData) (c : NameDataCon d)
           → (@0 con : DataConstructor c) → @0 sigCons sig d c ≡ con
           → {@0 us : TermS α (dataFieldScope c)} {@0 es : List (ETerm α)}
           → ErasesTermS Γ qenv (telQtys (conIndTel con)) us es
           → Erases Γ qenv (TDataCon {d = d} c us) (ECon d c es)
erDataCon' d c con refl ers = ErDataCon d c ers
{-# COMPILE AGDA2HS erDataCon' #-}

erRecCon' : ∀ {@0 α} {@0 Γ : Context α} {@0 qenv : QtyEnv α}
          → (rn : NameRec)
          → (@0 rt : Record rn) → @0 sigRecs sig rn ≡ rt
          → {@0 us : TermS α (recFieldScope rn)} {@0 es : List (ETerm α)}
          → ErasesTermS Γ qenv (telQtys (recConArgTel rt)) us es
          → Erases Γ qenv (TRecCon rn us) (ERecCon rn es)
erRecCon' rn rt refl ers = ErRecCon rn ers
{-# COMPILE AGDA2HS erRecCon' #-}

erProj' : ∀ {@0 α} {@0 Γ : Context α} {@0 qenv : QtyEnv α}
        → {rn : NameRec} (f : NameProj rn)
        → (@0 rt : Record rn) → @0 sigRecs sig rn ≡ rt
        → {@0 u : Term α} {@0 eu : ETerm α}
        → @0 telQtyAt (recConArgTel rt) f ≡ QOmega
        → Erases Γ qenv u eu
        → Erases Γ qenv (TProj {rn = rn} u f) (EProj rn eu (value (proj₂ f)))
erProj' f rt refl pq eu = ErProj f pq eu
{-# COMPILE AGDA2HS erProj' #-}

erCase' : ∀ {@0 α y} {@0 Γ : Context α} {@0 qenv : QtyEnv α}
        → (d : NameData)
        → (@0 dt : Datatype d) → @0 sigData sig d ≡ dt
        → {@0 r : Singleton (dataIxScope d)}
        → {@0 ps : TermS α (dataParScope d)}
        → {@0 u : Term α}
        → {@0 bs : Branches α d (AllNameCon d)}
        → {@0 m : Type (α ◂▸ dataIxScope d ▸ y)}
        → {@0 eu : ETerm α}
        → {@0 ebs : EBranches α d (AllNameCon d)}
        → Erases Γ qenv u eu
        → ErasesBranches Γ qenv dt ps bs ebs
        → Erases Γ qenv (TCase {x = y} d r u bs m) (ECase d eu ebs)
erCase' d dt refl eu ebs = ErCase d eu ebs
{-# COMPILE AGDA2HS erCase' #-}

erCaseForced' : ∀ {@0 α y} {@0 Γ : Context α} {@0 qenv : QtyEnv α}
              → (d : NameData)
              → (@0 dt : Datatype d) → @0 sigData sig d ≡ dt
              → {@0 r : Singleton (dataIxScope d)}
              → {@0 ps : TermS α (dataParScope d)}
              → {@0 u : Term α}
              → {@0 bs : Branches α d (AllNameCon d)}
              → {@0 m : Type (α ◂▸ dataIxScope d ▸ y)}
              → {@0 e : ETerm α}
              → ForcedBranchErased Γ qenv dt ps bs e
              → Erases Γ qenv (TCase {x = y} d r u bs m) e
erCaseForced' d dt refl fb = ErCaseForced d fb
{-# COMPILE AGDA2HS erCaseForced' #-}

erBBranch' : ∀ {@0 α} {@0 Γ : Context α} {@0 qenv : QtyEnv α} {@0 d : NameData} {@0 dt : Datatype d}
           → {@0 ps : TermS α (dataParScope d)}
           → (c : NameDataCon d)
           → (@0 con : DataConstructor c) → @0 sigCons sig d c ≡ con
           → (rF : Singleton (dataFieldScope c))
           → {@0 rhs : Term (α ◂▸ dataFieldScope c)}
           → {@0 erhs : ETerm (α ◂▸ dataFieldScope c)}
           → Erases (branchCtx Γ con ps) (extendQtyEnvList rF (telQtys (conIndTel con)) qenv) rhs erhs
           → ErasesBranch Γ qenv dt ps (BBranch (sing c) rF rhs) (EBBranch (sing c) rF erhs)
erBBranch' c con refl rF erhs = ErBBranch c rF erhs
{-# COMPILE AGDA2HS erBBranch' #-}

fbHere' : ∀ {@0 α} {@0 Γ : Context α} {@0 qenv : QtyEnv α} {@0 d : NameData} {@0 dt : Datatype d}
        → {@0 ps : TermS α (dataParScope d)}
        → (c : NameDataCon d)
        → (@0 con : DataConstructor c) → @0 sigCons sig d c ≡ con
        → (rF : Singleton (dataFieldScope c))
        → {@0 rhs : Term (α ◂▸ dataFieldScope c)}
        → {@0 erhs : ETerm (α ◂▸ dataFieldScope c)}
        → {@0 cs : RScope (NameDataCon d)} {@0 bs : Branches α d cs}
        → Erases (branchCtx Γ con ps) (extendQtyEnvR rF Q0 qenv) rhs erhs
        → AllAbsurdBranches d bs
        → ForcedBranchErased Γ qenv dt ps (BsCons (BBranch (sing c) rF rhs) bs) (substEBoxes rF erhs)
fbHere' c con refl rF erhs aabs = FBHere c rF erhs aabs
{-# COMPILE AGDA2HS fbHere' #-}

deFun' : (f : NameIn defScope)
       → (@0 body : Term mempty)
       → (@0 ebody : ETerm mempty)
       → @0 getDefQty sig f ≡ QOmega
       → @0 getDefinition sig f ≡ FunctionDef body
       → Erases CtxEmpty QEEmpty body ebody
       → DefErased f (Just ebody)
deFun' f body ebody qeq eq er = DEFun f body ebody qeq eq er
{-# COMPILE AGDA2HS deFun' #-}

deFun0' : (f : NameIn defScope)
        → (@0 body : Term mempty)
        → @0 getDefQty sig f ≡ Q0
        → @0 getDefinition sig f ≡ FunctionDef body
        → DefErased f (Just EBox)
deFun0' f body qeq eq = DEFun0 f body qeq eq
{-# COMPILE AGDA2HS deFun0' #-}

deAxiom' : (f : NameIn defScope)
         → @0 getDefinition sig f ≡ AxiomDef
         → DefErased f Nothing
deAxiom' f eq = DEAxiom f eq
{-# COMPILE AGDA2HS deAxiom' #-}
