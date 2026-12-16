{-# OPTIONS --erasure #-}

-- | Declarative Parallel Reduction & Declarative Conversion for Agda Core.
--   ZERO postulates, ZERO `trustMe`, ZERO `{-# TERMINATING #-}`.
--
--   Separates the clean, substitution-friendly declarative specification of
--   reduction and conversion from the algorithmic WHNF-based `Rules/Conversion.agda`
--   (mirroring MetaRocq's separation between PCUIC conversion and SafeChecker).
--
--   1. `ParRed` / `ParRed*`: Untyped simultaneous parallel βδιζπ-reduction
--      (plus annotation erasure `TAnn` and local `CtxLet` unfolding).
--   2. `DConvTerm` / `DConvType` / `DConvSort` / `DConvTermS`: Clean
--      reflexive-symmetric-transitive closure of parallel reduction + type-directed
--      η-equality (`DCLamEta`, `DCRecEta`) + `Prop` irrelevance (`DCPropIrrel`) +
--      Max-Plus universe-level algebra (`DLevelLeq`).
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce using (lookupBranch)

module Agda.Core.Rules.DeclarativeConversion
  {{@0 globals : Globals}}
  {{@0 sig     : Signature}}
  where

private open module @0 G = Globals globals

private variable
  @0 x y z                    : Name
  @0 α β γ                    : Scope Name
  @0 rβ                       : RScope Name
  @0 s s' t t' u u' v v' w w' : Term α
  @0 k l sa sb                : Sort α
  @0 a a' b b' c c'           : Type α
  @0 us vs ws                 : TermS α rβ
  @0 Δ                        : Telescope α rβ
  @0 d                        : NameData
  @0 rn                       : NameRec
  @0 q                        : Qty

---------------------------------------------------------------------------------------------------
                     {- Part 1: Untyped Simultaneous Parallel Reduction -}
---------------------------------------------------------------------------------------------------

data ParRed         {@0 α : Scope Name} : @0 Term α → @0 Term α → Set
data ParRedS        {@0 α : Scope Name} : {@0 rβ : RScope Name} → @0 TermS α rβ → @0 TermS α rβ → Set
data ParRedSort     {@0 α : Scope Name} : @0 Sort α → @0 Sort α → Set
data ParRedType     {@0 α : Scope Name} : @0 Type α → @0 Type α → Set
data ParRedBranch   {@0 α : Scope Name} {@0 d : NameData} {@0 c : NameDataCon d}
                    : @0 Branch α c → @0 Branch α c → Set
data ParRedBranches {@0 α : Scope Name} {@0 d : NameData}
                    : {@0 cs : RScope (NameDataCon d)} → @0 Branches α d cs → @0 Branches α d cs → Set

infix 3 ParRed ParRedS ParRedSort ParRedType
syntax ParRed     u v = u ⇒ᵖ v
syntax ParRedS    u v = u ⇒ᵖˢ v
syntax ParRedSort k l = k ⇒ᵖˢᵒʳᵗ l
syntax ParRedType a b = a ⇒ᵖᵀ b

data ParRed {α} where
  -- Congruence / reflexivity constructors
  PRVar     : {p : x ∈ α} → TVar (⟨ x ⟩ p) ⇒ᵖ TVar (⟨ x ⟩ p)
  PRDef     : {f : NameIn defScope} → TDef f ⇒ᵖ TDef f
  PRData    : {d : NameData}
              {ps ps' : TermS α (dataParScope d)} {is is' : TermS α (dataIxScope d)}
            → ps ⇒ᵖˢ ps' → is ⇒ᵖˢ is'
            → TData d ps is ⇒ᵖ TData d ps' is'
  PRRec     : {rn : NameRec} {ps ps' : TermS α (recParScope rn)}
            → ps ⇒ᵖˢ ps'
            → TRec rn ps ⇒ᵖ TRec rn ps'
  PRDataCon : {d : NameData} {c : NameDataCon d} {args args' : TermS α (dataFieldScope c)}
            → args ⇒ᵖˢ args'
            → TDataCon {d = d} c args ⇒ᵖ TDataCon {d = d} c args'
  PRRecCon  : {rn : NameRec} {args args' : TermS α (recFieldScope rn)}
            → args ⇒ᵖˢ args'
            → TRecCon rn args ⇒ᵖ TRecCon rn args'
  PRLam     : {body body' : Term (α ▸ x)}
            → body ⇒ᵖ body'
            → TLam x body ⇒ᵖ TLam x body'
  PRApp     : u ⇒ᵖ u' → v ⇒ᵖ v' → TApp u v ⇒ᵖ TApp u' v'
  PRProj    : {rn : NameRec} {f : NameProj rn}
            → u ⇒ᵖ u' → TProj {rn = rn} u f ⇒ᵖ TProj {rn = rn} u' f
  PRCase    : {d : NameData} {r : Singleton (dataIxScope d)}
              {bs bs' : Branches α d (AllNameCon d)}
              {m m' : Type (α ◂▸ dataIxScope d ▸ x)}
            → u ⇒ᵖ u' → ParRedBranches bs bs' → m ⇒ᵖᵀ m'
            → TCase d r u bs m ⇒ᵖ TCase d r u' bs' m'
  PRPi      : {a a' : Type α} {b b' : Type (α ▸ x)}
            → a ⇒ᵖᵀ a' → b ⇒ᵖᵀ b'
            → TPi q x a b ⇒ᵖ TPi q x a' b'
  PRSort    : k ⇒ᵖˢᵒʳᵗ l → TSort k ⇒ᵖ TSort l
  PRLevel   : TLevel ⇒ᵖ TLevel
  PRLZero   : TLZero ⇒ᵖ TLZero
  PRLSuc    : u ⇒ᵖ u' → TLSuc u ⇒ᵖ TLSuc u'
  PRLMax    : u ⇒ᵖ u' → v ⇒ᵖ v' → TLMax u v ⇒ᵖ TLMax u' v'
  PRPrimTy  : {pt : PrimType} → TPrimTy pt ⇒ᵖ TPrimTy pt
  PRLit     : {lit : Literal} → TLit lit ⇒ᵖ TLit lit
  PRLet     : {u u' : Term α} {v v' : Term (α ▸ x)}
            → u ⇒ᵖ u' → v ⇒ᵖ v' → TLet x u v ⇒ᵖ TLet x u' v'
  PRAnn     : u ⇒ᵖ u' → a ⇒ᵖᵀ a' → TAnn u a ⇒ᵖ TAnn u' a'

  -- Computation rules (β, ζ, δ, ι, π, annotation drop)
  PRBeta    : {rα : Singleton α} {body body' : Term (α ▸ x)} {arg arg' : Term α}
            → body ⇒ᵖ body' → arg ⇒ᵖ arg'
            → TApp (TLam x body) arg ⇒ᵖ substTerm (idSubst rα ▹ x ↦ arg') body'
  PRZeta    : {rα : Singleton α} {u u' : Term α} {body body' : Term (α ▸ x)}
            → u ⇒ᵖ u' → body ⇒ᵖ body'
            → TLet x u body ⇒ᵖ substTerm (idSubst rα ▹ x ↦ u') body'
  PRDelta   : {f : NameIn defScope} {body : Term mempty}
            → @0 getBody sig f ≡ Just body
            → TDef f ⇒ᵖ weakenTerm subEmpty body
  PRCaseBeta : {rα : Singleton α} {d : NameData} {r : Singleton (dataIxScope d)}
               {c : NameDataCon d} {args args' : TermS α (dataFieldScope c)}
               {bs : Branches α d (AllNameCon d)} {m : Type (α ◂▸ dataIxScope d ▸ x)}
               {rc : Singleton (dataFieldScope c)}
               {bBody bBody' : Term (α ◂▸ dataFieldScope c)}
             → @0 lookupBranch bs c ≡ Just (rc , bBody)
             → args ⇒ᵖˢ args'
             → bBody ⇒ᵖ bBody'
             → TCase d r (TDataCon {d = d} c args) bs m
               ⇒ᵖ substTerm (extSubst (idSubst rα) args') bBody'
  PRProjBeta : {rn : NameRec} {args args' : TermS α (recFieldScope rn)} {f : NameProj rn}
             → args ⇒ᵖˢ args'
             → TProj (TRecCon rn args) f ⇒ᵖ lookupNameRinTermS args' f
  PRAnnDrop : u ⇒ᵖ u' → TAnn u a ⇒ᵖ u'

data ParRedS {α} where
  PRSNil  : ParRedS {α = α} {rβ = mempty} TSNil TSNil
  PRSCons : {@0 rβ : RScope Name} {u u' : Term α} {us us' : TermS α rβ}
          → u ⇒ᵖ u' → us ⇒ᵖˢ us'
          → TSCons {x = x} u us ⇒ᵖˢ TSCons {x = x} u' us'

data ParRedSort {α} where
  PRSTyp     : u ⇒ᵖ u' → STyp u ⇒ᵖˢᵒʳᵗ STyp u'
  PRSProp    : u ⇒ᵖ u' → SProp u ⇒ᵖˢᵒʳᵗ SProp u'
  PRSSSet    : u ⇒ᵖ u' → SSSet u ⇒ᵖˢᵒʳᵗ SSSet u'
  PRSInf     : {n : Nat} → SInf n ⇒ᵖˢᵒʳᵗ SInf n
  PRSPropInf : {n : Nat} → SPropInf n ⇒ᵖˢᵒʳᵗ SPropInf n
  PRSSSetInf : {n : Nat} → SSSetInf n ⇒ᵖˢᵒʳᵗ SSSetInf n

data ParRedType {α} where
  PREl : k ⇒ᵖˢᵒʳᵗ l → u ⇒ᵖ u' → El k u ⇒ᵖᵀ El l u'

data ParRedBranch {α} {d} {c} where
  PRBBranch : {sc : Singleton c} {rf : Singleton (dataFieldScope c)}
              {b b' : Term (α ◂▸ dataFieldScope c)}
            → b ⇒ᵖ b'
            → ParRedBranch (BBranch sc rf b) (BBranch sc rf b')
  PRBAbsurd : {sc : Singleton c} {rf : Singleton (dataFieldScope c)}
            → ParRedBranch (BAbsurd sc rf) (BAbsurd sc rf)

data ParRedBranches {α} {d} where
  PRBsNil  : ParRedBranches {α = α} {d = d} {cs = mempty} BsNil BsNil
  PRBsCons : {@0 c : NameDataCon d} {@0 cs : RScope (NameDataCon d)}
             {br br' : Branch α c} {bs bs' : Branches α d cs}
           → ParRedBranch br br' → ParRedBranches bs bs'
           → ParRedBranches (BsCons br bs) (BsCons br' bs')

---------------------------------------------------------------------------------------------------
                 {- Part 2: Reflexive-Transitive Parallel Reduction (`ParRed*`) -}
---------------------------------------------------------------------------------------------------

data ParRed* {@0 α : Scope Name} : @0 Term α → @0 Term α → Set where
  PR*Refl : ParRed* u u
  PR*Step : u ⇒ᵖ v → ParRed* v w → ParRed* u w

infix 3 ParRed*
syntax ParRed* u v = u ⇒ᵖ* v

parRed*-single : u ⇒ᵖ v → u ⇒ᵖ* v
parRed*-single r = PR*Step r PR*Refl

parRed*-trans : u ⇒ᵖ* v → v ⇒ᵖ* w → u ⇒ᵖ* w
parRed*-trans PR*Refl       q = q
parRed*-trans (PR*Step r p) q = PR*Step r (parRed*-trans p q)

---------------------------------------------------------------------------------------------------
                  {- Part 3: Clean Declarative Conversion (RST + η + Prop) -}
---------------------------------------------------------------------------------------------------

-- | Declarative Max-Plus level inequality (built over `ParRed` instead of deterministic WHNF).
data DLevelLeq (@0 Γ : Context α) : @0 Term α → @0 Index → @0 Term α → Set
-- | Declarative sort conversion (symmetric & transitive by construction).
data DConvSort (@0 Γ : Context α) : @0 Sort α → @0 Sort α → Set
-- | Declarative type conversion (symmetric & transitive by construction).
data DConvType (@0 Γ : Context α) : @0 Type α → @0 Type α → Set
-- | Declarative term conversion (RST closure of `ParRed` + η + `Prop` irrelevance).
data DConvTerm (@0 Γ : Context α) : @0 Term α → @0 Term α → @0 Type α → Set
-- | Pointwise declarative conversion of argument spines.
data DConvTermS (@0 Γ : Context α) : @0 TermS α rβ → @0 TermS α rβ → @0 Telescope α rβ → Set

data DLevelLeq {α} Γ where
  DLLRefl    : DLevelLeq Γ u Zero u
  DLLZero    : DLevelLeq Γ TLZero Zero v
  DLLSucL    : {@0 ik : Index} → DLevelLeq Γ u (Suc ik) v → DLevelLeq Γ (TLSuc u) ik v
  DLLSucR    : {@0 ik : Index} → DLevelLeq Γ u ik v → DLevelLeq Γ u ik (TLSuc v)
  DLLSucBoth : {@0 ik : Index} → DLevelLeq Γ u ik v → DLevelLeq Γ u (Suc ik) (TLSuc v)
  DLLMaxL    : {@0 ik : Index} → DLevelLeq Γ u ik w → DLevelLeq Γ v ik w → DLevelLeq Γ (TLMax u v) ik w
  DLLMaxR1   : {@0 ik : Index} → DLevelLeq Γ u ik v → DLevelLeq Γ u ik (TLMax v w)
  DLLMaxR2   : {@0 ik : Index} → DLevelLeq Γ u ik w → DLevelLeq Γ u ik (TLMax v w)
  DLLParL    : {@0 ik : Index} → u ⇒ᵖ u' → DLevelLeq Γ u' ik v → DLevelLeq Γ u ik v
  DLLParR    : {@0 ik : Index} → v ⇒ᵖ v' → DLevelLeq Γ u ik v' → DLevelLeq Γ u ik v
  DLLTrans   : {@0 ik : Index} → DLevelLeq Γ u ik v → DLevelLeq Γ v Zero w → DLevelLeq Γ u ik w

data DConvSort {α} Γ where
  DCSRefl    : DConvSort Γ k k
  DCSSym     : DConvSort Γ k l → DConvSort Γ l k
  DCSTrans   : DConvSort Γ k l → DConvSort Γ l sa → DConvSort Γ k sa
  DCSTyp     : DLevelLeq Γ u Zero v → DLevelLeq Γ v Zero u → DConvSort Γ (STyp u) (STyp v)
  DCSProp    : DLevelLeq Γ u Zero v → DLevelLeq Γ v Zero u → DConvSort Γ (SProp u) (SProp v)
  DCSSSet    : DLevelLeq Γ u Zero v → DLevelLeq Γ v Zero u → DConvSort Γ (SSSet u) (SSSet v)

data DConvType {α} Γ where
  DCTRefl  : DConvType Γ a a
  DCTSym   : DConvType Γ a b → DConvType Γ b a
  DCTTrans : DConvType Γ a b → DConvType Γ b c → DConvType Γ a c
  DCTPar   : a ⇒ᵖᵀ b → DConvType Γ a b
  DCTSort  : DConvSort Γ sa sb → DConvType Γ (El sa u) (El sb u)
  DCTPi    : DConvType Γ a a'
           → DConvType (Γ , x ∶ a) b (renameTopType (singScope Γ) b')
           → DConvType Γ (El sa (TPi q x a b)) (El sa (TPi q y a' b'))
  DCTData  : (d : NameData)
             {@0 ps qs : TermS α (dataParScope d)}
             {@0 is ks : TermS α (dataIxScope d)}
             (let dt = sigData sig d)
           → DConvTermS Γ ps qs (instDataParTel dt)
           → DConvTermS Γ is ks (instDataIxTel dt ps)
           → DConvType Γ (El sa (TData d ps is)) (El sa (TData d qs ks))
  DCTRec   : (rn : NameRec)
             {@0 ps qs : TermS α (recParScope rn)}
             (let rt = sigRecs sig rn)
           → DConvTermS Γ ps qs (instRecParTel rt)
           → DConvType Γ (El sa (TRec rn ps)) (El sa (TRec rn qs))

data DConvTerm {α} Γ where
  DCRefl      : DConvTerm Γ u u a
  DCSym       : DConvTerm Γ u v a → DConvTerm Γ v u a
  DCTrans     : DConvTerm Γ u v a → DConvTerm Γ v w a → DConvTerm Γ u w a
  DCConvTy    : DConvTerm Γ u v a → DConvType Γ a b → DConvTerm Γ u v b
  DCPar       : u ⇒ᵖ v → DConvTerm Γ u v a
  DCPropIrrel : {@0 s : Sort α} {@0 ty : Term α}
              → @0 isPropSort s ≡ True
              → DConvTerm Γ u v (El s ty)
  DCLamEta    : {@0 q : Qty} {@0 a : Type α} {@0 b : Type (α ▸ x)}
              → DConvTerm (Γ , x ∶ a)
                  (TApp (weakenTerm (subBindDrop subRefl) u) (TVar (⟨ x ⟩ inHere)))
                  (TApp (weakenTerm (subBindDrop subRefl) v) (TVar (⟨ x ⟩ inHere)))
                  b
              → DConvTerm Γ u v (El sa (TPi q x a b))
  DCRecEta    : (rn : NameRec) (rfields : Singleton (recFieldScope rn))
                {@0 ps : TermS α (recParScope rn)}
                (let rt = sigRecs sig rn)
              → @0 recEta rt ≡ True
              → DConvTermS Γ
                  (etaProjTermS rfields (TProj {rn = rn} u))
                  (etaProjTermS rfields (TProj {rn = rn} v))
                  (instRecConArgTel rt ps)
              → DConvTerm Γ u v (El sa (TRec rn ps))

data DConvTermS {α} Γ where
  DCSNil  : DConvTermS Γ TSNil TSNil EmptyTel
  DCSCons : {@0 rβ : RScope Name} {@0 q : Qty} {@0 a : Type α}
            {@0 u v : Term α} {@0 us vs : TermS α rβ}
            {@0 tel : Telescope (α ▸ x) rβ}
          → DConvTerm Γ u v a
          → DConvTermS Γ us vs (substTelescope (idSubst (singScope Γ) ▹ x ↦ u) tel)
          → DConvTermS Γ (TSCons {x = x} u us) (TSCons {x = x} v vs) (ExtendTel q x a tel)
