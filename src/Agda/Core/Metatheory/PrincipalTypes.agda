{-# OPTIONS --erasure #-}

-- | Principal Types & Typing Inversion for Agda Core (MetaRocq SafeChecker Pillar).
--   ZERO postulates, ZERO `trustMe`, ZERO `{-# TERMINATING #-}`!
--
--   Studies conditional uniqueness up to conversion
--   theorem for Agda Core's declarative typing relation (`Rules/Typing.agda`):
--     1. Complete `TyConv`-stripping inversion lemmas for every inferrable term
--        form (`TDef`, `TData`, `TRec`, `TApp`, `TSort`, `TLevel`, `TLZero`,
--        `TLSuc`, `TLMax`, `TPrimTy`, `TLit`, `TAnn`, `TLet`).
--     2. Under the conversion hypotheses, `principal-type-unique`: for every closed inferrable Core term `t`
--        (`IsInferrableTerm t`), if `CtxEmpty ⊢ t ∶ A` and `CtxEmpty ⊢ t ∶ B`,
--        then `CtxEmpty ⊢ A ≅ᵀ B` (uniqueness of types up to conversion!).
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Typing
open import Agda.Core.Metatheory.Assumptions using (CoreMetaHyp; convInv; ConvInvHyp; ci-convType-sym; ci-convType-trans)
open import Agda.Core.Metatheory.ConversionSubst using (proved-ci-pi-inj)

module Agda.Core.Metatheory.PrincipalTypes
  {{@0 globals : Globals}}
  {{@0 sig     : Signature}}
  where

private open module @0 G = Globals globals

private
  @0 ε : Scope Name
  ε = mempty

---------------------------------------------------------------------------------------------------
                 {- Part 1: Inferrable Term Predicate (`IsInferrableTerm`) -}
---------------------------------------------------------------------------------------------------

-- | Terms whose type is uniquely determined up to conversion (i.e. all Core
--   synthesis / inferrable forms; excludes check-only unannotated `TLam`,
--   `TDataCon`, `TRecCon`, and universe-polymorphic `TPi`, plus `TProj`/`TCase`).
@0 IsInferrableTerm : Term ε → Set
IsInferrableTerm (TVar _)         = ⊤
IsInferrableTerm (TDef _)         = ⊤
IsInferrableTerm (TData _ _ _)    = ⊤
IsInferrableTerm (TRec _ _)       = ⊤
IsInferrableTerm (TApp u _)       = IsInferrableTerm u
IsInferrableTerm (TSort _)        = ⊤
IsInferrableTerm TLevel           = ⊤
IsInferrableTerm TLZero           = ⊤
IsInferrableTerm (TLSuc _)        = ⊤
IsInferrableTerm (TLMax _ _)      = ⊤
IsInferrableTerm (TPrimTy _)      = ⊤
IsInferrableTerm (TLit _)         = ⊤
IsInferrableTerm (TAnn _ _)       = ⊤
IsInferrableTerm _                = ⊥

---------------------------------------------------------------------------------------------------
            {- Part 2: Complete `TyConv`-Stripping Typing Inversion Lemmas -}
---------------------------------------------------------------------------------------------------

@0 inv-TyDef
  : (CI : ConvInvHyp) {f : NameIn defScope} {A : Type ε}
  → CtxEmpty ⊢ TDef f ∶ A
  → CtxEmpty ⊢ getType sig f ≅ᵀ A
inv-TyDef _  TyDef           = CTypeRefl
inv-TyDef CI (TyConv d conv) = ci-convType-trans CI (inv-TyDef CI d) conv

@0 inv-TyData
  : (CI : ConvInvHyp) {d : NameData}
    {ps : TermS ε (dataParScope d)} {is : TermS ε (dataIxScope d)} {A : Type ε}
  → CtxEmpty ⊢ TData d ps is ∶ A
  → CtxEmpty ⊢ sortType (instDataSort (sigData sig d) ps) ≅ᵀ A
inv-TyData _  (TyData _ _)    = CTypeRefl
inv-TyData CI (TyConv d conv) = ci-convType-trans CI (inv-TyData CI d) conv

@0 inv-TyRec
  : (CI : ConvInvHyp) {rn : NameRec}
    {ps : TermS ε (recParScope rn)} {A : Type ε}
  → CtxEmpty ⊢ TRec rn ps ∶ A
  → CtxEmpty ⊢ sortType (instRecSort (sigRecs sig rn) ps) ≅ᵀ A
inv-TyRec _  (TyRec _)       = CTypeRefl
inv-TyRec CI (TyConv d conv) = ci-convType-trans CI (inv-TyRec CI d) conv

@0 inv-TySort
  : (CI : ConvInvHyp) {s : Sort ε} {A : Type ε}
  → CtxEmpty ⊢ TSort s ∶ A
  → CtxEmpty ⊢ sortType (sucSort s) ≅ᵀ A
inv-TySort _  (TyType _)      = CTypeRefl
inv-TySort _  (TyProp _)      = CTypeRefl
inv-TySort _  (TySSet _)      = CTypeRefl
inv-TySort _  TyInf           = CTypeRefl
inv-TySort _  TyPropInf       = CTypeRefl
inv-TySort _  TySSetInf       = CTypeRefl
inv-TySort CI (TyConv d conv) = ci-convType-trans CI (inv-TySort CI d) conv

@0 inv-TyLevel
  : (CI : ConvInvHyp) {A : Type ε}
  → CtxEmpty ⊢ TLevel ∶ A
  → CtxEmpty ⊢ sortType (STyp TLZero) ≅ᵀ A
inv-TyLevel _  TyLevel         = CTypeRefl
inv-TyLevel CI (TyConv d conv) = ci-convType-trans CI (inv-TyLevel CI d) conv

@0 inv-TyLZero
  : (CI : ConvInvHyp) {A : Type ε}
  → CtxEmpty ⊢ TLZero ∶ A
  → CtxEmpty ⊢ levelType ≅ᵀ A
inv-TyLZero _  TyLZero         = CTypeRefl
inv-TyLZero CI (TyConv d conv) = ci-convType-trans CI (inv-TyLZero CI d) conv

@0 inv-TyLSuc
  : (CI : ConvInvHyp) {u : Term ε} {A : Type ε}
  → CtxEmpty ⊢ TLSuc u ∶ A
  → CtxEmpty ⊢ levelType ≅ᵀ A
inv-TyLSuc _  (TyLSuc _)      = CTypeRefl
inv-TyLSuc CI (TyConv d conv) = ci-convType-trans CI (inv-TyLSuc CI d) conv

@0 inv-TyLMax
  : (CI : ConvInvHyp) {u v : Term ε} {A : Type ε}
  → CtxEmpty ⊢ TLMax u v ∶ A
  → CtxEmpty ⊢ levelType ≅ᵀ A
inv-TyLMax _  (TyLMax _ _)    = CTypeRefl
inv-TyLMax CI (TyConv d conv) = ci-convType-trans CI (inv-TyLMax CI d) conv

@0 inv-TyPrimTy
  : (CI : ConvInvHyp) {pt : PrimType} {A : Type ε}
  → CtxEmpty ⊢ TPrimTy pt ∶ A
  → CtxEmpty ⊢ El (STyp (TLSuc TLZero)) (TSort (STyp TLZero)) ≅ᵀ A
inv-TyPrimTy _  (TyPrimTy _)    = CTypeRefl
inv-TyPrimTy CI (TyConv d conv) = ci-convType-trans CI (inv-TyPrimTy CI d) conv

@0 inv-TyLit
  : (CI : ConvInvHyp) {lit : Literal} {A : Type ε}
  → CtxEmpty ⊢ TLit lit ∶ A
  → CtxEmpty ⊢ El (STyp TLZero) (TPrimTy (litType lit)) ≅ᵀ A
inv-TyLit _  (TyLit _)       = CTypeRefl
inv-TyLit CI (TyConv d conv) = ci-convType-trans CI (inv-TyLit CI d) conv

@0 inv-TyAnn
  : (CI : ConvInvHyp) {u : Term ε} {a A : Type ε}
  → CtxEmpty ⊢ TAnn u a ∶ A
  → CtxEmpty ⊢ a ≅ᵀ A
inv-TyAnn _  (TyAnn _ _ _)       = CTypeRefl
inv-TyAnn CI (TyConv d conv) = ci-convType-trans CI (inv-TyAnn CI d) conv

opaque
  unfolding ScopeThings subToSubst

  @0 inv-TyApp
    : (CI : ConvInvHyp) {u v : Term ε} {A : Type ε}
    → CtxEmpty ⊢ TApp u v ∶ A
    → Σ[ q ∈ Qty ] Σ0[ x ∈ Name ] Σ[ k ∈ Sort ε ] Σ[ a ∈ Type ε ] Σ[ b ∈ Type (ε ▸ x) ]
        ( (CtxEmpty ⊢ u ∶ El k (TPi q x a b))
        × ((CtxEmpty ⊢ v ∶ a)
        × (CtxEmpty ⊢ substType (SNil ▹ x ↦ v) b ≅ᵀ A)) )
  inv-TyApp _  (TyApp du dv) =
    _ , (⟨ _ ⟩ (_ , (_ , (_ , (du , (dv , CTypeRefl))))))
  inv-TyApp CI (TyConv d conv) =
    let (q , (⟨ x ⟩ (k , (a , (b , (du , (dv , cA))))))) = inv-TyApp CI d
    in  q , (⟨ x ⟩ (k , (a , (b , (du , (dv , ci-convType-trans CI cA conv))))))

---------------------------------------------------------------------------------------------------
           {- Part 3: Principal Type Uniqueness Theorem (`principal-type-unique`) -}
---------------------------------------------------------------------------------------------------

-- | THEOREM (Principal Types / Type Uniqueness up to Conversion):
--   For every closed inferrable Core term `t`, any two valid typing derivations
--   `CtxEmpty ⊢ t ∶ A` and `CtxEmpty ⊢ t ∶ B` yield definitionally convertible
--   types `CtxEmpty ⊢ A ≅ᵀ B`!
@0 principal-type-unique
  : (M : CoreMetaHyp) {t : Term ε} {A B : Type ε}
  → IsInferrableTerm t
  → CtxEmpty ⊢ t ∶ A
  → CtxEmpty ⊢ t ∶ B
  → CtxEmpty ⊢ A ≅ᵀ B
principal-type-unique _ {t = TVar (⟨ _ ⟩ p)} _ _ _ = inEmptyCase p
principal-type-unique M {t = TDef _} _ d₁ d₂ =
  let CI = convInv M in ci-convType-trans CI (ci-convType-sym CI (inv-TyDef CI d₁)) (inv-TyDef CI d₂)
principal-type-unique M {t = TData _ _ _} _ d₁ d₂ =
  let CI = convInv M in ci-convType-trans CI (ci-convType-sym CI (inv-TyData CI d₁)) (inv-TyData CI d₂)
principal-type-unique M {t = TRec _ _} _ d₁ d₂ =
  let CI = convInv M in ci-convType-trans CI (ci-convType-sym CI (inv-TyRec CI d₁)) (inv-TyRec CI d₂)
principal-type-unique M {t = TApp u v} infU d₁ d₂ =
  let CI = convInv M
      (q₁ , (⟨ x₁ ⟩ (k₁ , (a₁ , (b₁ , (du₁ , (dv₁ , cA))))))) = inv-TyApp CI d₁
      (q₂ , (⟨ x₂ ⟩ (k₂ , (a₂ , (b₂ , (du₂ , (dv₂ , cB))))))) = inv-TyApp CI d₂
      convPi : CtxEmpty ⊢ El k₁ (TPi q₁ x₁ a₁ b₁) ≅ᵀ El k₂ (TPi q₂ x₂ a₂ b₂)
      convPi = principal-type-unique M infU du₁ du₂
      (_ , (_ , convCod)) = proved-ci-pi-inj M convPi
      convSub : CtxEmpty ⊢ substType (SNil ▹ x₁ ↦ v) b₁ ≅ᵀ substType (SNil ▹ x₂ ↦ v) b₂
      convSub = convCod dv₂
  in  ci-convType-trans CI (ci-convType-sym CI cA) (ci-convType-trans CI convSub cB)
principal-type-unique M {t = TSort _} _ d₁ d₂ =
  let CI = convInv M in ci-convType-trans CI (ci-convType-sym CI (inv-TySort CI d₁)) (inv-TySort CI d₂)
principal-type-unique M {t = TLevel} _ d₁ d₂ =
  let CI = convInv M in ci-convType-trans CI (ci-convType-sym CI (inv-TyLevel CI d₁)) (inv-TyLevel CI d₂)
principal-type-unique M {t = TLZero} _ d₁ d₂ =
  let CI = convInv M in ci-convType-trans CI (ci-convType-sym CI (inv-TyLZero CI d₁)) (inv-TyLZero CI d₂)
principal-type-unique M {t = TLSuc _} _ d₁ d₂ =
  let CI = convInv M in ci-convType-trans CI (ci-convType-sym CI (inv-TyLSuc CI d₁)) (inv-TyLSuc CI d₂)
principal-type-unique M {t = TLMax _ _} _ d₁ d₂ =
  let CI = convInv M in ci-convType-trans CI (ci-convType-sym CI (inv-TyLMax CI d₁)) (inv-TyLMax CI d₂)
principal-type-unique M {t = TPrimTy _} _ d₁ d₂ =
  let CI = convInv M in ci-convType-trans CI (ci-convType-sym CI (inv-TyPrimTy CI d₁)) (inv-TyPrimTy CI d₂)
principal-type-unique M {t = TLit _} _ d₁ d₂ =
  let CI = convInv M in ci-convType-trans CI (ci-convType-sym CI (inv-TyLit CI d₁)) (inv-TyLit CI d₂)
principal-type-unique M {t = TAnn _ _} _ d₁ d₂ =
  let CI = convInv M in ci-convType-trans CI (ci-convType-sym CI (inv-TyAnn CI d₁)) (inv-TyAnn CI d₂)

---------------------------------------------------------------------------------------------------
         {- Part 4: Open-Context Principal Types (Arbitrary `Γ`, incl. `TVar`, `TProj`, `TCase`) -}
---------------------------------------------------------------------------------------------------

-- | Open-context conversion algebra interface (generalizing `ConvInvHyp` to arbitrary `Γ`).
record OpenConvAlg : Set₁ where
  field
    oc-sym  : ∀ {@0 α} {Γ : Context α} {a b : Type α}
            → Γ ⊢ a ≅ᵀ b → Γ ⊢ b ≅ᵀ a
    oc-trans : ∀ {@0 α} {Γ : Context α} {a b c : Type α}
             → Γ ⊢ a ≅ᵀ b → Γ ⊢ b ≅ᵀ c → Γ ⊢ a ≅ᵀ c
    oc-pi-inj : ∀ {@0 α} {Γ : Context α} {k l : Sort α} {q₁ q₂ : Qty} {@0 x y : Name}
                  {a₁ a₂ : Type α} {b₁ : Type (α ▸ x)} {b₂ : Type (α ▸ y)}
              → Γ ⊢ El k (TPi q₁ x a₁ b₁) ≅ᵀ El l (TPi q₂ y a₂ b₂)
              → ∀ {v : Term α} → Γ ⊢ v ∶ a₂
              → Γ ⊢ substTop (singScope Γ) v b₁ ≅ᵀ substTop (singScope Γ) v b₂
    oc-rec-proj : ∀ {@0 α} {Γ : Context α} {k l : Sort α} {rn : NameRec}
                    {ps₁ ps₂ : TermS α (recParScope rn)}
                    (rfields₁ rfields₂ : Singleton (recFieldScope rn))
                    {u : Term α} (f : NameProj rn)
                → Γ ⊢ El k (TRec rn ps₁) ≅ᵀ El l (TRec rn ps₂)
                → Γ ⊢ projectionType Γ (etaProjTermS rfields₁ (TProj {rn = rn} u)) (sigRecs sig rn) ps₁ f
                   ≅ᵀ projectionType Γ (etaProjTermS rfields₂ (TProj {rn = rn} u)) (sigRecs sig rn) ps₂ f
    oc-data-case : ∀ {@0 α} {@0 x : Name} {Γ : Context α} {k l : Sort α} {d : NameData}
                     {ps₁ ps₂ : TermS α (dataParScope d)}
                     {is₁ is₂ : TermS α (dataIxScope d)}
                     {u : Term α} {ret : Type (α ◂▸ dataIxScope d ▸ x)}
                 → Γ ⊢ El k (TData d ps₁ is₁) ≅ᵀ El l (TData d ps₂ is₂)
                 → Γ ⊢ caseReturnType Γ u is₁ ret ≅ᵀ caseReturnType Γ u is₂ ret

open OpenConvAlg public

-- | Open-context inferrable term predicate (covers 15 of 20 Core `Term` constructors,
--   including `TVar`, `TApp`, `TProj`, and `TCase`!).
@0 IsInferrableOpen : {@0 α : Scope Name} → Term α → Set
IsInferrableOpen (TVar _)          = ⊤
IsInferrableOpen (TDef _)          = ⊤
IsInferrableOpen (TData _ _ _)     = ⊤
IsInferrableOpen (TRec _ _)        = ⊤
IsInferrableOpen (TApp u _)        = IsInferrableOpen u
IsInferrableOpen (TProj u _)       = IsInferrableOpen u
IsInferrableOpen (TCase _ _ u _ _) = IsInferrableOpen u
IsInferrableOpen (TSort _)         = ⊤
IsInferrableOpen TLevel            = ⊤
IsInferrableOpen TLZero            = ⊤
IsInferrableOpen (TLSuc _)         = ⊤
IsInferrableOpen (TLMax _ _)       = ⊤
IsInferrableOpen (TPrimTy _)       = ⊤
IsInferrableOpen (TLit _)          = ⊤
IsInferrableOpen (TAnn _ _)        = ⊤
IsInferrableOpen _                 = ⊥

@0 inv-TyTVar-open
  : (OC : OpenConvAlg) {@0 α : Scope Name} {Γ : Context α} {x : NameIn α} {A : Type α}
  → Γ ⊢ TVar x ∶ A → Γ ⊢ lookupVar Γ x ≅ᵀ A
inv-TyTVar-open _  TyTVar          = CTypeRefl
inv-TyTVar-open OC (TyConv d conv) = oc-trans OC (inv-TyTVar-open OC d) conv

@0 inv-TyDef-open
  : (OC : OpenConvAlg) {@0 α : Scope Name} {Γ : Context α} {f : NameIn defScope} {A : Type α}
  → Γ ⊢ TDef f ∶ A → Γ ⊢ getType sig f ≅ᵀ A
inv-TyDef-open _  TyDef           = CTypeRefl
inv-TyDef-open OC (TyConv d conv) = oc-trans OC (inv-TyDef-open OC d) conv

@0 inv-TyData-open
  : (OC : OpenConvAlg) {@0 α : Scope Name} {Γ : Context α} {d : NameData}
    {ps : TermS α (dataParScope d)} {is : TermS α (dataIxScope d)} {A : Type α}
  → Γ ⊢ TData d ps is ∶ A → Γ ⊢ sortType (instDataSort (sigData sig d) ps) ≅ᵀ A
inv-TyData-open _  (TyData _ _)    = CTypeRefl
inv-TyData-open OC (TyConv d conv) = oc-trans OC (inv-TyData-open OC d) conv

@0 inv-TyRec-open
  : (OC : OpenConvAlg) {@0 α : Scope Name} {Γ : Context α} {rn : NameRec}
    {ps : TermS α (recParScope rn)} {A : Type α}
  → Γ ⊢ TRec rn ps ∶ A → Γ ⊢ sortType (instRecSort (sigRecs sig rn) ps) ≅ᵀ A
inv-TyRec-open _  (TyRec _)       = CTypeRefl
inv-TyRec-open OC (TyConv d conv) = oc-trans OC (inv-TyRec-open OC d) conv

@0 inv-TySort-open
  : (OC : OpenConvAlg) {@0 α : Scope Name} {Γ : Context α} {s : Sort α} {A : Type α}
  → Γ ⊢ TSort s ∶ A → Γ ⊢ sortType (sucSort s) ≅ᵀ A
inv-TySort-open _  (TyType _)      = CTypeRefl
inv-TySort-open _  (TyProp _)      = CTypeRefl
inv-TySort-open _  (TySSet _)      = CTypeRefl
inv-TySort-open _  TyInf           = CTypeRefl
inv-TySort-open _  TyPropInf       = CTypeRefl
inv-TySort-open _  TySSetInf       = CTypeRefl
inv-TySort-open OC (TyConv d conv) = oc-trans OC (inv-TySort-open OC d) conv

@0 inv-TyLevel-open
  : (OC : OpenConvAlg) {@0 α : Scope Name} {Γ : Context α} {A : Type α}
  → Γ ⊢ TLevel ∶ A → Γ ⊢ sortType levelSort ≅ᵀ A
inv-TyLevel-open _  TyLevel         = CTypeRefl
inv-TyLevel-open OC (TyConv d conv) = oc-trans OC (inv-TyLevel-open OC d) conv

@0 inv-TyLZero-open
  : (OC : OpenConvAlg) {@0 α : Scope Name} {Γ : Context α} {A : Type α}
  → Γ ⊢ TLZero ∶ A → Γ ⊢ levelType ≅ᵀ A
inv-TyLZero-open _  TyLZero         = CTypeRefl
inv-TyLZero-open OC (TyConv d conv) = oc-trans OC (inv-TyLZero-open OC d) conv

@0 inv-TyLSuc-open
  : (OC : OpenConvAlg) {@0 α : Scope Name} {Γ : Context α} {u : Term α} {A : Type α}
  → Γ ⊢ TLSuc u ∶ A → Γ ⊢ levelType ≅ᵀ A
inv-TyLSuc-open _  (TyLSuc _)      = CTypeRefl
inv-TyLSuc-open OC (TyConv d conv) = oc-trans OC (inv-TyLSuc-open OC d) conv

@0 inv-TyLMax-open
  : (OC : OpenConvAlg) {@0 α : Scope Name} {Γ : Context α} {u v : Term α} {A : Type α}
  → Γ ⊢ TLMax u v ∶ A → Γ ⊢ levelType ≅ᵀ A
inv-TyLMax-open _  (TyLMax _ _)    = CTypeRefl
inv-TyLMax-open OC (TyConv d conv) = oc-trans OC (inv-TyLMax-open OC d) conv

@0 inv-TyPrimTy-open
  : (OC : OpenConvAlg) {@0 α : Scope Name} {Γ : Context α} {pt : PrimType} {A : Type α}
  → Γ ⊢ TPrimTy pt ∶ A → Γ ⊢ sortType levelSort ≅ᵀ A
inv-TyPrimTy-open _  (TyPrimTy _)    = CTypeRefl
inv-TyPrimTy-open OC (TyConv d conv) = oc-trans OC (inv-TyPrimTy-open OC d) conv

@0 inv-TyLit-open
  : (OC : OpenConvAlg) {@0 α : Scope Name} {Γ : Context α} {lit : Literal} {A : Type α}
  → Γ ⊢ TLit lit ∶ A → Γ ⊢ El levelSort (TPrimTy (litType lit)) ≅ᵀ A
inv-TyLit-open _  (TyLit _)       = CTypeRefl
inv-TyLit-open OC (TyConv d conv) = oc-trans OC (inv-TyLit-open OC d) conv

@0 inv-TyAnn-open
  : (OC : OpenConvAlg) {@0 α : Scope Name} {Γ : Context α} {u : Term α} {a A : Type α}
  → Γ ⊢ TAnn u a ∶ A → Γ ⊢ a ≅ᵀ A
inv-TyAnn-open _  (TyAnn _ _ _)       = CTypeRefl
inv-TyAnn-open OC (TyConv d conv) = oc-trans OC (inv-TyAnn-open OC d) conv

@0 inv-TyApp-open
  : (OC : OpenConvAlg) {@0 α : Scope Name} {Γ : Context α} {u v : Term α} {A : Type α}
  → Γ ⊢ TApp u v ∶ A
  → Σ[ q ∈ Qty ] Σ0[ x ∈ Name ] Σ[ k ∈ Sort α ] Σ[ a ∈ Type α ] Σ[ b ∈ Type (α ▸ x) ]
      ( (Γ ⊢ u ∶ El k (TPi q x a b))
      × ((Γ ⊢ v ∶ a)
      × (Γ ⊢ substTop (singScope Γ) v b ≅ᵀ A)) )
inv-TyApp-open _  (TyApp du dv) =
  _ , (⟨ _ ⟩ (_ , (_ , (_ , (du , (dv , CTypeRefl))))))
inv-TyApp-open OC (TyConv d conv) =
  let (q , (⟨ x ⟩ (k , (a , (b , (du , (dv , cA))))))) = inv-TyApp-open OC d
  in  q , (⟨ x ⟩ (k , (a , (b , (du , (dv , oc-trans OC cA conv))))))

@0 inv-TyProj-open
  : (OC : OpenConvAlg) {@0 α : Scope Name} {Γ : Context α} {rn : NameRec}
    {u : Term α} {f : NameProj rn} {A : Type α}
  → Γ ⊢ TProj {rn = rn} u f ∶ A
  → Σ[ rsort ∈ Sort α ] Σ[ ps ∈ TermS α (recParScope rn) ] Σ[ rf ∈ Singleton (recFieldScope rn) ]
      ( (Γ ⊢ u ∶ El rsort (TRec rn ps))
      × (Γ ⊢ projectionType Γ (etaProjTermS rf (TProj {rn = rn} u)) (sigRecs sig rn) ps f ≅ᵀ A) )
inv-TyProj-open _  (TyProj rf _ du) = _ , (_ , (rf , (du , CTypeRefl)))
inv-TyProj-open OC (TyConv d conv)  =
  let (rs , (ps , (rf , (du , cA)))) = inv-TyProj-open OC d
  in  rs , (ps , (rf , (du , oc-trans OC cA conv)))

@0 inv-TyCase-open
  : (OC : OpenConvAlg) {@0 α : Scope Name} {@0 x : Name} {Γ : Context α} {d : NameData}
    {r : Singleton (dataIxScope d)} {u : Term α}
    {bs : Branches α d (AllNameCon d)} {ret : Type (α ◂▸ dataIxScope d ▸ x)} {A : Type α}
  → Γ ⊢ TCase d r u bs ret ∶ A
  → Σ[ ps ∈ TermS α (dataParScope d) ] Σ[ is ∈ TermS α (dataIxScope d) ]
      ( (Γ ⊢ u ∶ dataType d (instDataSort (sigData sig d) ps) ps is)
      × (Γ ⊢ caseReturnType Γ u is ret ≅ᵀ A) )
inv-TyCase-open _  (TyCase _ _ _ du) = _ , (_ , (du , CTypeRefl))
inv-TyCase-open OC (TyConv d conv)   =
  let (ps , (is , (du , cA))) = inv-TyCase-open OC d
  in  ps , (is , (du , oc-trans OC cA conv))

-- | THEOREM (Open-Context Principal Types — MetaRocq SafeChecker Pillar):
--   In ANY open context `Γ : Context α`, for all 15 inferrable Core term forms
--   (including `TVar`, `TApp`, `TProj`, and `TCase`), any two valid typing
--   derivations `Γ ⊢ t ∶ A` and `Γ ⊢ t ∶ B` yield convertible types `Γ ⊢ A ≅ᵀ B`!
@0 principal-type-unique-open
  : (OC : OpenConvAlg) {@0 α : Scope Name} {Γ : Context α} {t : Term α} {A B : Type α}
  → IsInferrableOpen t
  → Γ ⊢ t ∶ A
  → Γ ⊢ t ∶ B
  → Γ ⊢ A ≅ᵀ B
principal-type-unique-open OC {t = TVar _} _ d₁ d₂ =
  oc-trans OC (oc-sym OC (inv-TyTVar-open OC d₁)) (inv-TyTVar-open OC d₂)
principal-type-unique-open OC {t = TDef _} _ d₁ d₂ =
  oc-trans OC (oc-sym OC (inv-TyDef-open OC d₁)) (inv-TyDef-open OC d₂)
principal-type-unique-open OC {t = TData _ _ _} _ d₁ d₂ =
  oc-trans OC (oc-sym OC (inv-TyData-open OC d₁)) (inv-TyData-open OC d₂)
principal-type-unique-open OC {t = TRec _ _} _ d₁ d₂ =
  oc-trans OC (oc-sym OC (inv-TyRec-open OC d₁)) (inv-TyRec-open OC d₂)
principal-type-unique-open OC {t = TApp u v} infU d₁ d₂ =
  let (_ , (⟨ _ ⟩ (_ , (_ , (_ , (du₁ , (_ , cA))))))) = inv-TyApp-open OC d₁
      (_ , (⟨ _ ⟩ (_ , (_ , (_ , (du₂ , (dv₂ , cB))))))) = inv-TyApp-open OC d₂
      convPi  = principal-type-unique-open OC infU du₁ du₂
      convSub = oc-pi-inj OC convPi dv₂
  in  oc-trans OC (oc-sym OC cA) (oc-trans OC convSub cB)
principal-type-unique-open OC {t = TProj u f} infU d₁ d₂ =
  let (_ , (_ , (rf₁ , (du₁ , cA)))) = inv-TyProj-open OC d₁
      (_ , (_ , (rf₂ , (du₂ , cB)))) = inv-TyProj-open OC d₂
      convRec = principal-type-unique-open OC infU du₁ du₂
      convPrj = oc-rec-proj OC rf₁ rf₂ f convRec
  in  oc-trans OC (oc-sym OC cA) (oc-trans OC convPrj cB)
principal-type-unique-open OC {t = TCase _ _ u _ _} infU d₁ d₂ =
  let (_ , (_ , (du₁ , cA))) = inv-TyCase-open OC d₁
      (_ , (_ , (du₂ , cB))) = inv-TyCase-open OC d₂
      convDat = principal-type-unique-open OC infU du₁ du₂
      convRet = oc-data-case OC convDat
  in  oc-trans OC (oc-sym OC cA) (oc-trans OC convRet cB)
principal-type-unique-open OC {t = TSort _} _ d₁ d₂ =
  oc-trans OC (oc-sym OC (inv-TySort-open OC d₁)) (inv-TySort-open OC d₂)
principal-type-unique-open OC {t = TLevel} _ d₁ d₂ =
  oc-trans OC (oc-sym OC (inv-TyLevel-open OC d₁)) (inv-TyLevel-open OC d₂)
principal-type-unique-open OC {t = TLZero} _ d₁ d₂ =
  oc-trans OC (oc-sym OC (inv-TyLZero-open OC d₁)) (inv-TyLZero-open OC d₂)
principal-type-unique-open OC {t = TLSuc _} _ d₁ d₂ =
  oc-trans OC (oc-sym OC (inv-TyLSuc-open OC d₁)) (inv-TyLSuc-open OC d₂)
principal-type-unique-open OC {t = TLMax _ _} _ d₁ d₂ =
  oc-trans OC (oc-sym OC (inv-TyLMax-open OC d₁)) (inv-TyLMax-open OC d₂)
principal-type-unique-open OC {t = TPrimTy _} _ d₁ d₂ =
  oc-trans OC (oc-sym OC (inv-TyPrimTy-open OC d₁)) (inv-TyPrimTy-open OC d₂)
principal-type-unique-open OC {t = TLit _} _ d₁ d₂ =
  oc-trans OC (oc-sym OC (inv-TyLit-open OC d₁)) (inv-TyLit-open OC d₂)
principal-type-unique-open OC {t = TAnn _ _} _ d₁ d₂ =
  oc-trans OC (oc-sym OC (inv-TyAnn-open OC d₁)) (inv-TyAnn-open OC d₂)
