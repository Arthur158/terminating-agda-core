{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Rules.WellFormed
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.TypeCheck
open import Agda.Core.Checkers.Converter using (convertType; synEqType)
open import Agda.Core.Metatheory.IntrinsicSubstitution using (Formed; formed)
open import Agda.Core.Metatheory.CheckerCompleteness
open import Agda.Core.Metatheory.CheckerTransfer using (check-certified; infer-certified)

open import Agda.Core.Metatheory.IntrinsicUniverses
open import Agda.Core.Metatheory.CheckerCoverage using (attach; join; attach-pi)
open import Agda.Core.Metatheory.TypedCheckerCompleteness
open import Agda.Core.Metatheory.ConversionFragment
open import Agda.Core.Metatheory.ConversionSubst using (evalC-reduces)
open import Agda.Core.Metatheory.ErasureCorrectness using (EvCAnn; EvCLevel)

module Agda.Core.Metatheory.TypedCompletenessAudit
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

-- The old counterexample used zero as a type. Here the type head
-- really is Level. Its annotated copy has a certified formation proof.
@0 alias : Type mempty
alias = El levelSort (TAnn TLevel (sortType levelSort))

@0 wf : WfType CtxEmpty alias
wf = TyAnn (TyLSuc TyLZero) (TyType TyLZero) TyLevel

@0 base : Certified (TyLevel {Γ = CtxEmpty})
base = attach TyLevel (sort-formed {s = levelSort} level-kind) 0 tt

@0 wf-tree : Certified wf
wf-tree =
  let w = attach {Γ = CtxEmpty} (TyType TyLZero)
            (sort-formed {s = sucSort levelSort} (next-kind {s = levelSort} level-kind))
            1 ((TyLevel , tt) , tt)
      n , h = join (TyType {Γ = CtxEmpty} TyLZero) TyLevel w base
  in attach wf (sort-formed {s = levelSort} level-kind) n
       (((TyLevel , tt) , (TyLevel , tt) , tt) , h)

@0 cv : CtxEmpty ⊢ levelType ≅ᵀ alias
cv = CType CSortRefl (CTRedR (evalC-reduces (EvCAnn EvCLevel)) CTRefl)

@0 ref : CtxEmpty ⊢ TLZero ∶ alias
ref = TyConv (TyConv TyLZero CTypeRefl) cv

@0 tree : Certified ref
tree = let n , h = wf-tree in attach ref (n , wf , h) 2 ((TyLevel , tt) , (TyLevel , tt) , tt)

@0 unequal : synEqType levelType alias ≡ Nothing
unequal = refl

@0 checks : (rs : Singleton sig) → Σ[ n ∈ Fuel ] (∀ fl → n ≤F fl →
  Σ[ e ∈ (CtxEmpty ⊢ TLZero ∶ alias) ]
  (runTCM (checkType CtxEmpty TLZero alias) (MkTCEnv rs fl) ≡ Right e) × Certified e)
checks rs = Complete.check-stored rs empty ref tt tree
  (level (evalC-reduces EvCLevel) (evalC-reduces (EvCAnn EvCLevel)) , tt)
  (tt , tt , tt) (same refl , (same refl , (same refl , tt)) ,
    (same refl , (same refl , tt)) , (same refl , tt))
  (TyLZero , (1 , (TyLevel , tt) , tt) , tt , same refl , tt)

-- Inference skips the outer casts and checks formation of Level.
@0 infers : (rs : Singleton sig) → Σ[ n ∈ Fuel ] (∀ fl → n ≤F fl →
  Σ[ e ∈ (CtxEmpty ⊢ TLZero ∶ levelType) ]
  (runTCM (inferType CtxEmpty TLZero) (MkTCEnv rs fl) ≡ Right (levelType , e)) ×
  (Certified e × Chain CtxEmpty levelType alias))
infers rs = Complete.infer-stored rs empty ref tt tree tt tt (same refl , tt)
  (TyLZero , (1 , (TyLevel , tt) , tt) , tt , same refl , tt)

open import Agda.Core.Metatheory.CoreSubjectReduction using (ReducesTo-refl-Pi)

-- The codomain refers to the bound type. Comparing differently named
-- binders exercises renameTopType in the converter.
opaque
  unfolding ScopeThings RScope
  private
    @0 k : Sort mempty
    k = funSort (sucSort levelSort) levelSort

    @0 dep : Name → Type mempty
    dep x = El k (TPi QOmega x (sortType levelSort) (El levelSort (TVar (⟨ x ⟩ inHere))))

    @0 dep-wf : WfType CtxEmpty (dep "X")
    dep-wf = TyPi (TyLSuc TyLZero) TyLZero (TyType TyLZero) TyTVar

    @0 dep-tree : Certified dep-wf
    dep-tree =
      let w = attach {Γ = CtxEmpty} (TyType TyLZero)
                (sort-formed {s = sucSort levelSort} (next-kind {s = levelSort} level-kind))
                1 ((TyLevel , tt) , tt)
          v = attach {Γ = CtxExtend CtxEmpty "X" (sortType levelSort)} (TyTVar {x = ⟨ "X" ⟩ inHere})
                (sort-formed {s = levelSort} level-kind) 0 tt
      in attach-pi {Γ = CtxEmpty} {x = "X"} {q = QOmega}
        (TyLSuc TyLZero) TyLZero (TyType TyLZero) TyTVar
        (2 , (TyLevel , tt) , (TyLevel , tt) , tt) (1 , (TyLevel , tt) , tt) w v
        (fun-kind {s = sucSort levelSort} {k = levelSort}
          (next-kind {s = levelSort} level-kind) level-kind)

  @0 dependent-sites : Sites Typed dep-wf
  dependent-sites = typed empty dep-wf (tt , tt , tt , tt) dep-tree

  @0 rename-product : Fragment CtxEmpty (dep "X") (dep "Y")
  rename-product = pi-types {q = QOmega} {x = "X"} {y = "Y"}
    {a = sortType levelSort} {a′ = sortType levelSort}
    {b = El levelSort (TVar (⟨ "X" ⟩ inHere))} {b′ = El levelSort (TVar (⟨ "Y" ⟩ inHere))}
    refl ReducesTo-refl-Pi ReducesTo-refl-Pi (same refl) (same refl)

  @0 renamed : (rs : Singleton sig) → ConvertsGen rs CtxEmpty (dep "X") (dep "Y")
  renamed rs = complete rs rename-product

import Agda.Core.Metatheory.ConversionCompletenessAudit as Old

-- The old counterexample cannot enter the new solver, even before
-- requiring the typed chain. Its right endpoint is a level value.
@0 excluded : Fragment CtxEmpty Old.lhs Old.rhs → ⊥
excluded d with complete (sing sig) d
... | n , h = Old.rejects n (h n n (fLe-refl n) (fLe-refl n))

open import Agda.Core.Metatheory.LevelComparison
open import Agda.Core.Metatheory.ConversionArguments
open import Agda.Core.Metatheory.CoreSubjectReduction using
  (ReducesTo-refl-LZero; ReducesTo-refl-LMax; ReducesTo-refl-LSuc; ReducesTo-refl-Sort)

@0 z : ∀ {@0 α} → Term α
z = TLMax TLZero TLZero

@0 up : ∀ {@0 α} {Γ : Context α} → Below Γ TLZero Zero z
up = bottom ReducesTo-refl-LZero (right-max ReducesTo-refl-LMax (at-zero ReducesTo-refl-LZero))

@0 down : ∀ {@0 α} {Γ : Context α} → Below Γ z Zero TLZero
down = maximum-of ReducesTo-refl-LMax
  (bottom ReducesTo-refl-LZero (at-zero ReducesTo-refl-LZero))
  (bottom ReducesTo-refl-LZero (at-zero ReducesTo-refl-LZero))

@0 raised : SortPath CtxEmpty (sucSort levelSort) (sucSort (STyp z))
raised = types
  (successor ReducesTo-refl-LSuc (bottom ReducesTo-refl-LZero
    (consume ReducesTo-refl-LSuc (left-max ReducesTo-refl-LMax (at-zero ReducesTo-refl-LZero)))))
  (successor ReducesTo-refl-LSuc (maximum-of ReducesTo-refl-LMax
    (bottom ReducesTo-refl-LZero (consume ReducesTo-refl-LSuc (at-zero ReducesTo-refl-LZero)))
    (bottom ReducesTo-refl-LZero (consume ReducesTo-refl-LSuc (at-zero ReducesTo-refl-LZero)))))

@0 level-at-max : Type mempty
level-at-max = El (STyp z) TLevel

@0 at-max : Fragment CtxEmpty levelType level-at-max
at-max = change-sort (same refl) (types up down)

@0 sort-at-max : Fragment CtxEmpty (sortType levelSort) (sortType (STyp z))
sort-at-max = universe {k = levelSort} {l = STyp z} raised (types up down)
  ReducesTo-refl-Sort ReducesTo-refl-Sort

@0 retyped : CtxEmpty ⊢ TLZero ∶ level-at-max
retyped = TyConv TyLZero (CType (CSortTyp LLZero (LLMaxL LLZero LLZero)) CTLevel)

@0 retyped-wf : WfType CtxEmpty level-at-max
retyped-wf = TyConv TyLevel (CType
  (CSortTyp (LLSucL (LLSucBoth LLZero)) (LLSucL (LLMaxL (LLSucBoth LLZero) (LLSucBoth LLZero))))
  (CTSort (CSortTyp LLZero (LLMaxL LLZero LLZero))))

@0 retyped-tree : Certified retyped
retyped-tree =
  let k = fun-kind {Γ = CtxEmpty} {s = levelSort} {k = levelSort} level-kind level-kind
      n , h = base
      m , p = attach retyped-wf (sort-formed {s = STyp z} k) n h
  in attach retyped (m , retyped-wf , p) 1 ((TyLevel , tt) , tt)

@0 check-max : (rs : Singleton sig) → Σ[ n ∈ Fuel ] (∀ fl → n ≤F fl →
  Σ[ e ∈ (CtxEmpty ⊢ TLZero ∶ level-at-max) ]
    (runTCM (checkType CtxEmpty TLZero level-at-max) (MkTCEnv rs fl) ≡ Right e) × Certified e)
check-max rs = Complete.check-stored rs empty retyped tt retyped-tree (at-max , tt) tt (sort-at-max , tt)
  (TyLMax TyLZero TyLZero , (2 , (TyLevel , tt) , ((TyLevel , tt) , tt) , (TyLevel , tt) , tt) ,
    (tt , tt) , same refl , (same refl , tt) , (same refl , tt))

opaque
  unfolding ScopeThings RScope
  private
    @0 ctx : Context (mempty ▸ "F")
    ctx = CtxExtend CtxEmpty "F" (El (funSort levelSort (sucSort levelSort))
      (TPi QOmega "l" levelType (sortType levelSort)))

    @0 app : Term (mempty ▸ "F") → Type (mempty ▸ "F")
    app u = El levelSort (TApp (TVar (⟨ "F" ⟩ inHere)) u)

  @0 distinct : synEqType (app TLZero) (app z) ≡ Nothing
  distinct = refl

  @0 neutral-test : (rs : Singleton sig) → ConvertsGen rs ctx (app TLZero) (app z)
  neutral-test rs = complete rs (direct refl
    (apply-path {q = QOmega} {x = "l"} {dom = levelType} {cod = sortType levelSort}
      (variable-path (⟨ "F" ⟩ inHere) refl) ReducesTo-refl-Pi (levels up down)))
