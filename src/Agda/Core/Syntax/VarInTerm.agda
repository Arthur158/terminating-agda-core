open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax.Term

module Agda.Core.Syntax.VarInTerm
  {{@0 globals : Globals}}
  where

private open module @0 G = Globals globals

private variable
  @0 x  : Name
  @0 α  : Scope Name
  @0 rγ : RScope Name
  @0 d  : NameData
  @0 c  : NameDataCon d
  @0 cs : RScope (NameDataCon d)

opaque
  unfolding Scope
  liftBindListNameIn : List (NameIn (α ▸ x)) → List (NameIn α)
  liftBindListNameIn [] = []
  liftBindListNameIn ((⟨ x ⟩ (Zero ⟨ p ⟩)) ∷ l) = liftBindListNameIn l
  liftBindListNameIn ((⟨ x ⟩ (Suc n ⟨ IsSuc p ⟩)) ∷ l) = < n ⟨ p ⟩ > ∷ (liftBindListNameIn l)
  {-# COMPILE AGDA2HS liftBindListNameIn #-}

  liftListNameIn : Singleton rγ → List (NameIn (α ◂▸ rγ)) → List (NameIn α)
  liftListNameIn _ [] = []
  liftListNameIn {rγ = rγ} rgRun ((⟨ x ⟩ xIn) ∷ l) =
    let @0 γ : Scope Name
        γ = [] ◂▸ rγ
        @0 e : α ◂▸ rγ ≡ γ ++ α
        e = extScopeConcatEmpty _ rγ
        gRun : Singleton γ
        gRun = singExtScope (sing []) rgRun in
          (inJoinCase gRun (subst0 (λ β → _ ∈ β) e xIn)
              (λ xInA → < xInA > ∷ (liftListNameIn rgRun l))
              (λ _ → liftListNameIn rgRun l))
  {-# COMPILE AGDA2HS liftListNameIn #-}

varInTerm : Term α → List (NameIn α)
varInSort : Sort α → List (NameIn α)
varInTermS : TermS α rγ → List (NameIn α)
varInType : Type α → List (NameIn α)
varInBranches : Branches α d cs → List (NameIn α)
varInBranch : Branch α {d = d} c → List (NameIn α)

varInTerm (TVar x) = x ∷ []
varInTerm (TDef d) = []
varInTerm (TData d ps is) = varInTermS is <> (varInTermS ps)
varInTerm (TRec rn ixs)   = varInTermS ixs
varInTerm (TDataCon c vs) = varInTermS vs
varInTerm (TRecCon r vs) = varInTermS vs
varInTerm (TLam x v) = liftBindListNameIn (varInTerm v)
varInTerm (TApp t₀ t₁) = varInTerm t₀ <> (varInTerm t₁)
varInTerm (TProj t x) = varInTerm t
varInTerm (TCase d r u bs m) =
  varInTerm u <>
  (varInBranches bs) <>
  (liftListNameIn r (liftBindListNameIn (varInType m)))
varInTerm (TPi _ x a b) = varInType a <> (liftBindListNameIn (varInType b))
varInTerm (TSort s) = varInSort s
varInTerm TLevel = []
varInTerm TLZero = []
varInTerm (TLSuc l) = varInTerm l
varInTerm (TLMax l1 l2) = varInTerm l1 <> varInTerm l2
varInTerm (TPrimTy _) = []
varInTerm (TLit _) = []
varInTerm (TLet x t t₁) = varInTerm t <> (liftBindListNameIn (varInTerm t₁))
varInTerm (TAnn u t) = varInTerm u <> varInType t

varInSort (STyp l)     = varInTerm l
varInSort (SProp l)    = varInTerm l
varInSort (SSSet l)    = varInTerm l
varInSort (SInf _)     = []
varInSort (SPropInf _) = []
varInSort (SSSetInf _) = []

varInTermS ⌈⌉ = []
varInTermS (x ↦ u ◂ σ) = (varInTerm u) <> (varInTermS σ)

varInType (El s u) = varInSort s <> varInTerm u

varInBranches BsNil = []
varInBranches (BsCons b bs) = varInBranch b <> (varInBranches bs)

varInBranch (BBranch rc r v) = liftListNameIn r (varInTerm v)
varInBranch (BAbsurd _ _)    = []

{-# COMPILE AGDA2HS varInTerm #-}
{-# COMPILE AGDA2HS varInSort #-}
{-# COMPILE AGDA2HS varInTermS #-}
{-# COMPILE AGDA2HS varInType #-}
{-# COMPILE AGDA2HS varInBranches #-}
{-# COMPILE AGDA2HS varInBranch #-}
