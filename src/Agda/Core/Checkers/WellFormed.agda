open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Positivity
open import Agda.Core.Rules.WellFormed
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.Converter
open import Agda.Core.Checkers.TypeCheck
open import Agda.Core.Checkers.Positivity

module Agda.Core.Checkers.WellFormed
    {{@0 globals : Globals}}
    {{@0 sig     : Signature}}
  where

{-# FOREIGN AGDA2HS import Agda.Core.TCM.Instances #-}

private open module @0 G = Globals globals

private variable
  @0 x  : Name
  @0 α  : Scope Name
  @0 rβ : RScope Name

checkWfSort : (Γ : Context α) → (s : Sort α) → TCM (WfSort Γ s)
checkWfSort ctx (STyp l)     = WfSortTyp  <$> checkType ctx l levelType
checkWfSort ctx (SProp l)    = WfSortProp <$> checkType ctx l levelType
checkWfSort ctx (SSSet l)    = WfSortSSet <$> checkType ctx l levelType
checkWfSort _   (SInf _)     = return WfSortInf
checkWfSort _   (SPropInf _) = return WfSortPropInf
checkWfSort _   (SSSetInf _) = return WfSortSSetInf
{-# COMPILE AGDA2HS checkWfSort #-}

checkSortLeq : (Γ : Context α) → (k l : Sort α) → TCM (Γ ⊢ k ≤ˢ l)
checkSortLeq ctx (STyp u)     (STyp v)     = SLeqTyp      <$> checkLevelLeq ctx u v
checkSortLeq ctx (SProp u)    (STyp v)     = SLeqPropTyp  <$> checkLevelLeq ctx u v
checkSortLeq ctx (STyp u)     (SProp v)    = SLeqTypProp  <$> checkLevelLeq ctx u v
checkSortLeq ctx (SProp u)    (SProp v)    = SLeqProp     <$> checkLevelLeq ctx u v
checkSortLeq ctx (STyp u)     (SSSet v)    = SLeqTypSSet  <$> checkLevelLeq ctx u v
checkSortLeq ctx (SProp u)    (SSSet v)    = SLeqPropSSet <$> checkLevelLeq ctx u v
checkSortLeq ctx (SSSet u)    (SSSet v)    = SLeqSSet     <$> checkLevelLeq ctx u v
checkSortLeq _   (STyp _)     (SInf _)     = return SLeqTypInf
checkSortLeq _   (SProp _)    (SInf _)     = return SLeqPropInf1
checkSortLeq _   (STyp _)     (SPropInf _) = return SLeqTypPInf
checkSortLeq _   (SProp _)    (SPropInf _) = return SLeqPropPInf
checkSortLeq _   (STyp _)     (SSSetInf _) = return SLeqTypSInf
checkSortLeq _   (SProp _)    (SSSetInf _) = return SLeqPropSInf
checkSortLeq _   (SSSet _)    (SSSetInf _) = return SLeqSSetSInf
checkSortLeq _   (SInf m)     (SInf n)     =
  ifDec (((m <= n) == True) ⟨ isEquality (m <= n) True ⟩)
    (λ where {{p}} → return (SLeqInf m n p))
    (tcError "Setω universe level too large for datatype/record sort")
checkSortLeq _   (SPropInf m) (SInf n)     =
  ifDec (((m <= n) == True) ⟨ isEquality (m <= n) True ⟩)
    (λ where {{p}} → return (SLeqPInfInf m n p))
    (tcError "Propω universe level too large for datatype/record sort")
checkSortLeq _   (SInf m)     (SPropInf n) =
  ifDec (((m <= n) == True) ⟨ isEquality (m <= n) True ⟩)
    (λ where {{p}} → return (SLeqInfPInf m n p))
    (tcError "Setω universe level too large for Propω datatype/record sort")
checkSortLeq _   (SPropInf m) (SPropInf n) =
  ifDec (((m <= n) == True) ⟨ isEquality (m <= n) True ⟩)
    (λ where {{p}} → return (SLeqPInf m n p))
    (tcError "Propω universe level too large for Propω datatype/record sort")
checkSortLeq _   (SInf m)     (SSSetInf n) =
  ifDec (((m <= n) == True) ⟨ isEquality (m <= n) True ⟩)
    (λ where {{p}} → return (SLeqInfSInf m n p))
    (tcError "Setω universe level too large for SSetω datatype/record sort")
checkSortLeq _   (SPropInf m) (SSSetInf n) =
  ifDec (((m <= n) == True) ⟨ isEquality (m <= n) True ⟩)
    (λ where {{p}} → return (SLeqPInfSInf m n p))
    (tcError "Propω universe level too large for SSetω datatype/record sort")
checkSortLeq _   (SSSetInf m) (SSSetInf n) =
  ifDec (((m <= n) == True) ⟨ isEquality (m <= n) True ⟩)
    (λ where {{p}} → return (SLeqSSetInf m n p))
    (tcError "SSetω universe level too large for SSetω datatype/record sort")
checkSortLeq _   (SSSet _)    _            =
  tcError "strict (SSet) field cannot fit inside a fibrant (Set/Prop) datatype/record"
checkSortLeq _   (SSSetInf _) _            =
  tcError "strict (SSetω) field cannot fit inside a non-SSetω datatype/record"
checkSortLeq _   (SInf _)     _            =
  tcError "Setω field cannot fit inside a finite-level datatype/record"
checkSortLeq _   (SPropInf _) _            =
  tcError "Propω field cannot fit inside a finite-level datatype/record"
{-# COMPILE AGDA2HS checkSortLeq #-}

checkWfType : (Γ : Context α) → (a : Type α) → TCM (WfType Γ a)
checkWfType ctx a = checkType ctx (unType a) (sortType (typeSort a))
{-# COMPILE AGDA2HS checkWfType #-}

checkWfContext : (Γ : Context α) → TCM (WfContext Γ)
checkWfContext CtxEmpty = return WfCtxEmpty
checkWfContext (CtxExtend ctx x a) =
  WfCtxExtend <$> checkWfContext ctx <*> checkWfType ctx a
checkWfContext (CtxLet ctx x u a) =
  WfCtxLet <$> checkWfContext ctx <*> checkWfType ctx a <*> checkType ctx u a
{-# COMPILE AGDA2HS checkWfContext #-}

checkWfTelescope : (Γ : Context α) → (tel : Telescope α rβ) → TCM (WfTelescope Γ tel)
checkWfTelescope ctx EmptyTel = return WfTelEmpty
checkWfTelescope ctx (ExtendTel _ x a rest) =
  WfTelExtend <$> checkWfType ctx a <*> checkWfTelescope (ctx , x ∶ a) rest
{-# COMPILE AGDA2HS checkWfTelescope #-}

checkWfTelescopeBounded : (Γ : Context α) → (k : Sort α) → (isRec : Bool) → (tel : Telescope α rβ)
                        → TCM (WfTelescopeBounded Γ k isRec tel)
checkWfTelescopeBounded ctx k isRec EmptyTel = return WfTelBEmpty
checkWfTelescopeBounded ctx k isRec (ExtendTel _ x a rest) =
  ifDec ((((not isRec || propProjOk k (typeSort a)) == True))
          ⟨ isEquality (not isRec || propProjOk k (typeSort a)) True ⟩)
    (λ where {{pok}} → do
      wfA    ← checkWfType ctx a
      sleq   ← checkSortLeq ctx (typeSort a) k
      wfRest ← checkWfTelescopeBounded (ctx , x ∶ a) (weakenSort (subBindDrop subRefl) k) isRec rest
      return (WfTelBExtend wfA sleq pok wfRest))
    (tcError "relevant (Set) field cannot live inside a Prop record")
{-# COMPILE AGDA2HS checkWfTelescopeBounded #-}

checkWfDatatype : (d : NameData) → TCM (WfDatatype d)
checkWfDatatype d = do
  dt ⟨ deq ⟩ ← tcmGetDatatype d
  wfPars ← checkWfTelescope CtxEmpty (dataParTel dt)
  let ctxPars = addContextTel CtxEmpty (dataParTel dt)
  wfSort ← checkWfSort ctxPars (dataSort dt)
  wfIxs  ← checkWfTelescope ctxPars (dataIxTel dt)
  return (wfDatatype' d dt deq wfPars wfSort wfIxs)
{-# COMPILE AGDA2HS checkWfDatatype #-}

checkWfDataConstructor : (pr : PosRanks) → (d : NameData) → (c : NameDataCon d) → TCM (WfDataConstructor pr {d = d} c)
checkWfDataConstructor pr d c = do
  dt ⟨ deq ⟩   ← tcmGetDatatype d
  con ⟨ ceq ⟩  ← tcmGetConstructor c
  let ctxPars = addContextTel CtxEmpty (dataParTel dt)
      ctxCon  = addContextTel ctxPars (conIndTel con)
      rFields = singTel (conIndTel con)
      ixTel'  = weakenTel (subExtScope rFields subRefl) (dataIxTel dt)
  wfFields ← checkWfTelescopeBounded ctxPars (dataSort dt) False (conIndTel con)
  spFields ← checkSPTelescope pr (dataRank pr d) ctxPars (conIndTel con)
  tyIx     ← checkTermS ctxCon ixTel' (conIx con)
  return (wfDataConstructor' d dt deq c con ceq wfFields spFields tyIx)
{-# COMPILE AGDA2HS checkWfDataConstructor #-}

checkWfRecord : (pr : PosRanks) → (rn : NameRec) → TCM (WfRecord pr rn)
checkWfRecord pr rn = do
  rt ⟨ req ⟩ ← tcmGetRecord rn
  ifDec (((not (recCoinductive rt && recEta rt)) == True)
          ⟨ isEquality (not (recCoinductive rt && recEta rt)) True ⟩)
    (λ where {{coOk}} → do
      wfPars   ← checkWfTelescope CtxEmpty (recParTel rt)
      let ctxPars = addContextTel CtxEmpty (recParTel rt)
      wfSort   ← checkWfSort ctxPars (recSort rt)
      wfFields ← checkWfTelescopeBounded ctxPars (recSort rt) True (recConArgTel rt)
      spFields ← checkSPTelescope pr (recRank pr rn) ctxPars (recConArgTel rt)
      return (wfRecord' rn rt req coOk wfPars wfSort wfFields spFields))
    (tcError "coinductive record cannot have eta-equality")
{-# COMPILE AGDA2HS checkWfRecord #-}

checkWfDef : (f : NameIn defScope) → TCM (WfDef f)
checkWfDef f = do
  ty ⟨ tyeq ⟩   ← tcmGetType f
  defn ⟨ defe ⟩ ← tcmGetDefinition f
  wfTy ← checkWfType CtxEmpty ty
  case defn of λ where
    (FunctionDef body) {{p}} → do
      tyBody ← checkType CtxEmpty body ty
      return (wfFunDef' f ty tyeq body (trans defe p) wfTy tyBody)
    AxiomDef {{p}} →
      return (wfAxiomDef' f ty tyeq (trans defe p) wfTy)
{-# COMPILE AGDA2HS checkWfDef #-}
