open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Syntax.Erased
open import Agda.Core.Reduce
open import Agda.Core.TCM.TCM
open import Agda.Core.TCM.Instances
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.WellFormed using (WfDef; MkWfFunDef; MkWfAxiomDef)
open import Agda.Core.Rules.Erasure
open import Agda.Core.Checkers.Converter
open import Agda.Core.Checkers.TypeCheck

-- | Derivation-producing Certified Erasure & `@0` Quantity Soundness Checker (Agda Core → untyped `λ□`).
--   Produces both the erased `ETerm` and a formal `Erases Γ qenv u e` certificate!
module Agda.Core.Checkers.Erasure
    {{@0 globals : Globals}}
    {{@0 sig     : Signature}}
  where

{-# FOREIGN AGDA2HS import Agda.Core.TCM.Instances #-}

private open module @0 G = Globals globals

private variable
  @0 x      : Name
  @0 α β    : Scope Name
  @0 rβ     : RScope Name
  @0 d      : NameData
  @0 cs     : RScope (NameDataCon d)

-- | Conservative relevant fallback type (`String : Set 0`, inhabited, non-Prop, non-Sort,
--   non-Level) used only when extending `Γ` inside an un-unified GADT/indexed branch where
--   a type family (e.g. `⟦ τ ⟧ᵀ`) cannot reduce to `TPi` without outer index unification.
relevantFallbackTy : Type α
relevantFallbackTy = El (STyp TLZero) (TPrimTy PTString)
{-# COMPILE AGDA2HS relevantFallbackTy #-}

weakenMaybeType : α ⊆ β → Maybe (Type α) → Maybe (Type β)
weakenMaybeType _ Nothing  = Nothing
weakenMaybeType s (Just t) = Just (weakenType s t)
{-# COMPILE AGDA2HS weakenMaybeType #-}

-- Substitution preserves telescope field quantities (erased proof).
@0 telQtysSubst : ∀ {@0 α β rγ} (σ : α ⇒ β) (tel : Telescope α rγ)
                → telQtys (substTelescope σ tel) ≡ telQtys tel
telQtysSubst _ EmptyTel = refl
telQtysSubst σ (ExtendTel q _ _ rest) = cong (q ∷_) (telQtysSubst (liftBindSubst σ) rest)

checkAllAbsurd : {d : NameData} {@0 cs : RScope (NameDataCon d)}
               → (bs : Branches α d cs) → TCM (AllAbsurdBranches d bs)
checkAllAbsurd BsNil = return AAbsNil
checkAllAbsurd (BsCons (BAbsurd (sing _) _) rest) = AAbsCons <$> checkAllAbsurd rest
checkAllAbsurd (BsCons (BBranch _ _ _) _) = tcError "erasure: non-absurd branch on erased scrutinee"
{-# COMPILE AGDA2HS checkAllAbsurd #-}

eraseTermF         : {{fl : Fuel}} → (Γ : Context α) → (qenv : QtyEnv α) → (u : Term α) → (mty : Maybe (Type α))
                   → TCM (Σ[ e ∈ ETerm α ] Erases Γ qenv u e)
eraseWithTypeF     : {{fl : Fuel}} → (Γ : Context α) → (qenv : QtyEnv α) → (u : Term α) → (ty : Type α)
                   → TCM (Σ[ e ∈ ETerm α ] Erases Γ qenv u e)
eraseRelevantF     : {{fl : Fuel}} → (Γ : Context α) → (qenv : QtyEnv α) → (u : Term α) → (mty : Maybe (Type α))
                   → TCM (Σ[ e ∈ ETerm α ] Erases Γ qenv u e)
eraseTermSF        : {{fl : Fuel}} → (Γ : Context α) → (qenv : QtyEnv α) → (us : TermS α rβ) → (tel : Telescope α rβ)
                   → TCM (Σ[ es ∈ List (ETerm α) ] ErasesTermS Γ qenv (telQtys tel) us es)
eraseTermSUntypedF : {{fl : Fuel}} → (Γ : Context α) → (qenv : QtyEnv α) → (qs : List Qty) → (us : TermS α rβ)
                   → TCM (Σ[ es ∈ List (ETerm α) ] ErasesTermS Γ qenv qs us es)
eraseBranchesF     : {{fl : Fuel}} → (Γ : Context α) → (qenv : QtyEnv α) → (d : NameData) → {@0 cs : RScope (NameDataCon d)}
                   → (dt : Datatype d) → (ps : TermS α (dataParScope d))
                   → (m : Type (α ◂▸ dataIxScope d ▸ x)) → (bs : Branches α d cs)
                   → TCM (Σ[ ebs ∈ EBranches α d cs ] ErasesBranches Γ qenv dt ps bs ebs)
eraseForcedBranchF : {{fl : Fuel}} → (Γ : Context α) → (qenv : QtyEnv α) → (d : NameData) → {@0 cs : RScope (NameDataCon d)}
                   → (dt : Datatype d) → (ps : TermS α (dataParScope d))
                   → (m : Type (α ◂▸ dataIxScope d ▸ x)) → (bs : Branches α d cs)
                   → TCM (Σ[ e ∈ ETerm α ] ForcedBranchErased Γ qenv dt ps bs e)

eraseTermSF _ _ us EmptyTel =
  caseTermSNil us (λ where {{refl}} → return ([] , ErNil))
eraseTermSF {{fl}} ctx qenv us (ExtendTel QOmega x a rest) =
  caseTermSCons us (λ u us' → λ where
    {{refl}} → do
      (e , er)   ← eraseTermF {{fl}} ctx qenv u (Just a)
      (es , ers) ← eraseTermSF {{fl}} ctx qenv us' (substTop (singScope ctx) u rest)
      let ers' = subst0 (λ qs → ErasesTermS ctx qenv qs us' es) (telQtysSubst (idSubst (singScope ctx) ▹ x ↦ u) rest) ers
      return ((e ∷ es) , ErCons er ers'))
eraseTermSF {{fl}} ctx qenv us (ExtendTel Q0 x _ rest) =
  caseTermSCons us (λ u us' → λ where
    {{refl}} → do
      (es , ers) ← eraseTermSF {{fl}} ctx qenv us' (substTop (singScope ctx) u rest)
      let ers' = subst0 (λ qs → ErasesTermS ctx qenv qs us' es) (telQtysSubst (idSubst (singScope ctx) ▹ x ↦ u) rest) ers
      return ((EBox ∷ es) , ErCons0 ers'))
{-# COMPILE AGDA2HS eraseTermSF #-}

eraseTermSUntypedF _ _ [] TSNil = return ([] , ErNil)
eraseTermSUntypedF {{fl}} ctx qenv (QOmega ∷ qs) (TSCons u us) = do
  (e , er)   ← eraseTermF {{fl}} ctx qenv u Nothing
  (es , ers) ← eraseTermSUntypedF {{fl}} ctx qenv qs us
  return ((e ∷ es) , ErCons er ers)
eraseTermSUntypedF {{fl}} ctx qenv (Q0 ∷ qs) (TSCons _ us) = do
  (es , ers) ← eraseTermSUntypedF {{fl}} ctx qenv qs us
  return ((EBox ∷ es) , ErCons0 ers)
eraseTermSUntypedF _ _ _ _ = tcError "erasure: field quantity list length mismatch"
{-# COMPILE AGDA2HS eraseTermSUntypedF #-}

eraseBranchesF _ _ _ _ _ _ BsNil = return (EBsNil , ErBsNil)
eraseBranchesF {{fl}} ctx qenv d dt ps m (BsCons (BBranch (sing c) rF rhs) rest) = do
  con ⟨ ceq ⟩ ← tcmGetConstructor c
  let ctxBr   = branchCtx ctx con ps
      qenvBr  = extendQtyEnvList rF (telQtys (conIndTel con)) qenv
      rIx     = singTel (dataIxTel dt)
      conTerm = TDataCon {d = d} c (termSrepeat rF)
      ps'     = weakenTermS (subExtScope rF subRefl) ps
      ixs'    = instConIx con ps' (termSrepeat rF)
      m'      = weakenType (subBindKeep (subExtScopeKeep rIx (subExtScope rF subRefl))) m
      retTy   = substType (SCons (extSubst (idSubst (singScope ctxBr)) ixs') conTerm) m'
  (erhs , drhs) ← eraseTermF {{fl}} ctxBr qenvBr rhs (Just retTy)
  (erest , drest) ← eraseBranchesF {{fl}} ctx qenv d dt ps m rest
  return (EBsCons (EBBranch (sing c) rF erhs) erest , ErBsCons (erBBranch' c con ceq rF drhs) drest)
eraseBranchesF {{fl}} ctx qenv d dt ps m (BsCons (BAbsurd (sing c) rF) rest) = do
  (erest , drest) ← eraseBranchesF {{fl}} ctx qenv d dt ps m rest
  return (EBsCons (EBAbsurd (sing c) rF) erest , ErBsCons (ErBAbsurd c rF) drest)
{-# COMPILE AGDA2HS eraseBranchesF #-}

eraseForcedBranchF _ _ _ _ _ _ BsNil =
  tcError "erasure: no branch found in forced case split"
eraseForcedBranchF {{fl}} ctx qenv d dt ps m (BsCons (BBranch (sing c) rF rhs) rest) = do
  aabs ← checkAllAbsurd rest
  con ⟨ ceq ⟩ ← tcmGetConstructor c
  let ctxBr   = branchCtx ctx con ps
      qenvBr  = extendQtyEnvR rF Q0 qenv
      rIx     = singTel (dataIxTel dt)
      conTerm = TDataCon {d = d} c (termSrepeat rF)
      ps'     = weakenTermS (subExtScope rF subRefl) ps
      ixs'    = instConIx con ps' (termSrepeat rF)
      m'      = weakenType (subBindKeep (subExtScopeKeep rIx (subExtScope rF subRefl))) m
      retTy   = substType (SCons (extSubst (idSubst (singScope ctxBr)) ixs') conTerm) m'
  (erhs , drhs) ← eraseTermF {{fl}} ctxBr qenvBr rhs (Just retTy)
  return (substEBoxes rF erhs , fbHere' c con ceq rF drhs aabs)
eraseForcedBranchF {{fl}} ctx qenv d dt ps m (BsCons (BAbsurd (sing c) rF) rest) = do
  (e , fb) ← eraseForcedBranchF {{fl}} ctx qenv d dt ps m rest
  return (e , FBSkip c rF fb)
{-# COMPILE AGDA2HS eraseForcedBranchF #-}

-- | Helper result for `TApp` head-type inspection so `tryTCM` never swallows `@0` errors in sub-erasure.
data AppInfo {@0 α : Scope Name} (@0 ctx : Context α) (@0 u : Term α) : Set where
  AppPi : (q : Qty) (su : Sort α) (tau : Term α)
          (du : ctx ⊢ u ∶ El su tau)
          {@0 x : Name} (dom : Type α) {@0 cod : Type (α ▸ x)}
          (@0 rpi : ReducesTo ctx tau (TPi q x dom cod))
        → AppInfo ctx u
  AppUnknown : AppInfo ctx u
{-# COMPILE AGDA2HS AppInfo #-}

-- | Structurally erase a computationally relevant term `u` under runtime quantity environment `qenv`.
eraseRelevantF _ qenv (TVar y) _ =
  ifDec (decQty (lookupQtyEnv qenv y) QOmega)
    (λ where {{pq}} → return (EVar y , ErVar y pq))
    (tcError "erasure: @0 erased variable used in computationally relevant position")
eraseRelevantF _ _ (TDef f) _ = do
  q ⟨ qeq ⟩ ← tcmGetDefQty f
  ifDec (decQty q QOmega)
    (λ where {{pq}} → return (EDef f , ErDef f (trans qeq pq)))
    (tcError "erasure: @0 erased definition used in computationally relevant position")
eraseRelevantF _ _ (TLit lit) _ = return (ELit lit , ErLit lit)
eraseRelevantF {{fl}} ctx qenv (TAnn u _) mty = do
  (eu , er) ← eraseTermF {{fl}} ctx qenv u mty
  return (eu , ErAnn er)
eraseRelevantF {{fl}} ctx qenv (TLam x body) (Just ty) = do
  mPi ← tryTCM
    (do pi ← reduceToPi ctx (unType ty) "erasure: lambda does not have Pi type"
        return (Just pi))
    (return Nothing)
  case mPi of λ where
    (Just (q , (⟨ _ ⟩ ((dom , cod) ⟨ _ ⟩)))) → do
      let cod' = renameTopType (singScope ctx) cod
      (eb , erb) ← eraseTermF {{fl}} (ctx , x ∶ dom) (QEExtend q qenv) body (Just cod')
      return (ELam x eb , ErLam q {dom = dom} erb)
    Nothing → do
      let dom = relevantFallbackTy
      (eb , erb) ← eraseTermF {{fl}} (ctx , x ∶ dom) (QEExtend QOmega qenv) body Nothing
      return (ELam x eb , ErLam QOmega {dom = dom} erb)
eraseRelevantF {{fl}} ctx qenv (TLam x body) Nothing = do
  let dom = relevantFallbackTy
  (eb , erb) ← eraseTermF {{fl}} (ctx , x ∶ dom) (QEExtend QOmega qenv) body Nothing
  return (ELam x eb , ErLam QOmega {dom = dom} erb)
eraseRelevantF {{fl}} ctx qenv (TDataCon {d = d} c us) (Just ty) = do
  con ⟨ ceq ⟩ ← tcmGetConstructor c
  mPars ← tryTCM
    (do d' , (pars , _) ⟨ _ ⟩ ← reduceToData ctx (unType ty) "erasure: data constructor does not have datatype type"
        Erased refl ← convNamesIn d d'
        return (Just pars))
    (return Nothing)
  case mPars of λ where
    (Just pars) → do
      (es , ers) ← eraseTermSF {{fl}} ctx qenv us (instConIndTel con pars)
      let ers' = subst0 (λ qs → ErasesTermS ctx qenv qs us es) (telQtysSubst (extSubst ⌈⌉ pars) (conIndTel con)) ers
      return (ECon d c es , erDataCon' d c con ceq ers')
    Nothing → do
      (es , ers) ← eraseTermSUntypedF {{fl}} ctx qenv (telQtys (conIndTel con)) us
      return (ECon d c es , erDataCon' d c con ceq ers)
eraseRelevantF {{fl}} ctx qenv (TDataCon {d = d} c us) Nothing = do
  con ⟨ ceq ⟩ ← tcmGetConstructor c
  (es , ers) ← eraseTermSUntypedF {{fl}} ctx qenv (telQtys (conIndTel con)) us
  return (ECon d c es , erDataCon' d c con ceq ers)
eraseRelevantF {{fl}} ctx qenv (TRecCon rn us) (Just ty) = do
  rt ⟨ req ⟩ ← tcmGetRecord rn
  mPars ← tryTCM
    (do rn' , pars ⟨ _ ⟩ ← reduceToRec ctx (unType ty) "erasure: record constructor does not have record type"
        Erased refl ← convNamesIn rn rn'
        return (Just pars))
    (return Nothing)
  case mPars of λ where
    (Just pars) → do
      (es , ers) ← eraseTermSF {{fl}} ctx qenv us (instRecConArgTel rt pars)
      let ers' = subst0 (λ qs → ErasesTermS ctx qenv qs us es) (telQtysSubst (extSubst ⌈⌉ pars) (recConArgTel rt)) ers
      return (ERecCon rn es , erRecCon' rn rt req ers')
    Nothing → do
      (es , ers) ← eraseTermSUntypedF {{fl}} ctx qenv (telQtys (recConArgTel rt)) us
      return (ERecCon rn es , erRecCon' rn rt req ers)
eraseRelevantF {{fl}} ctx qenv (TRecCon rn us) Nothing = do
  rt ⟨ req ⟩ ← tcmGetRecord rn
  (es , ers) ← eraseTermSUntypedF {{fl}} ctx qenv (telQtys (recConArgTel rt)) us
  return (ERecCon rn es , erRecCon' rn rt req ers)
eraseRelevantF {{fl}} ctx qenv (TApp u v) _ = do
  info ← tryTCM
    (do El su tau , du ← inferType ctx u
        q , (⟨ _ ⟩ ((dom , _) ⟨ rpi ⟩)) ← reduceToPi ctx tau "erasure: application head does not have Pi type"
        return (AppPi q su tau du dom rpi))
    (return AppUnknown)
  case info of λ where
    (AppPi Q0 su tau du _ rpi) → do
      (eu , eru) ← eraseTermF {{fl}} ctx qenv u (Just (El su tau))
      return (EApp eu EBox , ErApp0 du rpi eru)
    (AppPi QOmega su tau _ dom _) → do
      (eu , eru) ← eraseTermF {{fl}} ctx qenv u (Just (El su tau))
      (ev , erv) ← eraseTermF {{fl}} ctx qenv v (Just dom)
      return (EApp eu ev , ErApp eru erv)
    AppUnknown → do
      (eu , eru) ← eraseTermF {{fl}} ctx qenv u Nothing
      (ev , erv) ← eraseTermF {{fl}} ctx qenv v Nothing
      return (EApp eu ev , ErApp eru erv)
eraseRelevantF {{fl}} ctx qenv (TProj {rn = rn} u f) _ = do
  rt ⟨ req ⟩ ← tcmGetRecord rn
  ifDec (decQty (telQtyAt (recConArgTel rt) f) QOmega)
    (λ where
      {{pq}} → do
        mtu ← tryTCM (do tu , _ ← inferType ctx u; return (Just tu)) (return Nothing)
        (eu , eru) ← eraseTermF {{fl}} ctx qenv u mtu
        return (EProj rn eu (value (proj₂ f)) , erProj' f rt req pq eru))
    (tcError "erasure: cannot project @0 erased record field in computationally relevant position")
eraseRelevantF {{fl}} ctx qenv (TCase d r u bs m) _ = do
  tu , _ ← inferType ctx u
  d' , (pars , _) ⟨ _ ⟩ ← reduceToData ctx (unType tu) "erasure: case scrutinee does not have datatype type"
  Erased refl ← convNamesIn d d'
  dt ⟨ deq ⟩ ← tcmGetDatatype d
  mScrut ← tryTCM
    (do res ← eraseTermF {{fl}} ctx qenv u (Just tu)
        return (Just res))
    (return Nothing)
  case mScrut of λ where
    (Just (eu , eru)) → do
      (ebs , erbs) ← eraseBranchesF {{fl}} ctx qenv d dt pars m bs
      return (ECase d eu ebs , erCase' d dt deq eru erbs)
    Nothing → do
      mAbs ← tryTCM (do aabs ← checkAllAbsurd bs; return (Just aabs)) (return Nothing)
      case mAbs of λ where
        (Just aabs) → return (EBox , ErCaseEmpty d aabs)
        Nothing → do
          (e , fb) ← eraseForcedBranchF {{fl}} ctx qenv d dt pars m bs
          return (e , erCaseForced' d dt deq fb)
eraseRelevantF {{fl}} ctx qenv (TLet x u v) mty = do
  mtu ← tryTCM (do tu , _ ← inferType ctx u; return (Just tu)) (return Nothing)
  let tu   = case mtu of λ where
               (Just t) → t
               Nothing  → relevantFallbackTy
      mty' = weakenMaybeType (subBindDrop subRefl) mty
  mEu ← tryTCM (do res ← eraseTermF {{fl}} ctx qenv u mtu; return (Just res)) (return Nothing)
  case mEu of λ where
    (Just (eu , eru)) → do
      (ev , erv) ← eraseTermF {{fl}} (CtxLet ctx x u tu) (QEExtend QOmega qenv) v mty'
      return (ELet x eu ev , ErLet {ty = tu} eru erv)
    Nothing → do
      (ev , erv) ← eraseTermF {{fl}} (CtxLet ctx x u tu) (QEExtend Q0 qenv) v mty'
      return (ELet x EBox ev , ErLet0 {ty = tu} erv)
eraseRelevantF _ _ _ _ =
  tcError "erasure: non-computational type/level term encountered in relevant position"
{-# COMPILE AGDA2HS eraseRelevantF #-}

eraseWithTypeF {{fl}} ctx qenv u (El s ta) =
  ifDec ((isPropSort s == True) ⟨ isEquality (isPropSort s) True ⟩)
    (λ where {{isP}} → tryTCM (do du ← checkType ctx u (El s ta); return (EBox , ErBoxProp du isP))
                              (eraseRelevantF {{fl}} ctx qenv u (Just (El s ta))))
    (do ta' ⟨ rta ⟩ ← reduceTo ctx ta
        case ta' of λ where
          (TSort l) {{eq}} → tryTCM (do du ← checkType ctx u (El s ta); return (EBox , ErBoxType du (transport (ReducesTo ctx ta) eq rta)))
                                    (eraseRelevantF {{fl}} ctx qenv u (Just (El s ta)))
          TLevel {{eq}}    → tryTCM (do du ← checkType ctx u (El s ta); return (EBox , ErBoxLevel du (transport (ReducesTo ctx ta) eq rta)))
                                    (eraseRelevantF {{fl}} ctx qenv u (Just (El s ta)))
          _                → eraseRelevantF {{fl}} ctx qenv u (Just (El s ta)))
{-# COMPILE AGDA2HS eraseWithTypeF #-}

-- | Main certified erasure & `@0` quantity-soundness entry point: erases `Prop` proofs, types,
--   universe levels, and `@0`-marked terms to `EBox` (`□`), rejecting illegal `@0` leaks!
eraseTermF {{None}} _ _ _ _ = tcError "erasure out of fuel"
eraseTermF {{More {{fl}}}} ctx qenv u (Just ty) = eraseWithTypeF {{fl}} ctx qenv u ty
eraseTermF {{More {{fl}}}} ctx qenv u Nothing = do
  mty ← tryTCM (do ty , _ ← inferType ctx u; return (Just ty)) (return Nothing)
  case mty of λ where
    (Just ty) → eraseWithTypeF {{fl}} ctx qenv u ty
    Nothing   → eraseRelevantF {{fl}} ctx qenv u Nothing
{-# COMPILE AGDA2HS eraseTermF #-}

eraseDef : (f : NameIn defScope) → TCM (Σ[ me ∈ Maybe (ETerm mempty) ] DefErased f me)
eraseDef f = do
  I {{fl}} ← tcmFuel
  ty ⟨ _ ⟩      ← tcmGetType f
  q ⟨ qeq ⟩     ← tcmGetDefQty f
  defn ⟨ deq ⟩  ← tcmGetDefinition f
  case defn of λ where
    (FunctionDef body) {{p}} →
      case q of λ where
        Q0 {{qp}} →
          return (Just EBox , deFun0' f body (trans qeq qp) (trans deq p))
        QOmega {{qp}} → do
          (ebody , er) ← eraseTermF {{fl}} CtxEmpty QEEmpty body (Just ty)
          return (Just ebody , deFun' f body ebody (trans qeq qp) (trans deq p) er)
    AxiomDef {{p}} →
      return (Nothing , deAxiom' f (trans deq p))
{-# COMPILE AGDA2HS eraseDef #-}

-- | Derivation-driven erasure directly from a checked `WfDef f` in `WfFullSignature`:
--   reuses `dBody : CtxEmpty ⊢ body ∶ ty` directly for top-level `Prop`/`Type`/`Level`
--   erasure without re-running `checkType`!
eraseDefFromWf : {@0 f : NameIn defScope} → WfDef f → TCM (Σ[ me ∈ Maybe (ETerm mempty) ] DefErased f me)
eraseDefFromWf (MkWfAxiomDef f eqDef _) =
  return (Nothing , deAxiom' f eqDef)
eraseDefFromWf (MkWfFunDef f body0 eqDef _ dBody) = do
  I {{fl}} ← tcmFuel
  El s ta ⟨ tyeq ⟩ ← tcmGetType f
  q ⟨ qeq ⟩        ← tcmGetDefQty f
  defn ⟨ deq ⟩     ← tcmGetDefinition f
  case defn of λ where
    (FunctionDef body) {{p}} →
      let @0 eqBody : body ≡ body0
          eqBody = funDefInj (trans (sym (trans deq p)) eqDef)
          dBody' : CtxEmpty ⊢ body ∶ El s ta
          dBody' = subst0 (λ b → CtxEmpty ⊢ b ∶ El s ta) (sym eqBody)
                     (subst0 (λ ty → CtxEmpty ⊢ body0 ∶ ty) tyeq dBody)
      in case q of λ where
           Q0 {{qp}} →
             return (Just EBox , deFun0' f body (trans qeq qp) (trans deq p))
           QOmega {{qp}} →
             ifDec ((isPropSort s == True) ⟨ isEquality (isPropSort s) True ⟩)
               (λ where
                 {{isP}} → return (Just EBox , deFun' f body EBox (trans qeq qp) (trans deq p) (ErBoxProp dBody' isP)))
               (do ta' ⟨ rta ⟩ ← reduceTo CtxEmpty ta
                   case ta' of λ where
                     (TSort l) {{eq}} →
                       return (Just EBox , deFun' f body EBox (trans qeq qp) (trans deq p) (ErBoxType dBody' (transport (ReducesTo CtxEmpty ta) eq rta)))
                     TLevel {{eq}} →
                       return (Just EBox , deFun' f body EBox (trans qeq qp) (trans deq p) (ErBoxLevel dBody' (transport (ReducesTo CtxEmpty ta) eq rta)))
                     _ → do
                       (ebody , er) ← eraseTermF {{fl}} CtxEmpty QEEmpty body (Just (El s ta))
                       return (Just ebody , deFun' f body ebody (trans qeq qp) (trans deq p) er))
    AxiomDef {{p}} →
      return (Nothing , deAxiom' f (trans deq p))
  where
    @0 funDefInj : {@0 a b : Term mempty} → FunctionDef a ≡ FunctionDef b → a ≡ b
    funDefInj refl = refl
{-# COMPILE AGDA2HS eraseDefFromWf #-}
