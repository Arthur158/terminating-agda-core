open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Unification
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.WellFormed using (WfType)
open import Agda.Core.TCM.TCM
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.Converter
open import Agda.Core.Checkers.Unifier
open import Agda.Core.Syntax.Weakening

module Agda.Core.Checkers.TypeCheck
    {{@0 globals : Globals}}
    {{@0 sig     : Signature}}
  where

private open module @0 G = Globals globals

private variable
  @0 x  : Name
  @0 α  : Scope Name
  @0 rβ : RScope Name

checkCoerce : ∀ Γ (t : Term α)
            → Σ[ ty ∈ Type α ] Γ ⊢ t ∶ ty
            → (cty : Type α)
            → TCM (Γ ⊢ t ∶ cty)
checkCoerce ctx t (gty , dgty) cty =
  TyConv dgty <$> convertType ctx gty cty
{-# COMPILE AGDA2HS checkCoerce #-}

inferVar : ∀ Γ (x : NameIn α) → TCM (Σ[ t ∈ Type α ] Γ ⊢ TVar x ∶ t)
inferVar ctx x = return $ _ , TyTVar
{-# COMPILE AGDA2HS inferVar #-}

isEmptyTermS : TermS α rβ → Bool
isEmptyTermS ⌈⌉          = True
isEmptyTermS (_ ↦ _ ◂ _) = False
{-# COMPILE AGDA2HS isEmptyTermS #-}

inferTypeF : {{fl : Fuel}} → ∀ (Γ : Context α) u → TCM (Σ[ t ∈ Type α ] Γ ⊢ u ∶ t)
checkTypeF : {{fl : Fuel}} → ∀ (Γ : Context α) u (ty : Type α) → TCM (Γ ⊢ u ∶ ty)
checkBranchesF : {{fl : Fuel}} → ∀ {d : NameData} {@0 cons : RScope (NameDataCon d)}
                   (Γ : Context α)
                   (rz : Singleton cons)
                   (bs : Branches α d cons)
                   (dt : Datatype d)
                   (ps : TermS α (dataParScope d))
                   (ixs : TermS α (dataIxScope d))
                   (u : Term α)
                   (rt : Type (α ◂▸ dataIxScope d ▸ x))
                 → TCM (TyBranches Γ dt ps ixs u rt bs)

inferAppF : {{fl : Fuel}} → ∀ Γ u v → TCM (Σ[ t ∈ Type α ] Γ ⊢ TApp u v ∶ t)
inferAppF {{fl}} ctx u v = do
  let r = singScope ctx
  El stu tut , gtu ← inferTypeF {{fl}} ctx u
  q , (⟨ x ⟩ ((at , rt) ⟨ rtp ⟩)) ← reduceToPi ctx tut
    "couldn't reduce term to a pi type"
  -- Check the exposed function type before using its domain.
  _ ← checkTypeF {{fl}} ctx (TPi q x at rt) (sortType stu)
  gtv ← checkTypeF {{fl}} ctx v at
  let tytype = substTop r v rt
      gc     = CType CSortRefl (CTRedL rtp CTRefl)
      gtu'   = TyConv {b = El stu (TPi q x at rt)} gtu gc
  return (tytype , TyApp gtu' gtv)
{-# COMPILE AGDA2HS inferAppF #-}

inferCaseF : {{fl : Fuel}} {@0 x : Name} → ∀ Γ d r u bs rt → TCM (Σ[ t ∈ Type α ] Γ ⊢ TCase {x = x} d r u bs rt ∶ t)
inferCaseF {{fl}} {x = x} ctx d rixs u bs rt = do
  El s tu , gtu ← inferTypeF {{fl}} ctx u
  d' , (params , ixs) ⟨ rp ⟩ ← reduceToData ctx tu
    "can't typecheck a case scrutinee with a type that isn't a datatype"
  Erased refl ← convNamesIn d d'
  df ⟨ deq ⟩ ← tcmGetDatatype d
  let ds = instDataSort df params
  ifDec (((propElimOk ds (typeSort rt) bs) == True) ⟨ isEquality (propElimOk ds (typeSort rt) bs) True ⟩)
    (λ where {{pok}} → do
      _ ← checkTypeF {{fl}} ctx (TData d params ixs) (sortType ds)
      cs ← convSorts ctx s ds
      let gtu' : ctx ⊢ u ∶ dataType d ds params ixs
          gtu' = TyConv gtu (CType cs (CTRedL rp CTRefl))
          mctx = caseMotiveCtx ctx d df rixs params x
      grt ← checkTypeF {{fl}} mctx (unType rt) (sortType (typeSort rt))
      cb  ← checkBranchesF {{fl}} ctx (singBranches bs) bs df params ixs u rt
      return (caseReturnType ctx u ixs rt , tyCase' df deq {iRun = rixs} pok grt cb gtu'))
    (tcError "cannot eliminate Prop datatype into Set (non-absurd branches)")
{-# COMPILE AGDA2HS inferCaseF #-}

inferProjF : {{fl : Fuel}} → {rn : NameRec} (Γ : Context α) (recordTerm : Term α) (projFunc : NameProj rn) →
  TCM (Σ[ t ∈ Type α ] Γ ⊢ TProj recordTerm projFunc ∶ t)
inferProjF {{fl}} {rn = rn} ctx recordTerm projFunc = do
  El rsort typeOfRecordTerm , typDerivRecTerm ← inferTypeF {{fl}} ctx recordTerm
  rn' , params ⟨ rp ⟩ ← reduceToRec ctx typeOfRecordTerm
    "cannot type check a projection that is not of a record type"
  ifDec (decIn (proj₂ rn) (proj₂ rn'))
    (λ where {{refl}} → do
      _ ← checkTypeF {{fl}} ctx (TRec rn params) (sortType rsort)
      let coercedTypingDeriv = TyConv typDerivRecTerm (CType CSortRefl (CTRedL rp CTRefl))
      sigRecord ⟨ defeq ⟩ ← tcmGetRecord rn
      let conArgTel = instRecConArgTel sigRecord params
          rfields   = singTel conArgTel
          pty       = projectionType ctx (etaProjTermS rfields (TProj {rn = rn} recordTerm)) sigRecord params projFunc
      ifDec (((propProjOk rsort (typeSort pty)) == True) ⟨ isEquality (propProjOk rsort (typeSort pty)) True ⟩)
        (λ where {{pok}} → return (pty , tyProj' params rfields sigRecord defeq pok coercedTypingDeriv))
        (tcError "cannot project a relevant (Set) field from a Prop record"))
    (tcError "projection on a term that is not of the expected record type")
{-# COMPILE AGDA2HS inferProjF #-}

inferPiF
  : {{fl : Fuel}} → ∀ Γ (q : Qty) (@0 x : Name)
  (a : Type α)
  (b : Type (α ▸ x))
  → TCM (Σ[ ty ∈ Type α ] Γ ⊢ TPi q x a b ∶ ty)
inferPiF {{fl}} ctx q x (El su u) (El sv v) = do
  lu ← checkTypeF {{fl}} ctx (annotationLevel su) levelType
  lv ← checkTypeF {{fl}} (ctx , x ∶ El su u) (annotationLevel sv) levelType
  tu ← checkTypeF {{fl}} ctx u (sortType su)
  tv ← checkTypeF {{fl}} (ctx , x ∶ El su u) v (sortType sv)
  let spi = piSort su sv
  return $ sortType spi , TyPi lu lv tu tv
{-# COMPILE AGDA2HS inferPiF #-}

inferTySortF : {{fl : Fuel}} → ∀ Γ (s : Sort α) → TCM (Σ[ ty ∈ Type α ] Γ ⊢ TSort s ∶ ty)
inferTySortF {{fl}} ctx (STyp l) = do
  dl ← checkTypeF {{fl}} ctx l levelType
  return $ sortType (STyp (TLSuc l)) , TyType dl
inferTySortF {{fl}} ctx (SProp l) = do
  dl ← checkTypeF {{fl}} ctx l levelType
  return $ sortType (STyp (TLSuc l)) , TyProp dl
inferTySortF {{fl}} ctx (SSSet l) = do
  dl ← checkTypeF {{fl}} ctx l levelType
  return $ sortType (SSSet (TLSuc l)) , TySSet dl
inferTySortF ctx (SInf n) =
  return $ sortType (SInf (1 + n)) , TyInf
inferTySortF ctx (SPropInf n) =
  return $ sortType (SInf (1 + n)) , TyPropInf
inferTySortF ctx (SSSetInf n) =
  return $ sortType (SSSetInf (1 + n)) , TySSetInf
{-# COMPILE AGDA2HS inferTySortF #-}

inferLevel : ∀ Γ → TCM (Σ[ ty ∈ Type α ] Γ ⊢ TLevel ∶ ty)
inferLevel _ = return $ sortType levelSort , TyLevel
{-# COMPILE AGDA2HS inferLevel #-}

inferLZero : ∀ Γ → TCM (Σ[ ty ∈ Type α ] Γ ⊢ TLZero ∶ ty)
inferLZero _ = return $ levelType , TyLZero
{-# COMPILE AGDA2HS inferLZero #-}

inferLSucF : {{fl : Fuel}} → ∀ Γ (u : Term α) → TCM (Σ[ ty ∈ Type α ] Γ ⊢ TLSuc u ∶ ty)
inferLSucF {{fl}} ctx u = do
  du ← checkTypeF {{fl}} ctx u levelType
  return $ levelType , TyLSuc du
{-# COMPILE AGDA2HS inferLSucF #-}

inferLMaxF : {{fl : Fuel}} → ∀ Γ (u v : Term α) → TCM (Σ[ ty ∈ Type α ] Γ ⊢ TLMax u v ∶ ty)
inferLMaxF {{fl}} ctx u v = do
  du ← checkTypeF {{fl}} ctx u levelType
  dv ← checkTypeF {{fl}} ctx v levelType
  return $ levelType , TyLMax du dv
{-# COMPILE AGDA2HS inferLMaxF #-}

inferPrimTy : ∀ Γ (pt : PrimType) → TCM (Σ[ ty ∈ Type α ] Γ ⊢ TPrimTy pt ∶ ty)
inferPrimTy _ pt = return $ sortType levelSort , TyPrimTy pt
{-# COMPILE AGDA2HS inferPrimTy #-}

inferLit : ∀ Γ (lit : Literal) → TCM (Σ[ ty ∈ Type α ] Γ ⊢ TLit lit ∶ ty)
inferLit _ lit = return $ El levelSort (TPrimTy (litType lit)) , TyLit lit
{-# COMPILE AGDA2HS inferLit #-}

inferDef : ∀ Γ (f : NameIn defScope)
         → TCM (Σ[ ty ∈ Type α ] Γ ⊢ TDef f ∶ ty)
inferDef ctx f = do
  ty ⟨ eq ⟩ ← tcmGetType f
  return $ ty , tyDef' ty eq
{-# COMPILE AGDA2HS inferDef #-}

checkTermSF : {{fl : Fuel}} → ∀ {@0 α rβ} Γ (t : Telescope α rβ) (s : TermS α rβ) → TCM (Γ ⊢ˢ s ∶ t)
checkTermSF {{fl}} ctx ⌈⌉ t =
  caseTermSNil t (λ where ⦃ refl ⦄ → return TyNil)
checkTermSF {{fl}} {α = α} ctx (ExtendTel {rβ = rβ} _ x ty rest) ts =
  caseTermSCons ts (λ where
    u s ⦃ refl ⦄ → do
      tyx ← checkTypeF {{fl}} ctx u ty
      let r = singScope ctx
          stel : Telescope α rβ
          stel = substTelescope (idSubst r ▹ x ↦ u) rest
      tyrest ← checkTermSF {{fl}} ctx stel s
      return (TyCons tyx tyrest))
{-# COMPILE AGDA2HS checkTermSF #-}

inferDataF : {{fl : Fuel}} → (Γ : Context α) (d : NameData)
           → (pars : TermS α (dataParScope d)) (ixs : TermS α (dataIxScope d))
           → TCM (Σ[ ty ∈ Type α ] Γ ⊢ TData d pars ixs ∶ ty)
inferDataF {{fl}} ctx d pars ixs = do
  dt ⟨ deq ⟩ ← tcmGetDatatype d
  typars ← checkTermSF {{fl}} ctx (instDataParTel dt) pars
  tyixs  ← checkTermSF {{fl}} ctx (instDataIxTel dt pars) ixs
  return (sortType (instDataSort dt pars) , tyData' dt deq typars tyixs)
{-# COMPILE AGDA2HS inferDataF #-}

inferRecF : {{fl : Fuel}} → (Γ : Context α) (rn : NameRec)
          → (pars : TermS α (recParScope rn))
          → TCM (Σ[ ty ∈ Type α ] Γ ⊢ TRec rn pars ∶ ty)
inferRecF {{fl}} ctx rn pars = do
  rt ⟨ defeq ⟩ ← tcmGetRecord rn
  typars ← checkTermSF {{fl}} ctx (instRecParTel rt) pars
  return (sortType (instRecSort rt pars) , tyRec' rt defeq typars)
{-# COMPILE AGDA2HS inferRecF #-}

checkBranchFallback : {{fl : Fuel}} → ∀ {d : NameData} (Γ : Context α)
                    → (c : NameDataCon d) (r : Singleton (dataFieldScope c))
                    → (rhs : Term (α ◂▸ dataFieldScope c))
                    → (dt : Datatype d) (ps : TermS α (dataParScope d))
                    → (ixs : TermS α (dataIxScope d)) (u : Term α)
                    → (rt : Type (α ◂▸ dataIxScope d ▸ x))
                    → TCM (TyBranch Γ dt ps ixs u rt (BBranch (sing c) r rhs))
checkBranchFallback {{fl}} ctx c r rhs dt ps ixs u rt = do
  con ⟨ ceq ⟩ ← tcmGetConstructor c
  let ctx0  = branchCtx ctx con ps
      brRet = branchReturnType ctx c con r ps rt
  if isEmptyTermS ixs
    then (do
      crhs ← checkTypeF {{fl}} ctx0 rhs brRet
      return (tyBBranch' c con ceq {r = r} rhs crhs))
    else (do
      let eqs = branchIndexEq ctx dt con r ps ixs
      out ← unify ctx0 eqs
      case out of λ where
        (UnifySolved ctx' steps) → do
          let tau = unifStepsSubst (singScope ctx0) steps
          crhs ← checkTypeF {{fl}} ctx' (subst tau rhs) (subst tau brRet)
          return (tyBBranchUnify' c con ceq {r = r} rhs steps crhs)
        (UnifyStuck _) → do
          crhs ← checkTypeF {{fl}} ctx0 rhs brRet
          return (tyBBranch' c con ceq {r = r} rhs crhs)
        (UnifyAbsurd _) → do
          crhs ← checkTypeF {{fl}} ctx0 rhs brRet
          return (tyBBranch' c con ceq {r = r} rhs crhs))
{-# COMPILE AGDA2HS checkBranchFallback #-}

checkAbsurdUnify : {{fl : Fuel}} → ∀ {d : NameData} (Γ : Context α)
                 → (c : NameDataCon d) (r : Singleton (dataFieldScope c))
                 → (dt : Datatype d) (ps : TermS α (dataParScope d))
                 → (ixs : TermS α (dataIxScope d)) (u : Term α)
                 → (rt : Type (α ◂▸ dataIxScope d ▸ x))
                 → TCM (TyBranch Γ dt ps ixs u rt (BAbsurd (sing c) r))
checkAbsurdUnify {{fl}} ctx c r dt ps ixs u rt = do
  con ⟨ ceq ⟩ ← tcmGetConstructor c
  let ctx0 = branchCtx ctx con ps
      eqs  = branchIndexEq ctx dt con r ps ixs
  out ← unify ctx0 eqs
  case out of λ where
    (UnifyAbsurd stops) → return (tyBAbsurd' c con ceq {r = r} stops)
    (UnifySolved _ _)   → tcError "absurd branch is actually reachable (index unification succeeded!)"
    (UnifyStuck err)    → tcError ("cannot prove absurd branch impossible: " <> err)
{-# COMPILE AGDA2HS checkAbsurdUnify #-}

checkBranchF : {{fl : Fuel}} → ∀ {d : NameData} {@0 con : NameDataCon d} (Γ : Context α)
                 (bs : Branch α con)
                 (dt : Datatype d)
                 (ps : TermS α (dataParScope d))
                 (ixs : TermS α (dataIxScope d))
                 (u : Term α)
                 (rt : Type (α ◂▸ dataIxScope d ▸ x))
             → TCM (TyBranch Γ dt ps ixs u rt bs)
checkBranchF {{fl}} {d = d} ctx (BBranch (sing c) r rhs) dt ps ixs u rt = do
  -- Fast path: if scrutinee `u` reduces to `TDataCon c args₀` (e.g. forced/lazy split
  -- after outer indexed unification!), apply ι-subject reduction `TyBBranchRed` directly!
  ur ← reduceTo ctx u
  case ur of λ where
    (TDataCon {d = d'} c0 args0 ⟨ ru ⟩) →
      ifDec (decNamesIn d d')
        (λ where {{refl}} → (ifDec (decNamesInR c0 c)
                              (λ where {{refl}} → do
                                let subRhs = subst (extSubst (idSubst (singScope ctx)) args0) rhs
                                crhs ← checkTypeF {{fl}} ctx subRhs (caseReturnType ctx u ixs rt)
                                return (tyBBranchRed' c {r = r} rhs ru crhs))
                              (checkBranchFallback {{fl}} ctx c r rhs dt ps ixs u rt)))
        (checkBranchFallback {{fl}} ctx c r rhs dt ps ixs u rt)
    _ → checkBranchFallback {{fl}} ctx c r rhs dt ps ixs u rt
checkBranchF {{fl}} {d = d} ctx (BAbsurd (sing c) r) dt ps ixs u rt = do
  -- First check if scrutinee `u` itself reduces to a DIFFERENT constructor `c0 ≠ c`!
  ur ← reduceTo ctx u
  case ur of λ where
    (TDataCon {d = d'} c0 _ ⟨ ru ⟩) →
      ifDec (decNamesIn d d')
        (λ where {{refl}} → (ifDec (decNamesInR c0 c)
                              (λ where {{refl}} → tcError "absurd branch matches reduced scrutinee constructor!")
                              (λ where {{neq}} → return (tyBAbsurdRed' c {r = r} c0 ru neq))))
        (checkAbsurdUnify ctx c r dt ps ixs u rt)
    _ → checkAbsurdUnify ctx c r dt ps ixs u rt
{-# COMPILE AGDA2HS checkBranchF #-}

checkBranchesF {{fl}} {d = d} ctx (sing cons) bs dt ps ixs u rt =
  caseRScope cons
    (λ where {{refl}} → caseBsNil bs (λ where {{refl}} → return TyBsNil))
    (λ ch ct → λ where
      {{refl}} → caseBsCons bs (λ bh bt → λ where
        {{refl}} → TyBsCons <$> checkBranchF {{fl}} {d = d} ctx bh dt ps ixs u rt
                            <*> checkBranchesF {{fl}} ctx (singBranches bt) bt dt ps ixs u rt))
{-# COMPILE AGDA2HS checkBranchesF #-}

checkDataConF : {{fl : Fuel}} → ∀ Γ
            {d : NameData}
            (c : NameDataCon d)
            (cargs : TermS α (dataFieldScope c))
            (ty : Type α)
          → TCM (Γ ⊢ TDataCon c cargs ∶ ty)
checkDataConF {{fl}} ctx {d = d} c cargs (El s ty) = do
  d' , (params , ixs) ⟨ rp ⟩ ← reduceToData ctx ty
    "can't typecheck a constructor TDataCon with a type that isn't a TData"
  ifDec (decIn (proj₂ d) (proj₂ d'))
    (λ where {{refl}} → do
        dt ⟨ dteq ⟩ ← tcmGetDatatype d
        con ⟨ ceq ⟩ ← tcmGetConstructor c
        let ctel  = instConIndTel con params
            ctype = dataConstructorType dt con params cargs
        _ ← checkTermSF {{fl}} ctx (instDataParTel dt) params
        tySubst ← checkTermSF {{fl}} ctx ctel cargs
        checkCoerce ctx (TDataCon c cargs) (ctype , tyDataCon' dt dteq con ceq tySubst) (El s ty))
    (tcError "datatypes not convertible")
{-# COMPILE AGDA2HS checkDataConF #-}

checkRecConF : {{fl : Fuel}} → ∀ Γ
           (rn : NameRec)
           (cargs : TermS α (recFieldScope rn))
           (ty : Type α)
         → TCM (Γ ⊢ TRecCon rn cargs ∶ ty)
checkRecConF {{fl}} ctx rn cargs (El s ty) = do
  rn' , params ⟨ rp ⟩ ← reduceToRec ctx ty
    "can't typecheck a record constructor TRecCon with a type that isn't a TRec"
  ifDec (decIn (proj₂ rn) (proj₂ rn'))
    (λ where {{refl}} → do
      rec ⟨ receq ⟩ ← tcmGetRecord rn
      let ctel  = instRecConArgTel rec params
          ctype = recordConstructorType rec params
      _ ← checkTermSF {{fl}} ctx (instRecParTel rec) params
      tySubst ← checkTermSF {{fl}} ctx ctel cargs
      checkCoerce ctx (TRecCon rn cargs) (ctype , tyRecCon' rec receq tySubst) (El s ty))
    (tcError "record types not convertible")
{-# COMPILE AGDA2HS checkRecConF #-}

checkLambdaF : {{fl : Fuel}} → ∀ Γ (@0 x : Name)
               (u : Term (α ▸ x))
               (ty : Type α)
               → TCM (Γ ⊢ TLam x u ∶ ty)
checkLambdaF {{fl}} ctx x u (El s ty) = do
  let r = singScope ctx
  q , (⟨ y ⟩ ((tu , tv) ⟨ rtp ⟩)) ← reduceToPi ctx ty
    "couldn't reduce a term to a pi type"
  let tv' = renameTopType r tv
  _ ← checkTypeF {{fl}} ctx (unType tu) (sortType (typeSort tu))
  _ ← checkTypeF {{fl}} (ctx , x ∶ tu) (unType tv') (sortType (typeSort tv'))
  d ← checkTypeF {{fl}} (ctx , x ∶ tu) u tv'
  let sp = piSort (typeSort tu) (typeSort tv')
  cs ← convSorts ctx sp s
  let gc = CType cs (CTRedR rtp (CTPi {q = q} CTypeRefl CTypeRefl))
  return $ TyConv (TyLam {q = q} d) gc
{-# COMPILE AGDA2HS checkLambdaF #-}

inferLetF : {{fl : Fuel}} → ∀ Γ (@0 x : Name)
            (u : Term α)
            (v : Term (α ▸ x))
            → TCM (Σ[ ty ∈ Type α ] Γ ⊢ TLet x u v ∶ ty)
inferLetF {{fl}} ctx x u v = do
  tu , dtu ← inferTypeF {{fl}} ctx u
  _ ← checkTypeF {{fl}} ctx (unType tu) (sortType (typeSort tu))
  tv , dtv ← inferTypeF {{fl}} (CtxLet ctx x u tu) v
  _ ← checkTypeF {{fl}} (CtxLet ctx x u tu) (unType tv) (sortType (typeSort tv))
  return (substTop (singScope ctx) u tv , TyLet dtu dtv)
{-# COMPILE AGDA2HS inferLetF #-}

checkLetF : {{fl : Fuel}} → ∀ Γ (@0 x : Name)
            (u : Term α)
            (v : Term (α ▸ x))
            (ty : Type α)
            → TCM (Γ ⊢ TLet x u v ∶ ty)
checkLetF {{fl}} ctx x u v ty = do
  tu , dtu ← inferTypeF {{fl}} ctx u
  _ ← checkTypeF {{fl}} ctx (unType tu) (sortType (typeSort tu))
  let r = singScope ctx
      wty = weakenType (subBindDrop subRefl) ty
  dtv ← checkTypeF {{fl}} (CtxLet ctx x u tu) v wty
  checkCoerce ctx (TLet x u v) (substTop r u wty , TyLet dtu dtv) ty
{-# COMPILE AGDA2HS checkLetF #-}

checkTypeF {{None}} _ _ _ = tcError "typechecker out of fuel"
checkTypeF {{More {{fl}}}} ctx (TVar x) ty = do
  tvar ← inferVar ctx x
  checkCoerce ctx (TVar x) tvar ty
checkTypeF {{More {{fl}}}} ctx (TDef d) ty = do
  tdef ← inferDef ctx d
  checkCoerce ctx (TDef d) tdef ty
checkTypeF {{More {{fl}}}} ctx (TData d ps is) ty = do
  tdef ← inferDataF {{fl}} ctx d ps is
  checkCoerce ctx (TData d ps is) tdef ty
checkTypeF {{More {{fl}}}} ctx (TRec rn pars) ty = do
  trec ← inferRecF {{fl}} ctx rn pars
  checkCoerce ctx (TRec rn pars) trec ty
checkTypeF {{More {{fl}}}} ctx (TDataCon c x) ty = checkDataConF {{fl}} ctx c x ty
checkTypeF {{More {{fl}}}} ctx (TRecCon rec x) ty = checkRecConF {{fl}} ctx rec x ty
checkTypeF {{More {{fl}}}} ctx (TLam x te) ty = checkLambdaF {{fl}} ctx x te ty
checkTypeF {{More {{fl}}}} ctx (TApp u e) ty = do
  tapp ← inferAppF {{fl}} ctx u e
  checkCoerce ctx (TApp u e) tapp ty
checkTypeF {{More {{fl}}}} ctx (TCase d r u bs rt) ty = do
  tapp ← inferCaseF {{fl}} ctx d r u bs rt
  checkCoerce ctx (TCase d r u bs rt) tapp ty
checkTypeF {{More {{fl}}}} ctx (TProj rt projFunc) ty = do
  tproj ← inferProjF {{fl}} ctx rt projFunc
  checkCoerce ctx (TProj rt projFunc) tproj ty
checkTypeF {{More {{fl}}}} ctx (TPi q x tu tv) ty = do
  tpi ← inferPiF {{fl}} ctx q x tu tv
  checkCoerce ctx (TPi q x tu tv) tpi ty
checkTypeF {{More {{fl}}}} ctx (TSort s) ty = do
  tts ← inferTySortF {{fl}} ctx s
  checkCoerce ctx (TSort s) tts ty
checkTypeF {{More {{fl}}}} ctx TLevel ty = do
  tl ← inferLevel ctx
  checkCoerce ctx TLevel tl ty
checkTypeF {{More {{fl}}}} ctx TLZero ty = do
  tz ← inferLZero ctx
  checkCoerce ctx TLZero tz ty
checkTypeF {{More {{fl}}}} ctx (TLSuc u) ty = do
  ts ← inferLSucF {{fl}} ctx u
  checkCoerce ctx (TLSuc u) ts ty
checkTypeF {{More {{fl}}}} ctx (TLMax u v) ty = do
  tm ← inferLMaxF {{fl}} ctx u v
  checkCoerce ctx (TLMax u v) tm ty
checkTypeF {{More {{fl}}}} ctx (TPrimTy pt) ty = do
  tp ← inferPrimTy ctx pt
  checkCoerce ctx (TPrimTy pt) tp ty
checkTypeF {{More {{fl}}}} ctx (TLit lit) ty = do
  tl ← inferLit ctx lit
  checkCoerce ctx (TLit lit) tl ty
checkTypeF {{More {{fl}}}} ctx (TLet x u v) ty = checkLetF {{fl}} ctx x u v ty
checkTypeF {{More {{fl}}}} ctx (TAnn u t) ty = do
  dl ← checkTypeF {{fl}} ctx (annotationLevel (typeSort t)) levelType
  wt ← checkTypeF {{fl}} ctx (unType t) (sortType (typeSort t))
  ct ← TyAnn dl wt <$> checkTypeF {{fl}} ctx u t
  checkCoerce ctx (TAnn u t) (t , ct) ty
{-# COMPILE AGDA2HS checkTypeF #-}

inferTypeF {{None}} _ _ = tcError "typechecker out of fuel"
inferTypeF {{More {{fl}}}} ctx (TVar x) = inferVar ctx x
inferTypeF {{More {{fl}}}} ctx (TDef d) = inferDef ctx d
inferTypeF {{More {{fl}}}} ctx (TData d ps is) = inferDataF {{fl}} ctx d ps is
inferTypeF {{More {{fl}}}} ctx (TRec rn pars) = inferRecF {{fl}} ctx rn pars
inferTypeF {{More {{fl}}}} ctx (TDataCon c x) = tcError "non inferrable: can't infer the type of a data constructor"
inferTypeF {{More {{fl}}}} ctx (TRecCon recname argsTermS) = tcError "non inferrable: can't infer type of record constructor"
inferTypeF {{More {{fl}}}} ctx (TLam x te) = tcError "non inferrable: can't infer the type of a lambda"
inferTypeF {{More {{fl}}}} ctx (TApp u e) = inferAppF {{fl}} ctx u e
inferTypeF {{More {{fl}}}} ctx (TCase d r u bs rt) = inferCaseF {{fl}} ctx d r u bs rt
inferTypeF {{More {{fl}}}} ctx (TProj rt projFunc) = inferProjF {{fl}} ctx rt projFunc
inferTypeF {{More {{fl}}}} ctx (TPi q x a b) = inferPiF {{fl}} ctx q x a b
inferTypeF {{More {{fl}}}} ctx (TSort s) = inferTySortF {{fl}} ctx s
inferTypeF {{More {{fl}}}} ctx TLevel = inferLevel ctx
inferTypeF {{More {{fl}}}} ctx TLZero = inferLZero ctx
inferTypeF {{More {{fl}}}} ctx (TLSuc u) = inferLSucF {{fl}} ctx u
inferTypeF {{More {{fl}}}} ctx (TLMax u v) = inferLMaxF {{fl}} ctx u v
inferTypeF {{More {{fl}}}} ctx (TPrimTy pt) = inferPrimTy ctx pt
inferTypeF {{More {{fl}}}} ctx (TLit lit) = inferLit ctx lit
inferTypeF {{More {{fl}}}} ctx (TLet x u v) = inferLetF {{fl}} ctx x u v
inferTypeF {{More {{fl}}}} ctx (TAnn u t) = do
  dl ← checkTypeF {{fl}} ctx (annotationLevel (typeSort t)) levelType
  wt ← checkTypeF {{fl}} ctx (unType t) (sortType (typeSort t))
  (_,_) t <$> (TyAnn dl wt <$> checkTypeF {{fl}} ctx u t)
{-# COMPILE AGDA2HS inferTypeF #-}

-- Public callers can supply a type directly, without a TAnn node.
-- Check the sort index before conversion can discard any of its syntax.
checkFormationF : {{fl : Fuel}} → (Γ : Context α) (a : Type α) → TCM (WfType Γ a)
checkFormationF {{fl}} ctx a = do
  _ ← checkTypeF {{fl}} ctx (annotationLevel (typeSort a)) levelType
  checkTypeF {{fl}} ctx (unType a) (sortType (typeSort a))
{-# COMPILE AGDA2HS checkFormationF #-}

-- | Public top-level entry points (pulling `Fuel` from `TCEnv`).
-- The fuel-indexed workers handle individual premises. Public entry
-- points also establish formation of the requested or inferred type.
checkRegular : ∀ (Γ : Context α) u (ty : Type α) → TCM ((Γ ⊢ u ∶ ty) × WfType Γ ty)
checkRegular ctx u ty = do
  I {{fl}} ← tcmFuel
  wf ← checkFormationF {{fl}} ctx ty
  d ← checkTypeF {{fl}} ctx u ty
  return (d , wf)
{-# COMPILE AGDA2HS checkRegular #-}

checkType : ∀ (Γ : Context α) u (ty : Type α) → TCM (Γ ⊢ u ∶ ty)
checkType ctx u ty = fst <$> checkRegular ctx u ty
{-# COMPILE AGDA2HS checkType #-}

inferRegular : ∀ (Γ : Context α) u → TCM (Σ[ t ∈ Type α ] ((Γ ⊢ u ∶ t) × WfType Γ t))
inferRegular ctx u = do
  I {{fl}} ← tcmFuel
  ty , d ← inferTypeF {{fl}} ctx u
  wf ← checkFormationF {{fl}} ctx ty
  return (ty , d , wf)
{-# COMPILE AGDA2HS inferRegular #-}

inferType : ∀ (Γ : Context α) u → TCM (Σ[ t ∈ Type α ] Γ ⊢ u ∶ t)
inferType ctx u = do
  ty , d , _ ← inferRegular ctx u
  return (ty , d)
{-# COMPILE AGDA2HS inferType #-}

checkTermS : ∀ {@0 α rβ} (Γ : Context α) (t : Telescope α rβ) (s : TermS α rβ) → TCM (Γ ⊢ˢ s ∶ t)
checkTermS ctx t s = do
  I {{fl}} ← tcmFuel
  checkTermSF {{fl}} ctx t s
{-# COMPILE AGDA2HS checkTermS #-}

inferSort : (Γ : Context α) (t : Term α) → TCM (Σ[ s ∈ Sort α ] Γ ⊢ t ∶ sortType s)
inferSort ctx t = do
  El su st , dt ← inferType ctx t
  s ⟨ rp ⟩ ← reduceToSort ctx st "couldn't reduce a term to a sort"
  cs ← convSorts ctx su (sucSort s)
  let cp = CType cs (CTRedL rp CTRefl)
  return $ s , TyConv dt cp
{-# COMPILE AGDA2HS inferSort #-}
