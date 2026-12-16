open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Conversion
open import Agda.Core.Reduce
open import Agda.Core.TCM.Instances

module Agda.Core.Checkers.Converter
    {{@0 globals : Globals}}
    {{@0 sig     : Signature}}
  where

-- Workaround for https://github.com/agda/agda2hs/issues/324
{-# FOREIGN AGDA2HS import Agda.Core.TCM.Instances #-}

private open module @0 G = Globals globals

private variable
  @0 x y : Name
  @0 α β : Scope Name
  @0 rβ  : RScope Name

---------------------------------------------------------------------------------------------------
                                       {- Reduction helpers -}
---------------------------------------------------------------------------------------------------

-- Keep the reduction equation explicit so metatheory can transport
-- successful reductions to larger fuel bounds.
reductionResult : (@0 Γ : Context α) (@0 v : Term α) (@0 rs : Singleton sig) (@0 fl : Fuel)
        → (r : Maybe (Term α)) → @0 reduce Γ rs v {{fl}} ≡ r
        → TCM (∃[ t ∈ Term α ] (ReducesTo Γ v t))
reductionResult _ _ _ _ Nothing _ = tcError "not enough fuel to reduce a term"
reductionResult _ _ rs fl (Just u) p = return (u ⟨ ⟨ rs ⟩ (fl ⟨ p ⟩) ⟩)
{-# COMPILE AGDA2HS reductionResult #-}

reduceTo : {@0 α : Scope Name} (Γ : Context α) (v : Term α)
         → TCM (∃[ t ∈ Term α ] (ReducesTo Γ v t))
reduceTo ctx v = do
  (I {{fl}}) ← tcmFuel
  rsig ← tcmSignature
  reductionResult ctx v rsig fl (reduce ctx rsig v) refl
{-# COMPILE AGDA2HS reduceTo #-}

reduceToPi : {@0 α : Scope Name} (Γ : Context α)
           → (v : Term α)
           → String
           → TCM (Σ[ q ∈ Qty ]
                  Σ0[ x ∈ Name ]
                   ∃[ (a , b) ∈ Type α × Type (α ▸ x) ]
                   ReducesTo Γ v (TPi q x a b))
reduceToPi ctx v err = reduceTo ctx v >>= λ where
  (TPi q x a b ⟨ redv ⟩) → return (q , (⟨ x ⟩ ((a , b) ⟨ redv ⟩)))
  _ → tcError err
{-# COMPILE AGDA2HS reduceToPi #-}

reduceToData : {@0 α : Scope Name} (Γ : Context α)
           → (v : Term α)
           → String
           → TCM (Σ[ d ∈ NameIn dataScope ]
                  ∃[ (pars , ixs) ∈ TermS α (dataParScope d) × TermS α (dataIxScope d) ]
                  ReducesTo Γ v (TData d pars ixs))
reduceToData ctx v err = reduceTo ctx v >>= λ where
  (TData d pars ixs ⟨ redv ⟩) → return (d , (pars , ixs) ⟨ redv ⟩)
  _ → tcError err
{-# COMPILE AGDA2HS reduceToData #-}

reduceToRec : {@0 α : Scope Name} (Γ : Context α)
          → (v : Term α)
          → String
          → TCM (Σ[ rn ∈ NameIn recScope ]
                 ∃[ pars ∈ TermS α (recParScope rn) ]
                 ReducesTo Γ v (TRec rn pars))
reduceToRec ctx v err = reduceTo ctx v >>= λ where
  (TRec rn pars ⟨ redv ⟩) → return (rn , pars ⟨ redv ⟩)
  _ → tcError err
{-# COMPILE AGDA2HS reduceToRec #-}

reduceToSort : {@0 α : Scope Name} (Γ : Context α)
           → (v : Term α)
           → String
           → TCM (∃[ s ∈ Sort α ] ReducesTo Γ v (TSort s))
reduceToSort ctx v err = reduceTo ctx v >>= λ where
  (TSort s ⟨ redv ⟩) → return (s ⟨ redv ⟩)
  _ → tcError err
{-# COMPILE AGDA2HS reduceToSort #-}

---------------------------------------------------------------------------------------------------
                                    {- Name & Sort conversion -}
---------------------------------------------------------------------------------------------------

convNamesIn : (x y : NameIn α) → TCM (Erase (x ≡ y))
convNamesIn x y =
  ifEqualNamesIn x y
    (λ where {{refl}} → return (Erased refl))
    (tcError "names not equal")
{-# COMPILE AGDA2HS convNamesIn #-}

convNamesInR : (x y : NameInR rβ) → TCM (Erase (x ≡ y))
convNamesInR x y =
  ifEqualNamesInR x y
    (λ where {{refl}} → return (Erased refl))
    (tcError "names not equal")
{-# COMPILE AGDA2HS convNamesInR #-}

---------------------------------------------------------------------------------------------------
                 {- Proved Syntactic-Equality Fast Path (Iteration 28, zero postulates!) -}
---------------------------------------------------------------------------------------------------

isNeutralHead : Term α → Bool
isNeutralHead (TVar _)          = True
isNeutralHead (TDef _)          = True
isNeutralHead (TApp _ _)        = True
isNeutralHead (TProj _ _)       = True
isNeutralHead (TCase _ _ _ _ _) = True
isNeutralHead _                 = False
{-# COMPILE AGDA2HS isNeutralHead #-}

synEqPrimType : (p1 p2 : PrimType) → Maybe (Erase (p1 ≡ p2))
synEqPrimType PTChar   PTChar   = Just (Erased refl)
synEqPrimType PTString PTString = Just (Erased refl)
synEqPrimType PTWord64 PTWord64 = Just (Erased refl)
synEqPrimType PTFloat  PTFloat  = Just (Erased refl)
synEqPrimType _        _        = Nothing
{-# COMPILE AGDA2HS synEqPrimType #-}

synEqSort  : (s1 s2 : Sort α) → Maybe (Erase (s1 ≡ s2))
synEqType  : (a b : Type α) → Maybe (Erase (a ≡ b))
synEqTerm  : (u v : Term α) → Maybe (Erase (u ≡ v))
synEqTermS : (us vs : TermS α rβ) → Maybe (Erase (us ≡ vs))

synEqSort (STyp u)     (STyp v)     = do Erased refl ← synEqTerm u v; Just (Erased refl)
synEqSort (SProp u)    (SProp v)    = do Erased refl ← synEqTerm u v; Just (Erased refl)
synEqSort (SSSet u)    (SSSet v)    = do Erased refl ← synEqTerm u v; Just (Erased refl)
synEqSort (SInf m)     (SInf n)     =
  ifDec ((m == n) ⟨ isEquality m n ⟩) (λ where {{refl}} → Just (Erased refl)) Nothing
synEqSort (SPropInf m) (SPropInf n) =
  ifDec ((m == n) ⟨ isEquality m n ⟩) (λ where {{refl}} → Just (Erased refl)) Nothing
synEqSort (SSSetInf m) (SSSetInf n) =
  ifDec ((m == n) ⟨ isEquality m n ⟩) (λ where {{refl}} → Just (Erased refl)) Nothing
synEqSort _            _            = Nothing
{-# COMPILE AGDA2HS synEqSort #-}

synEqType (El s1 u1) (El s2 u2) = do
  Erased refl ← synEqSort s1 s2
  Erased refl ← synEqTerm u1 u2
  Just (Erased refl)
{-# COMPILE AGDA2HS synEqType #-}

synEqTerm (TVar x) (TVar y) =
  ifDec (decNamesIn x y) (λ where {{refl}} → Just (Erased refl)) Nothing
synEqTerm (TDef f) (TDef g) =
  ifDec (decNamesIn f g) (λ where {{refl}} → Just (Erased refl)) Nothing
synEqTerm (TData d1 ps1 is1) (TData d2 ps2 is2) =
  ifDec (decNamesIn d1 d2)
    (λ where {{refl}} → do
      Erased refl ← synEqTermS ps1 ps2
      Erased refl ← synEqTermS is1 is2
      Just (Erased refl))
    Nothing
synEqTerm (TRec r1 ps1) (TRec r2 ps2) =
  ifDec (decNamesIn r1 r2)
    (λ where {{refl}} → do
      Erased refl ← synEqTermS ps1 ps2
      Just (Erased refl))
    Nothing
synEqTerm (TDataCon {d = d1} c1 us) (TDataCon {d = d2} c2 vs) =
  ifDec (decNamesIn d1 d2)
    (λ where {{refl}} → ifDec (decNamesInR c1 c2)
                          (λ where {{refl}} → do
                            Erased refl ← synEqTermS us vs
                            Just (Erased refl))
                          Nothing)
    Nothing
synEqTerm (TRecCon r1 us) (TRecCon r2 vs) =
  ifDec (decNamesIn r1 r2)
    (λ where {{refl}} → do
      Erased refl ← synEqTermS us vs
      Just (Erased refl))
    Nothing
synEqTerm (TApp u1 v1) (TApp u2 v2) = do
  Erased refl ← synEqTerm u1 u2
  Erased refl ← synEqTerm v1 v2
  Just (Erased refl)
synEqTerm (TProj {rn = r1} u1 f1) (TProj {rn = r2} u2 f2) =
  ifDec (decNamesIn r1 r2)
    (λ where {{refl}} → ifDec (decNamesInR f1 f2)
                          (λ where {{refl}} → do
                            Erased refl ← synEqTerm u1 u2
                            Just (Erased refl))
                          Nothing)
    Nothing
synEqTerm (TSort s1) (TSort s2) = do
  Erased refl ← synEqSort s1 s2
  Just (Erased refl)
synEqTerm TLevel TLevel = Just (Erased refl)
synEqTerm TLZero TLZero = Just (Erased refl)
synEqTerm (TLSuc u) (TLSuc v) = do
  Erased refl ← synEqTerm u v
  Just (Erased refl)
synEqTerm (TLMax u1 u2) (TLMax v1 v2) = do
  Erased refl ← synEqTerm u1 v1
  Erased refl ← synEqTerm u2 v2
  Just (Erased refl)
synEqTerm (TPrimTy p1) (TPrimTy p2) = do
  Erased refl ← synEqPrimType p1 p2
  Just (Erased refl)
synEqTerm (TAnn u1 t1) (TAnn u2 t2) = do
  Erased refl ← synEqTerm u1 u2
  Erased refl ← synEqType t1 t2
  Just (Erased refl)
synEqTerm _ _ = Nothing
{-# COMPILE AGDA2HS synEqTerm #-}

synEqTermS TSNil vs =
  caseTermSNil vs (λ where {{refl}} → Just (Erased refl))
synEqTermS (TSCons u us) vs =
  caseTermSCons vs (λ v vs' → λ where
    {{refl}} → do
      Erased refl ← synEqTerm u v
      Erased refl ← synEqTermS us vs'
      Just (Erased refl))
{-# COMPILE AGDA2HS synEqTermS #-}

---------------------------------------------------------------------------------------------------
                            {- Mutually recursive conversion checkers -}
---------------------------------------------------------------------------------------------------

checkLevelLeqF : {{fl : Fuel}} → (Γ : Context α) → (u : Term α) → (k : Index) → (v : Term α) → TCM (Γ ⊢ u +[ k ]≤ˡ v)

checkLevelLeqAtom : {{fl : Fuel}} → (Γ : Context α) → (u : Term α) → (k : Index) → (v : Term α) → TCM (Γ ⊢ u +[ k ]≤ˡ v)

convSortsF : {{fl : Fuel}} → (Γ : Context α) → (k l : Sort α) → TCM (Γ ⊢ k ≅ˢ l)

convertTypeCheck : {{fl : Fuel}} → (Γ : Context α) → (a b : Type α) → TCM (Γ ⊢ a ≅ᵀ b)

convertTypeTermCheck : {{fl : Fuel}} → (Γ : Context α) → (u v : Term α) → TCM (Γ ⊢ u ≅ᵀᵐ v)

convertTermCheck : {{fl : Fuel}} → (Γ : Context α) → (u v : Term α) → (a : Type α) → TCM (Γ ⊢ u ≅ v ∶ a)

convertNeutral : {{fl : Fuel}} → (Γ : Context α) → (u v : Term α) → TCM (Σ[ a ∈ Type α ] (Γ ⊢ u ~ v ∶ a))

convertTermSs : {{fl : Fuel}} → (Γ : Context α)
              → (us vs : TermS α rβ)
              → (Δ : Telescope α rβ)
              → TCM (Γ ⊢ˢ us ⇔ vs ∶ Δ)

convertBranches : {{fl : Fuel}} → (Γ : Context α)
                → {d : NameData} {@0 cs : RScope (NameDataCon d)}
                → (rz : Singleton cs)
                → (dt : Datatype d)
                → (ps : TermS α (dataParScope d))
                → (rt : Type (α ◂▸ dataIxScope d ▸ x))
                → (bs bp : Branches α d cs)
                → TCM (ConvBranches Γ dt ps rt bs bp)

---------------------------------------------------------------------------------------------------
                               {- Max-Plus Level & Sort conversion -}
---------------------------------------------------------------------------------------------------

checkLevelLeqAtomWhnf : {{fl : Fuel}} → (Γ : Context α) → (u : Term α) → (k : Index) → (v : Term α) → TCM (Γ ⊢ u +[ k ]≤ˡ v)
checkLevelLeqAtomWhnf {{fl}} ctx u k (TLMax v1 v2) =
  tryTCM
    (LLMaxR1 <$> checkLevelLeqAtom {{fl}} ctx u k v1)
    (LLMaxR2 <$> checkLevelLeqAtom {{fl}} ctx u k v2)
checkLevelLeqAtomWhnf {{fl}} ctx TLZero Zero _ = return LLZero
checkLevelLeqAtomWhnf {{fl}} ctx u (Suc k) (TLSuc v1) =
  LLSucBoth <$> checkLevelLeqAtom {{fl}} ctx u k v1
checkLevelLeqAtomWhnf {{fl}} ctx u Zero (TLSuc v1) =
  LLSucR <$> checkLevelLeqAtom {{fl}} ctx u Zero v1
checkLevelLeqAtomWhnf {{fl}} ctx u Zero v = do
  _ , cn ← convertNeutral {{fl}} ctx u v
  return (LLNeu cn)
checkLevelLeqAtomWhnf _ _ _ _ =
  tcError "level inequality failed"
{-# COMPILE AGDA2HS checkLevelLeqAtomWhnf #-}

checkLevelLeqAtom {{None}} _ _ _ _ = tcError "not enough fuel to check level inequality"
checkLevelLeqAtom {{More {{fl}}}} ctx u k v = do
  v' ⟨ rv ⟩ ← reduceTo ctx v
  LLRedR rv <$> checkLevelLeqAtomWhnf {{fl}} ctx u k v'
{-# COMPILE AGDA2HS checkLevelLeqAtom #-}

checkLevelLeqWhnfL : {{fl : Fuel}} → (Γ : Context α) → (u : Term α) → (k : Index) → (v : Term α) → TCM (Γ ⊢ u +[ k ]≤ˡ v)
checkLevelLeqWhnfL {{fl}} ctx (TLSuc u1) k v =
  LLSucL <$> checkLevelLeqF {{fl}} ctx u1 (Suc k) v
checkLevelLeqWhnfL {{fl}} ctx (TLMax u1 u2) k v =
  LLMaxL <$> checkLevelLeqF {{fl}} ctx u1 k v <*> checkLevelLeqF {{fl}} ctx u2 k v
checkLevelLeqWhnfL {{fl}} ctx u k v =
  checkLevelLeqAtom {{fl}} ctx u k v
{-# COMPILE AGDA2HS checkLevelLeqWhnfL #-}

checkLevelLeqF {{None}} _ _ _ _ = tcError "not enough fuel to check level inequality"
checkLevelLeqF {{More {{fl}}}} ctx u Zero v =
  maybe (do u' ⟨ ru ⟩ ← reduceTo ctx u
            LLRedL ru <$> checkLevelLeqWhnfL {{fl}} ctx u' Zero v)
        (λ where (Erased refl) → return LLRefl)
        (synEqTerm u v)
checkLevelLeqF {{More {{fl}}}} ctx u (Suc k) v = do
  u' ⟨ ru ⟩ ← reduceTo ctx u
  LLRedL ru <$> checkLevelLeqWhnfL {{fl}} ctx u' (Suc k) v
{-# COMPILE AGDA2HS checkLevelLeqF #-}

convSortsSlow : {{fl : Fuel}} → (Γ : Context α) → (k l : Sort α) → TCM (Γ ⊢ k ≅ˢ l)
convSortsSlow {{fl}} ctx (STyp u) (STyp v) =
  CSortTyp <$> checkLevelLeqF {{fl}} ctx u Zero v <*> checkLevelLeqF {{fl}} ctx v Zero u
convSortsSlow {{fl}} ctx (SProp u) (SProp v) =
  CSortProp <$> checkLevelLeqF {{fl}} ctx u Zero v <*> checkLevelLeqF {{fl}} ctx v Zero u
convSortsSlow {{fl}} ctx (SSSet u) (SSSet v) =
  CSortSSet <$> checkLevelLeqF {{fl}} ctx u Zero v <*> checkLevelLeqF {{fl}} ctx v Zero u
convSortsSlow _ (SInf m) (SInf n) =
  ifDec ((m == n) ⟨ isEquality m n ⟩)
    (λ where {{refl}} → return (CSortInf m n refl))
    (tcError "can't convert two different Setω sorts")
convSortsSlow _ (SPropInf m) (SPropInf n) =
  ifDec ((m == n) ⟨ isEquality m n ⟩)
    (λ where {{refl}} → return (CSortPropInf m n refl))
    (tcError "can't convert two different Propω sorts")
convSortsSlow _ (SSSetInf m) (SSSetInf n) =
  ifDec ((m == n) ⟨ isEquality m n ⟩)
    (λ where {{refl}} → return (CSortSSetInf m n refl))
    (tcError "can't convert two different SSetω sorts")
convSortsSlow _ _ _ =
  tcError "can't convert incompatible sorts (Set / Prop / SSet / ω mismatch)"
{-# COMPILE AGDA2HS convSortsSlow #-}

convSortsF {{fl}} ctx k l =
  maybe (convSortsSlow {{fl}} ctx k l) (λ where (Erased refl) → return CSortRefl) (synEqSort k l)
{-# COMPILE AGDA2HS convSortsF #-}

---------------------------------------------------------------------------------------------------
                                    {- Type-term conversion -}
---------------------------------------------------------------------------------------------------

convertTypeTermWhnf : {{fl : Fuel}} → (Γ : Context α) → (u v : Term α) → TCM (Γ ⊢ u ≅ᵀᵐ v)
convertTypeTermWhnf ctx (TSort k) (TSort l) = CTSort <$> convSortsF ctx k l
convertTypeTermWhnf ctx TLevel TLevel = return CTLevel
convertTypeTermWhnf ctx (TPrimTy pt1) (TPrimTy pt2) =
  ifDec ((eqPrimType pt1 pt2 == True) ⟨ isEquality (eqPrimType pt1 pt2) True ⟩)
    (λ where {{p}} → return (CTPrimTy pt1 pt2 p))
    (tcError "primitive types not convertible")
convertTypeTermWhnf ctx (TPi q1 x a b) (TPi q2 y a' b') =
  ifDec (decQty q1 q2)
    (λ where {{refl}} → do
      ca ← convertTypeCheck ctx a a'
      cb ← convertTypeCheck (ctx , x ∶ a) b (renameTopType (singScope ctx) b')
      return (CTPi ca cb))
    (tcError "Pi types have incompatible runtime quantities")
convertTypeTermWhnf ctx (TData d ps is) (TData e qs ks) =
  ifDec (decNamesIn d e)
    (λ where {{refl}} → do
      dt ⟨ deq ⟩ ← tcmGetDatatype d
      cps ← convertTermSs ctx ps qs (instDataParTel dt)
      cis ← convertTermSs ctx is ks (instDataIxTel dt ps)
      return (cTData' d dt deq cps cis))
    (tcError "datatypes not convertible")
convertTypeTermWhnf ctx (TRec rn1 ps1) (TRec rn2 ps2) =
  ifDec (decNamesIn rn1 rn2)
    (λ where {{refl}} → do
      rt ⟨ req ⟩ ← tcmGetRecord rn1
      cps ← convertTermSs ctx ps1 ps2 (instRecParTel rt)
      return (cTRec' rn1 rt req cps))
    (tcError "record types not convertible")
convertTypeTermWhnf ctx u v = do
  _ , c ← convertNeutral ctx u v
  return (CTNeu c)
{-# COMPILE AGDA2HS convertTypeTermWhnf #-}

preferNeutral : {a : Set} → Bool → TCM a → TCM a → TCM a
preferNeutral True first fallback = tryTCM first fallback
preferNeutral False _ fallback = fallback
{-# COMPILE AGDA2HS preferNeutral #-}

convertTypeTermCheck {{None}} _ _ _ =
  tcError "not enough fuel to check type conversion"
convertTypeTermCheck {{More {{fl}}}} ctx u v =
  let fallback = do
        u' ⟨ ru ⟩ ← reduceTo ctx u
        v' ⟨ rv ⟩ ← reduceTo ctx v
        (CTRedL ru ∘ CTRedR rv) <$> convertTypeTermWhnf ctx u' v'
  in maybe (preferNeutral (isNeutralHead u && isNeutralHead v)
             (do _ , c ← convertNeutral ctx u v; return (CTNeu c)) fallback)
           (λ where (Erased refl) → return CTRefl)
           (synEqTerm u v)
{-# COMPILE AGDA2HS convertTypeTermCheck #-}

convertTypeCheck ctx (El sa u) (El sb v) =
  maybe (CType <$> convSortsF ctx sa sb <*> convertTypeTermCheck ctx u v)
        (λ where (Erased refl) → return CTypeRefl)
        (synEqType (El sa u) (El sb v))
{-# COMPILE AGDA2HS convertTypeCheck #-}

---------------------------------------------------------------------------------------------------
                                    {- Typed term conversion -}
---------------------------------------------------------------------------------------------------

convertTermWhnf : {{fl : Fuel}} → (Γ : Context α)
                → (u v : Term α)
                → (sa : Sort α)
                → (ta : Term α)
                → TCM (Γ ⊢ u ≅ v ∶ El sa ta)
convertTermWhnf ctx (TDataCon {d = d1} c1 us) (TDataCon {d = d2} c2 vs) sa (TData d pars ixs) =
  ifDec (decNamesIn d1 d)
    (λ where {{refl}} → do
      ifDec (decNamesIn d2 d)
        (λ where {{refl}} → do
          ifDec (decNamesInR c1 c2)
            (λ where {{refl}} → do
              con ⟨ ceq ⟩ ← tcmGetConstructor c1
              cus ← convertTermSs ctx us vs (instConIndTel con pars)
              return (cDataCon' c1 con ceq cus))
            (tcError "data constructors not convertible"))
        (tcError "second data constructor has wrong datatype"))
    (tcError "first data constructor has wrong datatype")
convertTermWhnf ctx (TRecCon rn1 us) (TRecCon rn2 vs) sa (TRec rn pars) =
  ifDec (decNamesIn rn1 rn)
    (λ where {{refl}} → do
      ifDec (decNamesIn rn2 rn)
        (λ where {{refl}} → do
          rt ⟨ req ⟩ ← tcmGetRecord rn
          cus ← convertTermSs ctx us vs (instRecConArgTel rt pars)
          return (cRecCon' rn rt req cus))
        (tcError "second record constructor has wrong record type"))
    (tcError "first record constructor has wrong record type")
convertTermWhnf ctx (TLit l1) (TLit l2) sa (TPrimTy pt) =
  ifDec ((eqPrimType (litType l1) pt == True) ⟨ isEquality (eqPrimType (litType l1) pt) True ⟩)
    (λ where {{ptEq}} → ifDec ((eqLit l1 l2 == True) ⟨ isEquality (eqLit l1 l2) True ⟩)
                          (λ where {{lEq}} → return (CLit l1 l2 pt ptEq lEq))
                          (tcError "literals not convertible"))
    (tcError "literal type mismatch in conversion")
convertTermWhnf ctx u v sa ta = do
  _ , c ← convertNeutral ctx u v
  return (CNeu c)
{-# COMPILE AGDA2HS convertTermWhnf #-}

convertTermAtWhnfType : {{fl : Fuel}} → (Γ : Context α)
                      → (u v : Term α)
                      → (sa : Sort α)
                      → (ta : Term α)
                      → TCM (Γ ⊢ u ≅ v ∶ El sa ta)
-- Function type: type-directed η-expansion
convertTermAtWhnfType ctx u v sa (TPi _ x dom cod) =
  let w = subBindDrop subRefl
  in  CFunEta <$> convertTermCheck (ctx , x ∶ dom)
                    (TApp (weakenTerm w u) (TVar (⟨ x ⟩ inHere)))
                    (TApp (weakenTerm w v) (TVar (⟨ x ⟩ inHere)))
                    cod
-- Record type: type-directed η-expansion if recEta is True (handles unit records too!)
convertTermAtWhnfType ctx u v sa (TRec rn pars) = do
  rt ⟨ req ⟩ ← tcmGetRecord rn
  ifDec ((recEta rt == True) ⟨ isEquality (recEta rt) True ⟩)
    (λ where {{peta}} → do
      let conArgTel = instRecConArgTel rt pars
          rfields   = singTel conArgTel
      cfields ← convertTermSs ctx
                  (etaProjTermS rfields (TProj {rn = rn} u))
                  (etaProjTermS rfields (TProj {rn = rn} v))
                  conArgTel
      return (cRecEta' rn rfields rt req peta cfields))
    (if isNeutralHead u && isNeutralHead v
      then tryTCM
             (do _ , c ← convertNeutral ctx u v; return (CNeu c))
             (do u' ⟨ ru ⟩ ← reduceTo ctx u
                 v' ⟨ rv ⟩ ← reduceTo ctx v
                 (CRedL ru ∘ CRedR rv) <$> convertTermWhnf ctx u' v' sa (TRec rn pars))
      else do u' ⟨ ru ⟩ ← reduceTo ctx u
              v' ⟨ rv ⟩ ← reduceTo ctx v
              (CRedL ru ∘ CRedR rv) <$> convertTermWhnf ctx u' v' sa (TRec rn pars))
-- Sort: comparing types as terms
convertTermAtWhnfType ctx u v sa (TSort l) =
  CTypeTerm <$> convertTypeTermCheck ctx u v
-- Level: type-directed Max-Plus semiring equality
convertTermAtWhnfType ctx u v sa TLevel =
  CLevel <$> checkLevelLeqF ctx u Zero v <*> checkLevelLeqF ctx v Zero u
-- Datatype or neutral type: try neutral head-match first (if neutral), else reduce u and v to WHNF
convertTermAtWhnfType ctx u v sa ta =
  if isNeutralHead u && isNeutralHead v
    then tryTCM
           (do _ , c ← convertNeutral ctx u v; return (CNeu c))
           (do u' ⟨ ru ⟩ ← reduceTo ctx u
               v' ⟨ rv ⟩ ← reduceTo ctx v
               (CRedL ru ∘ CRedR rv) <$> convertTermWhnf ctx u' v' sa ta)
    else do u' ⟨ ru ⟩ ← reduceTo ctx u
            v' ⟨ rv ⟩ ← reduceTo ctx v
            (CRedL ru ∘ CRedR rv) <$> convertTermWhnf ctx u' v' sa ta
{-# COMPILE AGDA2HS convertTermAtWhnfType #-}

convertTermCheck {{None}} _ _ _ _ =
  tcError "not enough fuel to check term conversion"
convertTermCheck {{More {{fl}}}} ctx u v (El sa ta) =
  ifDec ((isPropSort sa == True) ⟨ isEquality (isPropSort sa) True ⟩)
    (λ where {{p}} → return (CPropIrrel p))
    (maybe (do ta' ⟨ rta ⟩ ← reduceTo ctx ta
               CTyRed rta <$> convertTermAtWhnfType ctx u v sa ta')
           (λ where (Erased refl) → return CRefl)
           (synEqTerm u v))
{-# COMPILE AGDA2HS convertTermCheck #-}

---------------------------------------------------------------------------------------------------
                                    {- Neutral conversion -}
---------------------------------------------------------------------------------------------------

-- Keep lookup equations available for the neutral conversion proof.
neutralLookup : (ctx : Context α) (x : NameIn α) (m : Maybe (Term α))
  → @0 lookupLet ctx (proj₂ x) ≡ m → TCM (Σ[ a ∈ Type α ] (ctx ⊢ TVar x ~ TVar x ∶ a))
neutralLookup ctx x Nothing e = return (lookupVar ctx x , CNVar e)
neutralLookup _ _ (Just _) _ = tcError "neutral conversion: unfold let binding"
{-# COMPILE AGDA2HS neutralLookup #-}

neutralDefinition : (@0 Γ : Context α) (f : NameIn defScope)
  → (ty : Type α) → @0 getType sig f ≡ ty
  → (d : SigDefinition) → @0 getDefinition sig f ≡ d
  → TCM (Σ[ a ∈ Type α ] (Γ ⊢ TDef f ~ TDef f ∶ a))
neutralDefinition Γ f ty teq AxiomDef eq = return (ty , cNDef' {Γ = Γ} {f = f} ty teq (cong defBody eq))
neutralDefinition _ _ _ _ (FunctionDef _) _ = tcError "neutral conversion: unfold definition"
{-# COMPILE AGDA2HS neutralDefinition #-}

convertNeutral {{None}} _ _ _ =
  tcError "not enough fuel to check neutral conversion"
convertNeutral {{More {{fl}}}} ctx (TVar x) (TVar y) = do
  Erased refl ← convNamesIn x y
  neutralLookup ctx x (lookupLet ctx (proj₂ x)) refl
convertNeutral {{More {{fl}}}} ctx (TDef f) (TDef g) = do
  Erased refl ← convNamesIn f g
  ty ⟨ teq ⟩ ← tcmGetType f
  defn ⟨ eq ⟩ ← tcmGetDefinition f
  neutralDefinition ctx f ty teq defn eq
convertNeutral {{More {{fl}}}} ctx (TApp u w) (TApp u' w') = do
  a , cu ← convertNeutral ctx u u'
  _ , (⟨ x ⟩ ((dom , cod) ⟨ ra ⟩)) ← reduceToPi ctx (unType a)
    "neutral application on non-pi type"
  cw ← convertTermCheck ctx w w' dom
  return (substTop (singScope ctx) w cod , CNApp cu ra cw)
convertNeutral {{More {{fl}}}} ctx (TProj {rn = rn1} u f) (TProj {rn = rn2} u' g) =
  ifDec (decNamesIn rn1 rn2)
    (λ where {{refl}} → do
      Erased refl ← convNamesInR f g
      a , cu ← convertNeutral ctx u u'
      rn' , pars ⟨ ra ⟩ ← reduceToRec ctx (unType a)
        "neutral projection on non-record type"
      ifDec (decNamesIn rn1 rn')
        (λ where {{refl}} → do
          rt ⟨ req ⟩ ← tcmGetRecord rn1
          let conArgTel = instRecConArgTel rt pars
              rfields   = singTel conArgTel
              cargs     = etaProjTermS rfields (TProj {rn = rn1} u)
          return (projectionType ctx cargs rt pars f , cNProj' rfields rt req cu ra))
        (tcError "neutral projection record type mismatch"))
    (tcError "projections from different record types")
convertNeutral {{More {{fl}}}} ctx (TCase {x = x} d r1 u bs ms) (TCase {x = y} d' r2 u' bp mp) = do
  Erased refl ← convNamesIn d d'
  a , cu ← convertNeutral ctx u u'
  d'' , (pars , ixs) ⟨ ra ⟩ ← reduceToData ctx (unType a)
    "neutral case scrutinee does not have a datatype"
  ifDec (decNamesIn d d'')
    (λ where {{refl}} → do
      dt ⟨ deq ⟩ ← tcmGetDatatype d
      let mctx = caseMotiveCtx ctx d dt r1 pars x
      cm ← convertTypeCheck mctx ms (renameTopType (singExtScope (singScope ctx) r2) mp)
      cbs ← convertBranches ctx (singBranches bs) dt pars ms bs bp
      return (caseReturnType ctx u ixs ms , cNCase' d dt deq r1 r2 bs bp ms mp cu ra cm cbs))
    (tcError "neutral case datatype mismatch")
convertNeutral {{More {{fl}}}} _ _ _ =
  tcError "terms are not convertible neutrals"
{-# COMPILE AGDA2HS convertNeutral #-}

---------------------------------------------------------------------------------------------------
                              {- Telescopic & Branch conversion -}
---------------------------------------------------------------------------------------------------

convertTermSs ctx us vs ⌈⌉ =
  caseTermSNil us (λ where {{refl}} → caseTermSNil vs (λ where {{refl}} → return CSNil))
convertTermSs ctx us vs (ExtendTel _ x a tel) =
  caseTermSCons us (λ where
    u us0 {{refl}} → caseTermSCons vs (λ where
      v vs0 {{refl}} → do
        ch ← convertTermCheck ctx u v a
        ct ← convertTermSs ctx us0 vs0 (substTelescope (idSubst (singScope ctx) ▹ x ↦ u) tel)
        return (CSCons ch ct)))
{-# COMPILE AGDA2HS convertTermSs #-}

convertBranch : {{fl : Fuel}} → (Γ : Context α)
              → {d : NameData} {@0 c : NameDataCon d}
              → (dt : Datatype d)
              → (ps : TermS α (dataParScope d))
              → (rt : Type (α ◂▸ dataIxScope d ▸ x))
              → (b1 b2 : Branch α c)
              → TCM (ConvBranch Γ dt ps rt b1 b2)
convertBranch ctx dt ps rt (BBranch (sing c) r1 t1) (BBranch rc2 r2 t2) = do
  con ⟨ ceq ⟩ ← tcmGetConstructor c
  ct ← convertTermCheck (branchCtx ctx con ps) t1 t2 (branchReturnType ctx c con r1 ps rt)
  return (cBBranch' c rc2 con ceq r1 r2 t1 t2 ct)
convertBranch ctx dt ps rt (BAbsurd (sing c) r1) (BAbsurd rc2 r2) =
  return (CBAbsurd c rc2 r1 r2)
convertBranch _ _ _ _ _ _ =
  tcError "Cannot convert normal case branch with absurd case branch"
{-# COMPILE AGDA2HS convertBranch #-}

convertBranches ctx (sing cons) dt ps rt bs bp =
  caseRScope cons
    (λ where {{refl}} → caseBsNil bs (λ where {{refl}} → caseBsNil bp (λ where {{refl}} → return CBranchesNil)))
    (λ ch ct → λ where
      {{refl}} → caseBsCons bs (λ bh bt → λ where
        {{refl}} → caseBsCons bp (λ bph bpt → λ where
          {{refl}} → CBranchesCons <$> convertBranch ctx dt ps rt bh bph
                                   <*> convertBranches ctx (singBranches bt) dt ps rt bt bpt)))
{-# COMPILE AGDA2HS convertBranches #-}

---------------------------------------------------------------------------------------------------
                                       {- Public entry points -}
---------------------------------------------------------------------------------------------------

checkLevelLeq : (Γ : Context α) → (u v : Term α) → TCM (Γ ⊢ u +[ Zero ]≤ˡ v)
checkLevelLeq ctx u v = do
  I {{fl}} ← tcmFuel
  checkLevelLeqF {{fl}} ctx u Zero v
{-# COMPILE AGDA2HS checkLevelLeq #-}

convSorts : (Γ : Context α) → (k l : Sort α) → TCM (Γ ⊢ k ≅ˢ l)
convSorts ctx k l = do
  I {{fl}} ← tcmFuel
  convSortsF {{fl}} ctx k l
{-# COMPILE AGDA2HS convSorts #-}

convertType : (Γ : Context α) → (a b : Type α) → TCM (Γ ⊢ a ≅ᵀ b)
convertType ctx a b = do
  I {{fl}} ← tcmFuel
  convertTypeCheck ctx a b
{-# COMPILE AGDA2HS convertType #-}

convertTerm : (Γ : Context α) → (u v : Term α) → (a : Type α) → TCM (Γ ⊢ u ≅ v ∶ a)
convertTerm ctx u v a = do
  I {{fl}} ← tcmFuel
  convertTermCheck ctx u v a
{-# COMPILE AGDA2HS convertTerm #-}
