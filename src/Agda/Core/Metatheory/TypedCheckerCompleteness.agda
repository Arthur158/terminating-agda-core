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
open import Agda.Core.Metatheory.IntrinsicFormation using (formation)
open import Agda.Core.Metatheory.CheckerCompleteness
open import Agda.Core.Metatheory.CheckerTransfer using (check-certified; infer-certified)

module Agda.Core.Metatheory.TypedCheckerCompleteness
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 β : RScope Name
  @0 Γ : Context α
  @0 u : Term α
  @0 a b : Type α

-- Require a recursive typing certificate for each declaration, including
-- both the declared type and the value of a let.
data Valid : {@0 α : Scope Name} → Context α → Set where
  empty : Valid CtxEmpty
  extend : ∀ {Γ : Context α} {x a} → Valid Γ → (w : WfType Γ a) → Certified w
    → Valid (CtxExtend Γ x a)
  let-valid : ∀ {Γ : Context α} {x u a} → Valid Γ → (w : WfType Γ a) → Certified w
    → Γ ⊢ⁱ u ∶ a → Valid (CtxLet Γ x u a)

@0 forget : Valid Γ → WfContext Γ
forget empty = WfCtxEmpty
forget (extend g w _) = WfCtxExtend (forget g) w
forget (let-valid g w _ (t , _)) = WfCtxLet (forget g) w t

-- No unrestricted conversion transitivity. Retain every intermediate
-- type so that a solver sees precisely which casts it must compose.
data Chain (Γ : Context α) (a : Type α) : Type α → Set where
  start : Formed Γ a → Chain Γ a a
  step : ∀ {b c} → Chain Γ a b → Γ ⊢ b ≅ᵀ c → Formed Γ c → Chain Γ a c

@0 source : Chain Γ a b → Formed Γ a
source (start w) = w
source (step p _ _) = source p

@0 target : Chain Γ a b → Formed Γ b
target (start w) = w
target (step _ _ w) = w

@0 Typed : Relation
Typed Γ a b = Valid Γ × Chain Γ a b

@0 casts : (d : Γ ⊢ u ∶ a) → Certified d → Chain Γ (synthesis d) a
casts (TyConv t cv) (suc n , w , p) = step (casts t (n , p)) cv (n , w)
casts TyTVar (suc n , w , _) = start (n , w)
casts TyDef (suc n , w , _) = start (n , w)
casts TyLevel (suc n , w , _) = start (n , w)
casts TyLZero (suc n , w , _) = start (n , w)
casts (TyPrimTy _) (suc n , w , _) = start (n , w)
casts (TyLit _) (suc n , w , _) = start (n , w)
casts TyInf (suc n , w , _) = start (n , w)
casts TyPropInf (suc n , w , _) = start (n , w)
casts TySSetInf (suc n , w , _) = start (n , w)
casts (TyLSuc _) (suc n , w , _) = start (n , w)
casts (TyType _) (suc n , w , _) = start (n , w)
casts (TyProp _) (suc n , w , _) = start (n , w)
casts (TySSet _) (suc n , w , _) = start (n , w)
casts (TyRec _) (suc n , w , _) = start (n , w)
casts (TyPi _ _ _ _) (suc n , w , _) = start (n , w)
casts (TyAnn _ _ _) (suc n , w , _) = start (n , w)
casts (TyLMax _ _) (suc n , w , _) = start (n , w)
casts (TyData _ _) (suc n , w , _) = start (n , w)
casts (TyDataCon _) (suc n , w , _) = start (n , w)
casts (TyRecCon _) (suc n , w , _) = start (n , w)
casts (TyLam _) (suc n , w , _) = start (n , w)
casts (TyProj _ _ _) (suc n , w , _) = start (n , w)
casts (TyLet _ _) (suc n , w , _) = start (n , w)
casts (TyApp _ _) (suc n , w , _) = start (n , w)
casts (TyCase _ _ _ _) (suc n , w , _) = start (n , w)

-- Each node contributes exactly the comparison from its synthesized
-- type to its expected type. Inference uses only the child obligations.
@0 typed : Valid Γ → (d : Γ ⊢ u ∶ a) → BidirComplete d → Certified d → Sites Typed d
@0 children : Valid Γ → (d : Γ ⊢ u ∶ a) → BidirComplete d → Certified d → Subsites Typed d
@0 fields : ∀ {Γ : Context α} {us : TermS α β} {tel} → Valid Γ → (d : Γ ⊢ˢ us ∶ tel)
  → BidirCompleteS d → ∀ n → Fields n d → SpineSites Typed d

typed g d b c = (g , casts d c) , children g d b c
fields g TyNil _ _ _ = tt
fields g (TyCons t ts) (b , bs) n (p , ps) = typed g t b (n , p) , fields g ts bs n ps
children g (TyConv d _) b (suc n , _ , p) = children g d b (n , p)
children g (TyData d e) (b , c) (suc n , _ , p , q) = fields g d b n p , fields g e c n q
children g (TyRec d) b (suc n , _ , p) = fields g d b n p
children g TyTVar _ _ = tt
children g TyDef _ _ = tt
children g TyLevel _ _ = tt
children g TyLZero _ _ = tt
children g (TyPrimTy _) _ _ = tt
children g (TyLit _) _ _ = tt
children g TyInf _ _ = tt
children g TyPropInf _ _ = tt
children g TySSetInf _ _ = tt
children g (TyLSuc d) b (suc n , _ , p) = typed g d b (n , p)
children g (TyType d) b (suc n , _ , p) = typed g d b (n , p)
children g (TyProp d) b (suc n , _ , p) = typed g d b (n , p)
children g (TySSet d) b (suc n , _ , p) = typed g d b (n , p)
children g (TyPi l k d e) (a , z , b , c) (suc n , _ , i , j , p , q) =
  typed g l a (n , i) , typed (extend g d (n , p)) k z (n , j) ,
  typed g d b (n , p) , typed (extend g d (n , p)) e c (n , q)
children g (TyAnn l d e) (a , b , c) (suc n , _ , z , p , q) =
  typed g l a (n , z) , typed g d b (n , p) , typed g e c (n , q)
children g (TyLMax d e) (b , c) (suc n , _ , p , q) =
  typed g d b (n , p) , typed g e c (n , q)

-- R describes the fragment a conversion algorithm handles. A solver
-- may rely on context validity and the entire typed chain.
@0 Solver : Singleton sig → Relation → Set
Solver rsig R = ∀ {@0 α} {Γ : Context α} {a b}
  → Valid Γ → Chain Γ a b → R Γ a b → Converts rsig Γ a b

-- The level itself is an ordinary typing premise, so it can use the
-- same solver and the same validity assumptions as the type expression.
@0 LevelReady : Relation → Context α → Sort α → Set
LevelReady R Γ s = Σ[ l ∈ (Γ ⊢ annotationLevel s ∶ levelType) ]
  (Certified l × (BidirComplete l × Sites R l))

module Solve {rsig : Singleton sig} (R : Relation) (solve : Solver rsig R) where
  @0 sites : (d : Γ ⊢ u ∶ a) → Sites Typed d → Sites R d → Sites (Converts rsig) d
  @0 subs : (d : Γ ⊢ u ∶ a) → Subsites Typed d → Subsites R d → Subsites (Converts rsig) d
  @0 spine : ∀ {Γ : Context α} {us : TermS α β} {tel} (d : Γ ⊢ˢ us ∶ tel)
    → SpineSites Typed d → SpineSites R d → SpineSites (Converts rsig) d
  sites d ((g , p) , t) (r , h) = solve g p r , subs d t h
  spine TyNil _ _ = tt
  spine (TyCons d ds) (p , ps) (r , rs) = sites d p r , spine ds ps rs
  subs (TyConv d _) = subs d
  subs (TyData d e) (p , q) (r , s) = spine d p r , spine e q s
  subs (TyRec d) = spine d
  subs TyTVar _ _ = tt
  subs TyDef _ _ = tt
  subs TyLevel _ _ = tt
  subs TyLZero _ _ = tt
  subs (TyPrimTy _) _ _ = tt
  subs (TyLit _) _ _ = tt
  subs TyInf _ _ = tt
  subs TyPropInf _ _ = tt
  subs TySSetInf _ _ = tt
  subs (TyLSuc d) = sites d
  subs (TyType d) = sites d
  subs (TyProp d) = sites d
  subs (TySSet d) = sites d
  subs (TyPi l k d e) (a , b , p , q) (i , j , r , s) = sites l a i , sites k b j , sites d p r , sites e q s
  subs (TyAnn l d e) (o , p , q) (a , r , s) = sites l o a , sites d p r , sites e q s
  subs (TyLMax d e) (p , q) (r , s) = sites d p r , sites e q s

  @0 level-sites : ∀ {s} → Valid Γ → LevelReady R Γ s → LevelSites (Converts rsig) Γ s
  level-sites g (l , c , b , h) = l , sites l (typed g l b c) h

  @0 check : Valid Γ → (d : Γ ⊢ u ∶ a) → BidirComplete d → Certified d → Sites R d
    → (w : WfType Γ a) → BidirComplete w → Certified w → Sites R w
    → LevelReady R Γ (typeSort a)
    → Σ[ n ∈ Fuel ] (∀ fl → n ≤F fl → Σ[ e ∈ (Γ ⊢ u ∶ a) ]
        (runTCM (checkType Γ u a) (MkTCEnv rsig fl) ≡ Right e) × Certified e)
  check {Γ = Γ} {a = a} g d b c r w bw cw rw lev =
    let n , h = checkType-complete {rsig = rsig} Γ d (sites d (typed g d b c) r)
                  (level-sites {s = typeSort a} g lev) w (sites w (typed g w bw cw) rw)
    in n , λ fl le → let e , eq = h fl le
      in e , eq , check-certified (MkTCEnv rsig fl) d b c eq

  @0 infer : Valid Γ → (d : Γ ⊢ u ∶ a) → BidirComplete d → Certified d → Subsites R d
    → (w : WfType Γ (synthesis d)) → BidirComplete w → Certified w → Sites R w
    → LevelReady R Γ (typeSort (synthesis d))
    → Σ[ n ∈ Fuel ] (∀ fl → n ≤F fl → Σ[ e ∈ (Γ ⊢ u ∶ synthesis d) ]
        (runTCM (inferType Γ u) (MkTCEnv rsig fl) ≡ Right (synthesis d , e)) ×
        (Certified e × Chain Γ (synthesis d) a))
  infer {Γ = Γ} g d b c r w bw cw rw lev =
    let n , h = inferType-complete {rsig = rsig} Γ d (subs d (children g d b c) r)
                  (level-sites {s = typeSort (synthesis d)} g lev) w (sites w (typed g w bw cw) rw)
    in n , λ fl le → let e , eq = h fl le
      in e , eq , fst (infer-certified (MkTCEnv rsig fl) d b c eq) , casts d c

  -- When the stored formation is covered, no additional formation
  -- derivation or certificate has to be supplied by the caller.
  @0 check-stored : Valid Γ → (d : Γ ⊢ u ∶ a) → BidirComplete d → (c : Certified d) → Sites R d
    → (let w = fst (snd (formed (d , c)))) → BidirComplete w → Sites R w
    → LevelReady R Γ (typeSort a)
    → Σ[ n ∈ Fuel ] (∀ fl → n ≤F fl → Σ[ e ∈ (Γ ⊢ u ∶ a) ]
        (runTCM (checkType Γ u a) (MkTCEnv rsig fl) ≡ Right e) × Certified e)
  check-stored {a = a} g d b c r bw rw lev =
    let f = formed (d , c) in check g d b c r (fst (snd f)) bw (formation {a = a} f) rw lev

  @0 infer-stored : Valid Γ → (d : Γ ⊢ u ∶ a) → BidirComplete d → (c : Certified d) → Subsites R d
    → (let w = fst (snd (source (casts d c)))) → BidirComplete w → Sites R w
    → LevelReady R Γ (typeSort (synthesis d))
    → Σ[ n ∈ Fuel ] (∀ fl → n ≤F fl → Σ[ e ∈ (Γ ⊢ u ∶ synthesis d) ]
        (runTCM (inferType Γ u) (MkTCEnv rsig fl) ≡ Right (synthesis d , e)) ×
        (Certified e × Chain Γ (synthesis d) a))
  infer-stored g d b c r bw rw lev =
    let f = source (casts d c) in infer g d b c r (fst (snd f)) bw (formation {a = synthesis d} f) rw lev
