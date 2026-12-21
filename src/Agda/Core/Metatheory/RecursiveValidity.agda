{-# OPTIONS --erasure #-}

-- Local obligations on the raw derivation, with no common depth bound.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.WellFormed using (WfType)

open import Agda.Core.Rules.Intrinsic

open import Agda.Core.Metatheory.IntrinsicSubstitution using (Formed)
open import Agda.Core.Metatheory.IntrinsicFormation using (formation)
open import Agda.Core.Metatheory.IntrinsicInversion using (Spine)
open import Agda.Core.Metatheory.CheckerCoverage using (attach)
import Agda.Core.Metatheory.IntrinsicDepth as H

module Agda.Core.Metatheory.RecursiveValidity
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u : Term α
  @0 a : Type α


-- The raw rules omit these premises. All other typing premises are
-- traversed directly, including casts, branch bodies and motives.
@0 Hidden : Γ ⊢ u ∶ a → Set
Hidden {Γ = Γ} (TyLam {a = dom} _) = Formed Γ dom
Hidden {Γ = Γ} (TyDataCon {d = d} {pars = ps} _) = Spine Γ ps (instDataParTel (sigData sig d))
Hidden {Γ = Γ} (TyRecCon {rn = r} {pars = ps} _) = Spine Γ ps (instRecParTel (sigRecs sig r))
Hidden _ = ⊤

@0 Property : Set₁
Property = ∀ {@0 α} {Γ : Context α} {u a} → Γ ⊢ u ∶ a → Set

@0 Local : Property
Local {Γ = Γ} {a = a} t = Formed Γ a × Hidden t

@0 Every : Property → Γ ⊢ u ∶ a → Set
@0 Premises : Property → Γ ⊢ u ∶ a → Set
@0 OnFields : ∀ {@0 r} {Γ : Context α} {us : TermS α r} {tel} → Property → Γ ⊢ˢ us ∶ tel → Set
@0 OnBranches : ∀ {@0 d : NameData} {@0 cs : RScope (NameDataCon d)} {@0 x : Name}
  {Γ : Context α} {dt : Datatype d} {ps ixs u} {rt : Type (α ◂▸ dataIxScope d ▸ x)}
  {bs : Branches α d cs} → Property → TyBranches Γ dt ps ixs u rt bs → Set
@0 OnBranch : ∀ {@0 d : NameData} {@0 c : NameDataCon d} {@0 x : Name}
  {Γ : Context α} {dt : Datatype d} {ps ixs u} {rt : Type (α ◂▸ dataIxScope d ▸ x)}
  {b : Branch α c} → Property → TyBranch Γ dt ps ixs u rt b → Set

Every P t = P t × Premises P t
Premises P TyTVar = ⊤
Premises P TyDef = ⊤
Premises P (TyData p i) = OnFields P p × OnFields P i
Premises P (TyRec p) = OnFields P p
Premises P (TyDataCon args) = OnFields P args
Premises P (TyRecCon args) = OnFields P args
Premises P (TyLam t) = Every P t
Premises P (TyApp f v) = Every P f × Every P v
Premises P (TyCase _ m bs v) = Every P m × (OnBranches P bs × Every P v)
Premises P (TyProj _ _ t) = Every P t
Premises P (TyPi l k t v) = Every P l × (Every P k × (Every P t × Every P v))
Premises P (TyType l) = Every P l
Premises P (TyProp l) = Every P l
Premises P (TySSet l) = Every P l
Premises P TyInf = ⊤
Premises P TyPropInf = ⊤
Premises P TySSetInf = ⊤
Premises P TyLevel = ⊤
Premises P TyLZero = ⊤
Premises P (TyLSuc l) = Every P l
Premises P (TyLMax l k) = Every P l × Every P k
Premises P (TyPrimTy _) = ⊤
Premises P (TyLit _) = ⊤
Premises P (TyLet t v) = Every P t × Every P v
Premises P (TyAnn l w t) = Every P l × (Every P w × Every P t)
Premises P (TyConv t _) = Every P t

OnFields P TyNil = ⊤
OnFields P (TyCons t ts) = Every P t × OnFields P ts
OnBranches P TyBsNil = ⊤
OnBranches P (TyBsCons b bs) = OnBranch P b × OnBranches P bs
OnBranch P (TyBBranch _ _ t) = Every P t
OnBranch P (TyBBranchUnify _ _ _ t) = Every P t
OnBranch P (TyBBranchRed _ _ _ t) = Every P t
OnBranch P (TyBAbsurd _ _) = ⊤
OnBranch P (TyBAbsurdRed _ _ _ _) = ⊤


-- Any property extractable from one certified node is inherited at
-- every explicit typing premise of the very same derivation.
module Traverse (@0 P : Property)
  (@0 get : ∀ {@0 α} {Γ : Context α} {u a} (d : Γ ⊢ u ∶ a) → Certified d → P d) where

  @0 read-term : (t : Γ ⊢ u ∶ a) → ∀ n → Tree n t → Every P t
  @0 read-kids : (t : Γ ⊢ u ∶ a) → ∀ n → Children n t → Premises P t
  @0 read-args : ∀ {@0 r} {Γ : Context α} {us : TermS α r} {tel} → (t : Γ ⊢ˢ us ∶ tel) → ∀ n → Fields n t → OnFields P t
  @0 read-cases : ∀ {@0 d : NameData} {@0 cs : RScope (NameDataCon d)} {@0 x : Name}
    {Γ : Context α} {dt : Datatype d} {ps ixs u} {rt : Type (α ◂▸ dataIxScope d ▸ x)}
    {bs : Branches α d cs} → (t : TyBranches Γ dt ps ixs u rt bs) → ∀ n → BranchesOK n t → OnBranches P t
  @0 read-arm : ∀ {@0 d : NameData} {@0 c : NameDataCon d} {@0 x : Name}
    {Γ : Context α} {dt : Datatype d} {ps ixs u} {rt : Type (α ◂▸ dataIxScope d ▸ x)}
    {b : Branch α c} → (t : TyBranch Γ dt ps ixs u rt b) → ∀ n → BranchOK n t → OnBranch P t

  read-term t (suc n) p = get t (suc n , p) , read-kids t n (snd p)
  read-kids TyTVar n x = tt
  read-kids TyDef n x = tt
  read-kids (TyData p i) n (x , y) = read-args p n x , read-args i n y
  read-kids (TyRec p) n x = read-args p n x
  read-kids {Γ = Γ} (TyDataCon {d = d} {pars = ps} args) n (_ , y) = read-args args n y
  read-kids {Γ = Γ} (TyRecCon {rn = r} {pars = ps} args) n (_ , y) = read-args args n y
  read-kids {Γ = Γ} (TyLam {a = dom} t) n (_ , y) = read-term t n y
  read-kids (TyApp f v) n (x , y) = read-term f n x , read-term v n y
  read-kids (TyCase _ m bs v) n (x , y , z) = read-term m n x , read-cases bs n y , read-term v n z
  read-kids (TyProj _ _ t) n x = read-term t n x
  read-kids (TyPi l k t v) n (a , b , x , y) = read-term l n a , read-term k n b , read-term t n x , read-term v n y
  read-kids (TyType l) n x = read-term l n x
  read-kids (TyProp l) n x = read-term l n x
  read-kids (TySSet l) n x = read-term l n x
  read-kids TyInf n x = tt
  read-kids TyPropInf n x = tt
  read-kids TySSetInf n x = tt
  read-kids TyLevel n x = tt
  read-kids TyLZero n x = tt
  read-kids (TyLSuc l) n x = read-term l n x
  read-kids (TyLMax l k) n (x , y) = read-term l n x , read-term k n y
  read-kids (TyPrimTy _) n x = tt
  read-kids (TyLit _) n x = tt
  read-kids (TyLet t v) n (x , y) = read-term t n x , read-term v n y
  read-kids (TyAnn l w t) n (z , x , y) = read-term l n z , read-term w n x , read-term t n y
  read-kids (TyConv t _) n x = read-term t n x
  read-args TyNil n x = tt
  read-args (TyCons t ts) n (x , y) = read-term t n x , read-args ts n y
  read-cases TyBsNil n x = tt
  read-cases (TyBsCons b bs) n (x , y) = read-arm b n x , read-cases bs n y
  read-arm (TyBBranch _ _ t) n x = read-term t n x
  read-arm (TyBBranchUnify _ _ _ t) n x = read-term t n x
  read-arm (TyBBranchRed _ _ _ t) n x = read-term t n x
  read-arm (TyBAbsurd _ _) n x = tt
  read-arm (TyBAbsurdRed _ _ _ _) n x = tt

@0 hidden : (t : Γ ⊢ u ∶ a) → ∀ n → Children n t → Hidden t
hidden (TyLam _) n (w , _) = n , w
hidden (TyDataCon _) n ((p , h) , _) = p , n , h
hidden (TyRecCon _) n ((p , h) , _) = p , n , h
hidden TyTVar n _ = tt
hidden TyDef n _ = tt
hidden (TyData p i) n _ = tt
hidden (TyRec p) n _ = tt
hidden (TyApp f v) n _ = tt
hidden (TyCase _ m bs v) n _ = tt
hidden (TyProj _ _ t) n _ = tt
hidden (TyPi l k t v) n _ = tt
hidden (TyType l) n _ = tt
hidden (TyProp l) n _ = tt
hidden (TySSet l) n _ = tt
hidden TyInf n _ = tt
hidden TyPropInf n _ = tt
hidden TySSetInf n _ = tt
hidden TyLevel n _ = tt
hidden TyLZero n _ = tt
hidden (TyLSuc l) n _ = tt
hidden (TyLMax l k) n _ = tt
hidden (TyPrimTy _) n _ = tt
hidden (TyLit _) n _ = tt
hidden (TyLet t v) n _ = tt
hidden (TyAnn l w t) n _ = tt
hidden (TyConv t _) n _ = tt

@0 local : (t : Γ ⊢ u ∶ a) → Certified t → Local t
local t (suc n , w , h) = (n , w) , hidden t n h

@0 necessary : (t : Γ ⊢ u ∶ a) → Certified t → Every Local t
necessary t (n , h) = Traverse.read-term Local local t n h

-- Reassemble independently bounded witnesses. Only siblings need
-- alignment. Going up a typing rule costs one additional layer.
private
  @0 pair : ∀ {A B : Nat → Set} →
    (∀ {n m} → H.Fits n m → A n → A m) →
    (∀ {n m} → H.Fits n m → B n → B m) →
    (Σ[ n ∈ Nat ] A n) → (Σ[ m ∈ Nat ] B m) →
    Σ[ k ∈ Nat ] (A k × B k)
  pair f g (n , x) (m , y) with H.merge n m
  ... | k , l , r = k , f l x , g r y

@0 build-term : (t : Γ ⊢ u ∶ a) → Every Local t → Certified t
@0 build-kids : (t : Γ ⊢ u ∶ a) → Hidden t → Premises Local t → Σ[ n ∈ Nat ] Children n t
@0 build-args : ∀ {@0 r} {Γ : Context α} {us : TermS α r} {tel} → (t : Γ ⊢ˢ us ∶ tel) → OnFields Local t → Σ[ n ∈ Nat ] Fields n t
@0 build-cases : ∀ {@0 d : NameData} {@0 cs : RScope (NameDataCon d)} {@0 x : Name}
  {Γ : Context α} {dt : Datatype d} {ps ixs u} {rt : Type (α ◂▸ dataIxScope d ▸ x)}
  {bs : Branches α d cs} → (t : TyBranches Γ dt ps ixs u rt bs) → OnBranches Local t → Σ[ n ∈ Nat ] BranchesOK n t
@0 build-arm : ∀ {@0 d : NameData} {@0 c : NameDataCon d} {@0 x : Name}
  {Γ : Context α} {dt : Datatype d} {ps ixs u} {rt : Type (α ◂▸ dataIxScope d ▸ x)}
  {b : Branch α c} → (t : TyBranch Γ dt ps ixs u rt b) → OnBranch Local t → Σ[ n ∈ Nat ] BranchOK n t

build-term t ((w , h) , p) with build-kids t h p
... | n , q = attach t w n q
build-kids TyTVar _ x = 0 , tt
build-kids TyDef _ x = 0 , tt
build-kids (TyData p i) _ (x , y) = pair (λ h → H.fields h p) (λ h → H.fields h i) (build-args p x) (build-args i y)
build-kids (TyRec p) _ x = build-args p x
build-kids {Γ = Γ} (TyDataCon {d = d} {pars = ps} args) (p , n , x) y
  with build-args args y
... | m , z with H.merge n m
... | k , i , j = k , (p , H.fields i p x) , H.fields j args z
build-kids {Γ = Γ} (TyRecCon {rn = r} {pars = ps} args) (p , n , x) y
  with build-args args y
... | m , z with H.merge n m
... | k , i , j = k , (p , H.fields i p x) , H.fields j args z
build-kids {Γ = Γ} (TyLam {a = dom} t) (n , w) x with build-term t x
... | m , z with H.merge n m
... | k , i , j = k , H.form i Γ dom w , H.inspect j t z
build-kids (TyApp f v) _ (x , y) = pair (λ h → H.inspect h f) (λ h → H.inspect h v) (build-term f x) (build-term v y)
build-kids (TyCase _ m bs v) _ (x , y , z) = pair (λ h → H.inspect h m)
    (λ h p → H.branches h bs (fst p) , H.inspect h v (snd p))
    (build-term m x)
    (pair (λ h → H.branches h bs) (λ h → H.inspect h v)
      (build-cases bs y) (build-term v z))
build-kids (TyProj _ _ t) _ x = build-term t x
build-kids (TyPi l k t v) _ (a , b , x , y) =
  pair (λ h → H.inspect h l)
    (λ h p → H.inspect h k (fst p) , H.inspect h t (fst (snd p)) , H.inspect h v (snd (snd p)))
    (build-term l a)
    (pair (λ h → H.inspect h k) (λ h p → H.inspect h t (fst p) , H.inspect h v (snd p))
      (build-term k b)
      (pair (λ h → H.inspect h t) (λ h → H.inspect h v) (build-term t x) (build-term v y)))
build-kids (TyType l) _ x = build-term l x
build-kids (TyProp l) _ x = build-term l x
build-kids (TySSet l) _ x = build-term l x
build-kids TyInf _ x = 0 , tt
build-kids TyPropInf _ x = 0 , tt
build-kids TySSetInf _ x = 0 , tt
build-kids TyLevel _ x = 0 , tt
build-kids TyLZero _ x = 0 , tt
build-kids (TyLSuc l) _ x = build-term l x
build-kids (TyLMax l k) _ (x , y) = pair (λ h → H.inspect h l) (λ h → H.inspect h k) (build-term l x) (build-term k y)
build-kids (TyPrimTy _) _ x = 0 , tt
build-kids (TyLit _) _ x = 0 , tt
build-kids (TyLet t v) _ (x , y) = pair (λ h → H.inspect h t) (λ h → H.inspect h v) (build-term t x) (build-term v y)
build-kids (TyAnn l w t) _ (z , x , y) =
  pair (λ h → H.inspect h l) (λ h p → H.inspect h w (fst p) , H.inspect h t (snd p))
    (build-term l z)
    (pair (λ h → H.inspect h w) (λ h → H.inspect h t) (build-term w x) (build-term t y))
build-kids (TyConv t _) _ x = build-term t x
build-args TyNil x = 0 , tt
build-args (TyCons t ts) (x , y) = pair (λ h → H.inspect h t) (λ h → H.fields h ts) (build-term t x) (build-args ts y)
build-cases TyBsNil x = 0 , tt
build-cases (TyBsCons b bs) (x , y) = pair (λ h → H.branch h b) (λ h → H.branches h bs) (build-arm b x) (build-cases bs y)
build-arm (TyBBranch _ _ t) x = build-term t x
build-arm (TyBBranchUnify _ _ _ t) x = build-term t x
build-arm (TyBBranchRed _ _ _ t) x = build-term t x
build-arm (TyBAbsurd _ _) x = 0 , tt
build-arm (TyBAbsurdRed _ _ _ _) x = 0 , tt

-- Bottom-up induction over the explicit premises of a derivation.
-- The step sees the original subtree and all computed child results,
-- even when those children live in different contexts.
module Fold (@0 P Q : Property)
  (@0 step : ∀ {@0 α} {Γ : Context α} {u a} (d : Γ ⊢ u ∶ a) →
    Every P d → Premises Q d → Q d) where

  @0 fold-term : (t : Γ ⊢ u ∶ a) → Every P t → Every Q t
  @0 fold-kids : (t : Γ ⊢ u ∶ a) → Premises P t → Premises Q t
  @0 fold-args : ∀ {@0 r} {Γ : Context α} {us : TermS α r} {tel} → (t : Γ ⊢ˢ us ∶ tel) → OnFields P t → OnFields Q t
  @0 fold-cases : ∀ {@0 d : NameData} {@0 cs : RScope (NameDataCon d)} {@0 x : Name}
    {Γ : Context α} {dt : Datatype d} {ps ixs u} {rt : Type (α ◂▸ dataIxScope d ▸ x)}
    {bs : Branches α d cs} → (t : TyBranches Γ dt ps ixs u rt bs) → OnBranches P t → OnBranches Q t
  @0 fold-arm : ∀ {@0 d : NameData} {@0 c : NameDataCon d} {@0 x : Name}
    {Γ : Context α} {dt : Datatype d} {ps ixs u} {rt : Type (α ◂▸ dataIxScope d ▸ x)}
    {b : Branch α c} → (t : TyBranch Γ dt ps ixs u rt b) → OnBranch P t → OnBranch Q t

  fold-term t p =
    let q = fold-kids t (snd p)
    in step t p q , q
  fold-kids TyTVar x = tt
  fold-kids TyDef x = tt
  fold-kids (TyData p i) (x , y) = fold-args p x , fold-args i y
  fold-kids (TyRec p) x = fold-args p x
  fold-kids {Γ = Γ} (TyDataCon {d = d} {pars = ps} args) y = fold-args args y
  fold-kids {Γ = Γ} (TyRecCon {rn = r} {pars = ps} args) y = fold-args args y
  fold-kids {Γ = Γ} (TyLam {a = dom} t) y = fold-term t y
  fold-kids (TyApp f v) (x , y) = fold-term f x , fold-term v y
  fold-kids (TyCase _ m bs v) (x , y , z) = fold-term m x , fold-cases bs y , fold-term v z
  fold-kids (TyProj _ _ t) x = fold-term t x
  fold-kids (TyPi l k t v) (a , b , x , y) = fold-term l a , fold-term k b , fold-term t x , fold-term v y
  fold-kids (TyType l) x = fold-term l x
  fold-kids (TyProp l) x = fold-term l x
  fold-kids (TySSet l) x = fold-term l x
  fold-kids TyInf x = tt
  fold-kids TyPropInf x = tt
  fold-kids TySSetInf x = tt
  fold-kids TyLevel x = tt
  fold-kids TyLZero x = tt
  fold-kids (TyLSuc l) x = fold-term l x
  fold-kids (TyLMax l k) (x , y) = fold-term l x , fold-term k y
  fold-kids (TyPrimTy _) x = tt
  fold-kids (TyLit _) x = tt
  fold-kids (TyLet t v) (x , y) = fold-term t x , fold-term v y
  fold-kids (TyAnn l w t) (z , x , y) = fold-term l z , fold-term w x , fold-term t y
  fold-kids (TyConv t _) x = fold-term t x
  fold-args TyNil x = tt
  fold-args (TyCons t ts) (x , y) = fold-term t x , fold-args ts y
  fold-cases TyBsNil x = tt
  fold-cases (TyBsCons b bs) (x , y) = fold-arm b x , fold-cases bs y
  fold-arm (TyBBranch _ _ t) x = fold-term t x
  fold-arm (TyBBranchUnify _ _ _ t) x = fold-term t x
  fold-arm (TyBBranchRed _ _ _ t) x = fold-term t x
  fold-arm (TyBAbsurd _ _) x = tt
  fold-arm (TyBAbsurdRed _ _ _ _) x = tt

-- A selector must work for every property. It can project across
-- context changes, but cannot supply a different proof of the same term.
private variable
  @0 β γ : Scope Name
  @0 Δ : Context β
  @0 Θ : Context γ
  @0 v : Term β
  @0 z : Term γ
  @0 b : Type β
  @0 c : Type γ

@0 Select : Γ ⊢ u ∶ a → Δ ⊢ v ∶ b → Set₁
Select t s = (P : Property) → Every P t → P s

@0 root : (t : Γ ⊢ u ∶ a) → Select t t
root t P = fst

-- Select the whole subtree for any property, without first
-- constructing a certified derivation or choosing a common depth.
@0 subtree : {t : Γ ⊢ u ∶ a} {s : Δ ⊢ v ∶ b} →
  Select t s → (P : Property) → Every P t → Every P s
subtree {t = t} pick P h =
  pick (Every P) (Fold.fold-term P (Every P) (λ _ p _ → p) t h)

@0 compose-select : {t : Γ ⊢ u ∶ a} {s : Δ ⊢ v ∶ b} {r : Θ ⊢ z ∶ c} →
  Select t s → Select s r → Select t r
compose-select p q P h = q P (subtree p P h)

@0 extract : {t : Γ ⊢ u ∶ a} {s : Δ ⊢ v ∶ b} →
  Select t s → Certified t → Certified s
extract {t = t} path (n , h) =
  path Certified (Traverse.read-term Certified (λ _ p → p) t n h)

@0 through : {t : Γ ⊢ u ∶ a} {s : Δ ⊢ v ∶ b} {r : Θ ⊢ z ∶ c} →
  Select t s → Select s r → Certified t → Certified r
through p q = extract (compose-select p q)

-- Formation itself has an intrinsic typing proof, including when
-- its result is a universe and the certificate stops at a boundary.
@0 ValidType : (Γ : Context α) → Type α → Set
ValidType Γ a = Σ[ w ∈ WfType Γ a ] Certified w

@0 result-type : (t : Γ ⊢ u ∶ a) → Certified t → ValidType Γ a
result-type {a = a} t h = let f = fst (local t h) in fst (snd f) , formation {a = a} f

@0 at-premise : {t : Γ ⊢ u ∶ a} {s : Δ ⊢ v ∶ b} →
  Select t s → Certified t → ValidType Δ b
at-premise {s = s} p h = result-type s (extract p h)

@0 excludes : {t : Γ ⊢ u ∶ a} {s : Δ ⊢ v ∶ b} →
  Select t s → (WfType Δ b → ⊥) → Certified t → ⊥
excludes p no h = no (fst (at-premise p h))

open import Agda.Core.Checkers.TypeCheck using (checkType; inferType)
open import Agda.Core.TCM.Instances
import Agda.Core.Metatheory.CheckerCoverage as C

@0 checked : C.Checks Γ u a → (env : TCEnv) → ∀ {d} →
  runTCM (checkType Γ u a) env ≡ Right d → Every Local d
checked h env {d} eq = necessary d (C.public-check h env eq)

@0 inferred : C.Covered Γ u → (env : TCEnv) → ∀ {r} →
  runTCM (inferType Γ u) env ≡ Right r → Every Local (snd r)
inferred h env {r} eq = necessary (snd r) (C.public-infer h env eq)
