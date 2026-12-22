{-# OPTIONS --erasure #-}

-- | General call-graph extraction completeness & extraction-coverage duality
-- (C03 Sections 12 & 14).
--
-- Proves UNCONDITIONALLY for EVERY well-scoped signature `sig` (all 20 `Term`
-- constructors, arbitrary applications, spines, cases, lets, annotations, records):
--
--   1. `SizeEnvWidth`: every `SizeRow` in `SizeEnv` and `termSizeRow` has exact
--      length `idxToNat ar`, so every edge emitted by `addHeadCall` satisfies
--      `WellDimEdge maxDefN maxDefDim maxDefDim`.
--   2. `collectTermCallsF-complete`: by structural induction on `termSize t`,
--      `collectTermCallsF` eventually stabilizes to a unique deterministic
--      `List CallEdge` `acc'` (independent of `envFl`), preserving:
--        - `EdgeSub acc acc'` (monotonicity),
--        - `WellDimGraph maxDefN maxDefDim maxDefDim acc'`,
--        - `AcyclicGraph ord acc'` whenever `CallsRespectOrder ord caller t`,
--        - Exact extraction-coverage duality: for ANY `g` with `EdgeSub acc' g`,
--          `checkTermCallsF {{fl}} g ... t` succeeds at the SAME fuel `fl`!
--   3. `collectAllDefCalls-complete`: lifts to the whole signature table,
--      yielding a deterministic `g0` with `EventuallyValue (collectAllDefCalls ...)`
--      and `∀ g*, EdgeSub g0 g* → EventuallyEither (checkAllDefCalls ... g*)`.
--
-- Zero postulates, zero holes, zero unsafe pragmas.
open import Agda.Core.Prelude
open import Haskell.Prim.Maybe using (maybe)
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
open import Agda.Core.TCM.TCM
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.Termination
import Agda.Core.Checkers.ScopeCheck as SC

open import Agda.Core.Metatheory.SignatureEventual
open import Agda.Core.Metatheory.PositivityRelaxation
  using (⊥-elim; AllList; allNil; allCons; listLen; nat-zero-≤; nat-≤-refl; nat-≤-trans;
         nat-<-to-≤; nat-<-to-suc-≤; nat-suc-≤-to-<; nat-<-≤-trans; nat-+-zero; nat-+-suc; nat-+-comm; nat-+-assoc;
         nat-≤-plus-mono)
open import Agda.Core.Metatheory.PositivityGraph using (evVal-bind; evVal-static-bind)
import Agda.Core.Metatheory.AcyclicTerminationCompleteness
import Agda.Core.Metatheory.DefinitionDependencies
import Agda.Core.Metatheory.CallClosureCompleteness

module Agda.Core.Metatheory.CallExtractionCompleteness
    (rs  : RawSignature)
    (sig : Signature {{SC.buildGlobals rs}})
  where

open SC.Scoped rs
private open module @0 G = Globals (SC.buildGlobals rs)
private
  instance
    @0 iGlob : Globals
    iGlob = SC.buildGlobals rs
    iSig : Signature
    iSig = sig

open Agda.Core.Metatheory.AcyclicTerminationCompleteness rs sig
open Agda.Core.Metatheory.DefinitionDependencies rs sig
open Agda.Core.Metatheory.CallClosureCompleteness rs sig

private variable
  @0 α  : Scope Name
  @0 rβ : RScope Name

------------------------------------------------------------------------
-- 1. Nat max, definition-index bounds, and max function arity

maxNat : Nat → Nat → Nat
maxNat a b = if a <= b then b else a

@0 maxNat-≤L : ∀ a b → (a <= maxNat a b) ≡ True
maxNat-≤L a b with bool-dec (a <= b)
... | Right h rewrite h = h
... | Left  h rewrite h = nat-≤-refl a

@0 maxNat-≤R : ∀ a b → (b <= maxNat a b) ≡ True
maxNat-≤R a b with bool-dec (a <= b)
... | Right h rewrite h = nat-≤-refl b
... | Left  h rewrite h = nat-<-to-≤ {b} {a} (not-≤-to-< {a} {b} h)
  where
    @0 not-≤-to-< : ∀ {x y : Nat} → (x <= y) ≡ False → (y < x) ≡ True
    not-≤-to-< {zero}  {zero}  ()
    not-≤-to-< {zero}  {suc _} ()
    not-≤-to-< {suc _} {zero}  _  = refl
    not-≤-to-< {suc x} {suc y} h' = not-≤-to-< {x} {y} h'

@0 nat-≤-suc : ∀ (n : Nat) → (n <= suc n) ≡ True
nat-≤-suc n = nat-<-to-≤ {n} {suc n} (nat-suc-≤-to-< {n} {suc n} (nat-≤-refl (suc n)))

@0 nat-≤-plusL : ∀ (a b : Nat) → (a <= (a + b)) ≡ True
nat-≤-plusL zero    b = nat-zero-≤ b
nat-≤-plusL (suc a) b = nat-≤-plusL a b

@0 nat-≤-plusR : ∀ (a b : Nat) → (b <= (a + b)) ≡ True
nat-≤-plusR a b = transport (λ k → (b <= k) ≡ True) (nat-+-comm b a) (nat-≤-plusL b a)

@0 le-sucL : ∀ {a b : Nat} → (suc a <= b) ≡ True → (a <= b) ≡ True
le-sucL {a} {b} h = nat-≤-trans {a} {suc a} {b} (nat-≤-suc a) h

@0 le-plusL : ∀ {a b c : Nat} → ((a + b) <= c) ≡ True → (a <= c) ≡ True
le-plusL {a} {b} {c} h = nat-≤-trans {a} {a + b} {c} (nat-≤-plusL a b) h

@0 le-plusR : ∀ {a b c : Nat} → ((a + b) <= c) ≡ True → (b <= c) ≡ True
le-plusR {a} {b} {c} h = nat-≤-trans {b} {a + b} {c} (nat-≤-plusR a b) h

-- Bound on `nameInNat f` across `defScope`:
opaque
  unfolding ScopeThings
  scopeLen : ∀ {@0 β : Scope Name} → Singleton β → Nat
  scopeLen ([] ⟨ refl ⟩)            = 0
  scopeLen ((Erased _ ∷ s) ⟨ refl ⟩) = suc (scopeLen (s ⟨ refl ⟩))

maxDefN : Nat
maxDefN = scopeLen singDefScope

opaque
  unfolding ScopeThings RScope scopeLen

  @0 idxToNat-lt-scopeLen :
    ∀ {@0 β : Scope Name} (s : Singleton β) (x : NameIn β) →
    (nameInNat x < scopeLen s) ≡ True
  idxToNat-lt-scopeLen ([] ⟨ refl ⟩)            (⟨ _ ⟩ (_ ⟨ () ⟩))
  idxToNat-lt-scopeLen ((Erased _ ∷ _) ⟨ refl ⟩) (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) = refl
  idxToNat-lt-scopeLen ((Erased _ ∷ s) ⟨ refl ⟩) (⟨ y ⟩ (Suc k ⟨ IsSuc p ⟩)) =
    idxToNat-lt-scopeLen (s ⟨ refl ⟩) (⟨ y ⟩ (k ⟨ p ⟩))

@0 defName-lt-maxDefN : ∀ (f : NameIn defScope) → (nameInNat f < maxDefN) ≡ True
defName-lt-maxDefN f = idxToNat-lt-scopeLen singDefScope f

-- Maximum function arity across all definitions in `sig`:
sigDefArity : SigDefinition → Nat
sigDefArity (FunctionDef body) = idxToNat (funArity body)
sigDefArity AxiomDef           = 0

defArityOf : NameIn defScope → Nat
defArityOf f = sigDefArity (getDefinition sig f)

opaque
  unfolding ScopeThings
  maxArityIn : ∀ {@0 β : Scope Name} → Singleton β → (NameIn β → NameIn defScope) → Nat
  maxArityIn ([] ⟨ refl ⟩)            _ = 0
  maxArityIn ((Erased x ∷ s) ⟨ refl ⟩) f =
    maxNat (defArityOf (f (⟨ x ⟩ inHere)))
           (maxArityIn (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y))))

maxDefAr : Nat
maxDefAr = maxArityIn singDefScope id

maxDefDim : Nat
maxDefDim = suc maxDefAr

opaque
  unfolding ScopeThings RScope maxArityIn

  @0 defArityIn-≤-max :
    ∀ {@0 β : Scope Name} (s : Singleton β) (f : NameIn β → NameIn defScope) (x : NameIn β) →
    (defArityOf (f x) <= maxArityIn s f) ≡ True
  defArityIn-≤-max ([] ⟨ refl ⟩) _ (⟨ _ ⟩ (_ ⟨ () ⟩))
  defArityIn-≤-max ((Erased x ∷ s) ⟨ refl ⟩) f (⟨ .x ⟩ (Zero ⟨ IsZero refl ⟩)) =
    maxNat-≤L (defArityOf (f (⟨ x ⟩ inHere))) (maxArityIn (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y))))
  defArityIn-≤-max ((Erased x ∷ s) ⟨ refl ⟩) f (⟨ y ⟩ (Suc k ⟨ IsSuc p ⟩)) =
    nat-≤-trans {defArityOf (f (⟨ y ⟩ (Suc k ⟨ IsSuc p ⟩)))}
                {maxArityIn (s ⟨ refl ⟩) (λ z → f (⟨ proj₁ z ⟩ inThere (proj₂ z)))}
                {maxNat (defArityOf (f (⟨ x ⟩ inHere))) (maxArityIn (s ⟨ refl ⟩) (λ z → f (⟨ proj₁ z ⟩ inThere (proj₂ z))))}
      (defArityIn-≤-max (s ⟨ refl ⟩) (λ z → f (⟨ proj₁ z ⟩ inThere (proj₂ z))) (⟨ y ⟩ (k ⟨ p ⟩)))
      (maxNat-≤R (defArityOf (f (⟨ x ⟩ inHere))) (maxArityIn (s ⟨ refl ⟩) (λ z → f (⟨ proj₁ z ⟩ inThere (proj₂ z)))))

@0 funArity-≤-maxDefAr :
  ∀ (f : NameIn defScope) (body : Term mempty) →
  getDefinition sig f ≡ FunctionDef body →
  (idxToNat (funArity body) <= maxDefAr) ≡ True
funArity-≤-maxDefAr f body eq =
  transport (λ d → (sigDefArity d <= maxDefAr) ≡ True) eq (defArityIn-≤-max singDefScope id f)

------------------------------------------------------------------------
-- 2. `SizeEnvWidth` and `WellDimEdge` for `addHeadCall`

data SizeEnvWidth (ar : Index) : {@0 α : Scope Name} → SizeEnv α → Set where
  sewEmpty  : SizeEnvWidth ar SEEmpty
  sewExtend : ∀ {@0 α} {@0 x} {r : SizeRow} {env : SizeEnv α} →
              listLen r ≡ idxToNat ar →
              SizeEnvWidth ar env →
              SizeEnvWidth ar (SEExtend {x = x} r env)

@0 listLen-unitRow : ∀ cur ar → listLen (unitRow cur ar) ≡ idxToNat ar
listLen-unitRow _       Zero    = refl
listLen-unitRow Zero    (Suc n) = cong suc (listLen-replicateIdx n OUn)
listLen-unitRow (Suc p) (Suc n) = cong suc (listLen-unitRow p n)

@0 listLen-descRow : ∀ r → listLen (descRow r) ≡ listLen r
listLen-descRow []       = refl
listLen-descRow (_ ∷ rs) = cong suc (listLen-descRow rs)

@0 listLen-appStrictRow : ∀ r → listLen (appStrictRow r) ≡ listLen r
listLen-appStrictRow []       = refl
listLen-appStrictRow (_ ∷ rs) = cong suc (listLen-appStrictRow rs)

opaque
  unfolding ScopeThings RScope lookupSizeEnv

  @0 lookupSizeEnv-len :
    ∀ {ar} {env : SizeEnv α} →
    SizeEnvWidth ar env →
    ∀ (x : NameIn α) →
    listLen (lookupSizeEnv env x) ≡ idxToNat ar
  lookupSizeEnv-len sewEmpty (⟨ _ ⟩ (_ ⟨ () ⟩))
  lookupSizeEnv-len (sewExtend hr _)    (⟨ _ ⟩ (Zero ⟨ _ ⟩))         = hr
  lookupSizeEnv-len (sewExtend _ henv)  (⟨ y ⟩ (Suc k ⟨ IsSuc p ⟩))  =
    lookupSizeEnv-len henv (⟨ y ⟩ (k ⟨ p ⟩))

opaque
  unfolding ScopeThings RScope extendSizeEnvR

  @0 extendSizeEnvR-width :
    ∀ {ar} (r : Singleton rβ) {row : SizeRow} {env : SizeEnv α} →
    listLen row ≡ idxToNat ar →
    SizeEnvWidth ar env →
    SizeEnvWidth ar (extendSizeEnvR r row env)
  extendSizeEnvR-width ([] ⟨ refl ⟩)             _    henv = henv
  extendSizeEnvR-width ((Erased _ ∷ ys) ⟨ refl ⟩) hrow henv =
    extendSizeEnvR-width (ys ⟨ refl ⟩) hrow (sewExtend hrow henv)

@0 nullaryRow-len :
  ∀ {ar} {env : SizeEnv α} →
  SizeEnvWidth ar env →
  listLen (nullaryRow ar env) ≡ idxToNat ar
nullaryRow-len {ar = ar} sewEmpty = listLen-replicateIdx ar OUn
nullaryRow-len {ar = ar} (sewExtend {r = r} {env = env} hr henv) =
  listLen-joinRows (appStrictRow r) (nullaryRow ar env)
    (trans (listLen-appStrictRow r) hr)
    (nullaryRow-len henv)

@0 termSizeRow-len :
  ∀ {ar} {env : SizeEnv α} →
  SizeEnvWidth ar env →
  ∀ eqs (u : Term α) →
  listLen (termSizeRow ar env eqs u) ≡ idxToNat ar
termSizeRow-len henv _ (TVar x) = lookupSizeEnv-len henv x
termSizeRow-len henv eqs (TAnn u _) = termSizeRow-len henv eqs u
termSizeRow-len {ar = ar} {env = env} henv eqs (TApp u _) =
  trans (listLen-appStrictRow (termSizeRow ar env eqs u)) (termSizeRow-len henv eqs u)
termSizeRow-len {ar = ar} {env = env} henv eqs (TDataCon {d = d} c args) with evalTermVars eqs args
... | Nothing = listLen-replicateIdx ar OUn
... | Just [] with findPatEq d c [] eqs
...   | Nothing = nullaryRow-len henv
...   | Just sc = listLen-joinRows (nullaryRow ar env) (lookupSizeEnv env sc)
                    (nullaryRow-len henv) (lookupSizeEnv-len henv sc)
termSizeRow-len {ar = ar} {env = env} henv eqs (TDataCon {d = d} c args) | Just (v ∷ vs) with findPatEq d c (v ∷ vs) eqs
... | Nothing = listLen-replicateIdx ar OUn
... | Just sc = lookupSizeEnv-len henv sc
termSizeRow-len {ar = ar} _ _ (TDef _)          = listLen-replicateIdx ar OUn
termSizeRow-len {ar = ar} _ _ (TData _ _ _)     = listLen-replicateIdx ar OUn
termSizeRow-len {ar = ar} _ _ (TRec _ _)        = listLen-replicateIdx ar OUn
termSizeRow-len {ar = ar} _ _ (TRecCon _ _)     = listLen-replicateIdx ar OUn
termSizeRow-len {ar = ar} _ _ (TLam _ _)        = listLen-replicateIdx ar OUn
termSizeRow-len {ar = ar} _ _ (TProj _ _)       = listLen-replicateIdx ar OUn
termSizeRow-len {ar = ar} _ _ (TCase _ _ _ _ _) = listLen-replicateIdx ar OUn
termSizeRow-len {ar = ar} _ _ (TPi _ _ _ _)     = listLen-replicateIdx ar OUn
termSizeRow-len {ar = ar} _ _ (TSort _)         = listLen-replicateIdx ar OUn
termSizeRow-len {ar = ar} _ _ TLevel            = listLen-replicateIdx ar OUn
termSizeRow-len {ar = ar} _ _ TLZero            = listLen-replicateIdx ar OUn
termSizeRow-len {ar = ar} _ _ (TLSuc _)         = listLen-replicateIdx ar OUn
termSizeRow-len {ar = ar} _ _ (TLMax _ _)       = listLen-replicateIdx ar OUn
termSizeRow-len {ar = ar} _ _ (TPrimTy _)       = listLen-replicateIdx ar OUn
termSizeRow-len {ar = ar} _ _ (TLit _)          = listLen-replicateIdx ar OUn
termSizeRow-len {ar = ar} _ _ (TLet _ _ _)      = listLen-replicateIdx ar OUn

@0 buildArgRows-dim :
  ∀ {ar} {env : SizeEnv α} →
  SizeEnvWidth ar env →
  ∀ m eqs args →
  MatDim (idxToNat m) (suc (idxToNat ar)) (buildArgRows ar m env eqs args)
buildArgRows-dim _ Zero _ _ = refl , allNil
buildArgRows-dim {ar = ar} henv (Suc m) eqs [] =
  let (hl , ha) = buildArgRows-dim henv m eqs []
  in cong suc hl , allCons (cong suc (listLen-replicateIdx ar OUn)) ha
buildArgRows-dim {ar = ar} henv (Suc m) eqs (a ∷ rest) =
  let (hl , ha) = buildArgRows-dim henv m eqs rest
  in cong suc hl , allCons (cong suc (termSizeRow-len henv eqs a)) ha

@0 buildCallMat-dim :
  ∀ {ar} {env : SizeEnv α} →
  SizeEnvWidth ar env →
  ∀ gd calleeAr eqs args →
  MatDim (suc (idxToNat calleeAr)) (suc (idxToNat ar)) (buildCallMat gd ar calleeAr env eqs args)
buildCallMat-dim {ar = ar} henv gd calleeAr eqs args =
  let (hl , ha) = buildArgRows-dim henv calleeAr eqs args
  in cong suc hl , allCons (cong suc (listLen-replicateIdx ar OUn)) ha

-- `addUniqueEdge` properties:
@0 addUniqueEdge-sub : ∀ e g → EdgeSub g (addUniqueEdge e g)
addUniqueEdge-sub e g with bool-dec (edgeInBool e g)
... | Right h rewrite h = edgeSub-refl g
... | Left  h rewrite h = edgeSub-cons e g

@0 addUniqueEdge-mem : ∀ e g → edgeInBool e (addUniqueEdge e g) ≡ True
addUniqueEdge-mem e g with bool-dec (edgeInBool e g)
... | Right h rewrite h = h
... | Left  h rewrite h = edgeInBool-here e g

@0 addUniqueEdge-all : ∀ {P : CallEdge → Set} e g → P e → AllList P g → AllList P (addUniqueEdge e g)
addUniqueEdge-all e g pe hg with bool-dec (edgeInBool e g)
... | Right h rewrite h = hg
... | Left  h rewrite h = allCons pe hg

@0 addHeadCall-sub :
  ∀ caller ar gd {env : SizeEnv α} eqs h args defn acc →
  EdgeSub acc (addHeadCall caller ar gd env eqs h args defn acc)
addHeadCall-sub caller ar gd eqs h args (FunctionDef body) acc =
  addUniqueEdge-sub _ acc
addHeadCall-sub _ _ _ _ _ _ AxiomDef acc = edgeSub-refl acc

@0 addHeadCall-wellDim :
  ∀ caller ar gd {env : SizeEnv α} eqs h args defn acc →
  (caller < maxDefN) ≡ True →
  (idxToNat ar <= maxDefAr) ≡ True →
  SizeEnvWidth ar env →
  (∀ body → defn ≡ FunctionDef body → getDefinition sig h ≡ FunctionDef body) →
  WellDimGraph maxDefN maxDefDim maxDefDim acc →
  WellDimGraph maxDefN maxDefDim maxDefDim (addHeadCall caller ar gd env eqs h args defn acc)
addHeadCall-wellDim _ _ _ _ _ _ AxiomDef _ _ _ _ _ hacc = hacc
addHeadCall-wellDim caller ar gd eqs h args (FunctionDef body) acc hSrc hAr henv hDef hacc =
  addUniqueEdge-all _ acc
    (mkWellDimEdge hSrc (defName-lt-maxDefN h)
      (suc (idxToNat (funArity body)))
      (funArity-≤-maxDefAr h body (hDef body refl))
      hAr
      (buildCallMat-dim henv gd (funArity body) eqs args))
    hacc

@0 addHeadCall-acyclic :
  ∀ {ord} caller ar gd {env : SizeEnv α} eqs h args defn acc →
  TargetRespectsOrder ord caller h →
  (∀ body → defn ≡ FunctionDef body → getDefinition sig h ≡ FunctionDef body) →
  AcyclicGraph ord acc →
  AcyclicGraph ord (addHeadCall caller ar gd env eqs h args defn acc)
addHeadCall-acyclic _ _ _ _ _ _ AxiomDef _ _ _ hacc = hacc
addHeadCall-acyclic caller ar gd eqs h args (FunctionDef body) acc hTgt hDef hacc =
  addUniqueEdge-all _ acc (hTgt body (hDef body refl)) hacc

------------------------------------------------------------------------
-- 3. AST size measure for structural induction (handling `unAppSpine`)

termSize     : Term α → Nat
sortSize     : Sort α → Nat
typeSize     : Type α → Nat
termSSize    : TermS α rβ → Nat
branchSize   : {@0 d : NameData} {@0 c : NameDataCon d} → Branch α c → Nat
branchesSize : {@0 d : NameData} {@0 cs : RScope (NameDataCon d)} → Branches α d cs → Nat

sortSize (STyp l)     = suc (termSize l)
sortSize (SProp l)    = suc (termSize l)
sortSize (SSSet l)    = suc (termSize l)
sortSize (SInf _)     = 1
sortSize (SPropInf _) = 1
sortSize (SSSetInf _) = 1

typeSize (El s u) = suc (sortSize s + termSize u)

termSSize TSNil         = 1
termSSize (TSCons u us) = suc (termSize u + termSSize us)

branchSize (BBranch _ _ rhs) = suc (termSize rhs)
branchSize (BAbsurd _ _)     = 1

branchesSize BsNil         = 1
branchesSize (BsCons b bs) = suc (branchSize b + branchesSize bs)

termSize (TVar _)          = 1
termSize (TDef _)          = 1
termSize (TData _ ps is)   = suc (termSSize ps + termSSize is)
termSize (TRec _ ps)       = suc (termSSize ps)
termSize (TDataCon _ us)   = suc (termSSize us)
termSize (TRecCon _ us)    = suc (termSSize us)
termSize (TLam _ b)        = suc (termSize b)
termSize (TApp u v)        = suc (termSize u + termSize v)
termSize (TProj u _)       = suc (termSize u)
termSize (TCase _ _ u bs m) = suc (termSize u + (typeSize m + branchesSize bs))
termSize (TPi _ _ a b)     = suc (typeSize a + typeSize b)
termSize (TSort s)         = suc (sortSize s)
termSize TLevel            = 1
termSize TLZero            = 1
termSize (TLSuc u)         = suc (termSize u)
termSize (TLMax u v)       = suc (termSize u + termSize v)
termSize (TPrimTy _)       = 1
termSize (TLit _)          = 1
termSize (TLet _ u v)      = suc (termSize u + termSize v)
termSize (TAnn u a)        = suc (termSize u + typeSize a)

listTermSize : List (Term α) → Nat
listTermSize []       = 0
listTermSize (u ∷ us) = termSize u + listTermSize us

@0 unAppsAcc-size-≤ :
  ∀ (t : Term α) (acc : List (Term α)) →
  ((termSize (fst (unAppsAcc t acc)) + listTermSize (snd (unAppsAcc t acc)))
   <= (termSize t + listTermSize acc)) ≡ True
unAppsAcc-size-≤ (TApp u v) acc =
  let ih = unAppsAcc-size-≤ u (v ∷ acc)
      eq : (termSize u + (termSize v + listTermSize acc)) ≡ ((termSize u + termSize v) + listTermSize acc)
      eq = sym (nat-+-assoc (termSize u) (termSize v) (listTermSize acc))
  in nat-≤-trans {termSize (fst (unAppsAcc u (v ∷ acc))) + listTermSize (snd (unAppsAcc u (v ∷ acc)))}
                 {(termSize u + termSize v) + listTermSize acc}
                 {suc ((termSize u + termSize v) + listTermSize acc)}
       (transport (λ k → ((termSize (fst (unAppsAcc u (v ∷ acc))) + listTermSize (snd (unAppsAcc u (v ∷ acc)))) <= k) ≡ True) eq ih)
       (nat-≤-suc ((termSize u + termSize v) + listTermSize acc))
unAppsAcc-size-≤ t@(TVar _)          acc = nat-≤-refl (termSize t + listTermSize acc)
unAppsAcc-size-≤ t@(TDef _)          acc = nat-≤-refl (termSize t + listTermSize acc)
unAppsAcc-size-≤ t@(TData _ _ _)     acc = nat-≤-refl (termSize t + listTermSize acc)
unAppsAcc-size-≤ t@(TRec _ _)        acc = nat-≤-refl (termSize t + listTermSize acc)
unAppsAcc-size-≤ t@(TDataCon _ _)    acc = nat-≤-refl (termSize t + listTermSize acc)
unAppsAcc-size-≤ t@(TRecCon _ _)     acc = nat-≤-refl (termSize t + listTermSize acc)
unAppsAcc-size-≤ t@(TLam _ _)        acc = nat-≤-refl (termSize t + listTermSize acc)
unAppsAcc-size-≤ t@(TProj _ _)       acc = nat-≤-refl (termSize t + listTermSize acc)
unAppsAcc-size-≤ t@(TCase _ _ _ _ _) acc = nat-≤-refl (termSize t + listTermSize acc)
unAppsAcc-size-≤ t@(TPi _ _ _ _)     acc = nat-≤-refl (termSize t + listTermSize acc)
unAppsAcc-size-≤ t@(TSort _)         acc = nat-≤-refl (termSize t + listTermSize acc)
unAppsAcc-size-≤ t@TLevel            acc = nat-≤-refl (termSize t + listTermSize acc)
unAppsAcc-size-≤ t@TLZero            acc = nat-≤-refl (termSize t + listTermSize acc)
unAppsAcc-size-≤ t@(TLSuc _)         acc = nat-≤-refl (termSize t + listTermSize acc)
unAppsAcc-size-≤ t@(TLMax _ _)       acc = nat-≤-refl (termSize t + listTermSize acc)
unAppsAcc-size-≤ t@(TPrimTy _)       acc = nat-≤-refl (termSize t + listTermSize acc)
unAppsAcc-size-≤ t@(TLit _)          acc = nat-≤-refl (termSize t + listTermSize acc)
unAppsAcc-size-≤ t@(TLet _ _ _)      acc = nat-≤-refl (termSize t + listTermSize acc)
unAppsAcc-size-≤ t@(TAnn _ _)        acc = nat-≤-refl (termSize t + listTermSize acc)

@0 unAppSpine-app-bounds :
  ∀ (u v : Term α) →
  ((termSize (fst (unAppSpine (TApp u v))) <= (termSize u + termSize v)) ≡ True)
  × ((listTermSize (snd (unAppSpine (TApp u v))) <= (termSize u + termSize v)) ≡ True)
unAppSpine-app-bounds u v =
  let h0 = unAppsAcc-size-≤ u (v ∷ [])
      eq : (termSize u + (termSize v + 0)) ≡ (termSize u + termSize v)
      eq = cong (λ k → termSize u + k) (nat-+-zero (termSize v))
      h1 : ((termSize (fst (unAppsAcc u (v ∷ []))) + listTermSize (snd (unAppsAcc u (v ∷ [])))) <= (termSize u + termSize v)) ≡ True
      h1 = transport (λ k → ((termSize (fst (unAppsAcc u (v ∷ []))) + listTermSize (snd (unAppsAcc u (v ∷ [])))) <= k) ≡ True) eq h0
  in le-plusL {termSize (fst (unAppsAcc u (v ∷ [])))} {listTermSize (snd (unAppsAcc u (v ∷ [])))} {termSize u + termSize v} h1 ,
     le-plusR {termSize (fst (unAppsAcc u (v ∷ [])))} {listTermSize (snd (unAppsAcc u (v ∷ [])))} {termSize u + termSize v} h1

@0 listTermSize-≤-all :
  ∀ {n} (us : List (Term α)) →
  (listTermSize us <= n) ≡ True →
  AllList (λ u → (termSize u <= n) ≡ True) us
listTermSize-≤-all []       _ = allNil
listTermSize-≤-all {n = n} (u ∷ us) h =
  allCons
    (le-plusL {termSize u} {listTermSize us} {n} h)
    (listTermSize-≤-all us (le-plusR {termSize u} {listTermSize us} {n} h))

------------------------------------------------------------------------
-- 4. Fuel-monotone TCM helpers (records for O(1) unification!)

record EvTCMIndep {A : Set} (m : {{fl : Fuel}} → TCM A) (v : A) : Set where
  constructor mkEvTCMIndep
  field
    evIFuel : Fuel
    @0 evIOk : ∀ fl envFl → evIFuel ≤Fuel fl →
               runTCM (m {{fl = fl}}) (MkTCEnv (sing sig) envFl) ≡ Right v

open EvTCMIndep public

record EvTCMOkIndep {A : Set} (m : {{fl : Fuel}} → TCM A) : Set where
  constructor mkEvTCMOkIndep
  field
    evOFuel : Fuel
    @0 evOOk : ∀ fl envFl → evOFuel ≤Fuel fl →
               Σ[ v ∈ A ] (runTCM (m {{fl = fl}}) (MkTCEnv (sing sig) envFl) ≡ Right v)

open EvTCMOkIndep public

@0 evIndep-return : ∀ {A : Set} (v : A) → EvTCMIndep (λ {{fl}} → return v) v
evIndep-return v = mkEvTCMIndep None (λ _ _ _ → refl)

@0 evOkIndep-return : ∀ {A : Set} (v : A) → EvTCMOkIndep (λ {{fl}} → return v)
evOkIndep-return v = mkEvTCMOkIndep None (λ _ _ _ → v , refl)

@0 either-bind-eq :
  ∀ {E A B : Set} {m : Either E A} {f : A → Either E B} {a : A} {b : B} →
  m ≡ Right a → f a ≡ Right b → (m >>= f) ≡ Right b
either-bind-eq refl eq2 = eq2

@0 evIndep-bind :
  ∀ {A B : Set}
  {m : {{fl : Fuel}} → TCM A}
  (f : A → {{fl : Fuel}} → TCM B)
  {a : A} {b : B} →
  EvTCMIndep m a →
  EvTCMIndep (f a) b →
  EvTCMIndep (λ {{fl}} → m {{fl = fl}} >>= λ x → f x {{fl = fl}}) b
evIndep-bind {m = m} f (mkEvTCMIndep fl1 h1) (mkEvTCMIndep fl2 h2) =
  mkEvTCMIndep (maxF fl1 fl2)
    (λ fl envFl le →
      either-bind-eq {m = runTCM (m {{fl = fl}}) (MkTCEnv (sing sig) envFl)}
                     {f = λ x → runTCM (f x {{fl = fl}}) (MkTCEnv (sing sig) envFl)}
        (h1 fl envFl (fl-trans (fl-maxL fl1 fl2) le))
        (h2 fl envFl (fl-trans (fl-maxR fl1 fl2) le)))

@0 evOkIndep-map :
  ∀ {A B : Set} (k : A → B)
  {m : {{fl : Fuel}} → TCM A} →
  EvTCMOkIndep m →
  EvTCMOkIndep (λ {{fl}} → k <$> m {{fl = fl}})
evOkIndep-map {A = A} k {m = m} (mkEvTCMOkIndep fl1 h1) =
  mkEvTCMOkIndep fl1
    (λ fl envFl le →
      let (a , eq) = h1 fl envFl le
      in k a , go eq)
  where
    @0 go : ∀ {E : Set} {x : Either E A} {a : A} → x ≡ Right a → (k <$> x) ≡ Right (k a)
    go refl = refl

@0 evOkIndep-ap2 :
  ∀ {A B C : Set} (k : A → B → C)
  {m1 : {{fl : Fuel}} → TCM A}
  {m2 : {{fl : Fuel}} → TCM B} →
  EvTCMOkIndep m1 →
  EvTCMOkIndep m2 →
  EvTCMOkIndep (λ {{fl}} → k <$> m1 {{fl = fl}} <*> m2 {{fl = fl}})
evOkIndep-ap2 {A = A} {B = B} k {m1 = m1} {m2 = m2} (mkEvTCMOkIndep fl1 h1) (mkEvTCMOkIndep fl2 h2) =
  mkEvTCMOkIndep (maxF fl1 fl2)
    (λ fl envFl le →
      let (a , eq1) = h1 fl envFl (fl-trans (fl-maxL fl1 fl2) le)
          (b , eq2) = h2 fl envFl (fl-trans (fl-maxR fl1 fl2) le)
      in k a b , go (m1 {{fl = fl}}) (m2 {{fl = fl}}) (MkTCEnv (sing sig) envFl) a b eq1 eq2)
  where
    @0 go : ∀ (x : TCM A) (y : TCM B) (env : TCEnv) (a : A) (b : B) →
            runTCM x env ≡ Right a → runTCM y env ≡ Right b →
            runTCM (k <$> x <*> y) env ≡ Right (k a b)
    go x y env a b eq1 eq2 with runTCM x env | eq1 | runTCM y env | eq2
    ... | _ | refl | _ | refl = refl

@0 evOkIndep-ap3 :
  ∀ {A B C D : Set} (k : A → B → C → D)
  {m1 : {{fl : Fuel}} → TCM A}
  {m2 : {{fl : Fuel}} → TCM B}
  {m3 : {{fl : Fuel}} → TCM C} →
  EvTCMOkIndep m1 →
  EvTCMOkIndep m2 →
  EvTCMOkIndep m3 →
  EvTCMOkIndep (λ {{fl}} → k <$> m1 {{fl = fl}} <*> m2 {{fl = fl}} <*> m3 {{fl = fl}})
evOkIndep-ap3 {A = A} {B = B} {C = C} k {m1 = m1} {m2 = m2} {m3 = m3}
  (mkEvTCMOkIndep fl1 h1) (mkEvTCMOkIndep fl2 h2) (mkEvTCMOkIndep fl3 h3) =
  mkEvTCMOkIndep (maxF fl1 (maxF fl2 fl3))
    (λ fl envFl le →
      let (a , eq1) = h1 fl envFl (fl-trans (fl-maxL fl1 (maxF fl2 fl3)) le)
          (b , eq2) = h2 fl envFl (fl-trans (fl-maxL fl2 fl3) (fl-trans (fl-maxR fl1 (maxF fl2 fl3)) le))
          (c , eq3) = h3 fl envFl (fl-trans (fl-maxR fl2 fl3) (fl-trans (fl-maxR fl1 (maxF fl2 fl3)) le))
      in k a b c , go (m1 {{fl = fl}}) (m2 {{fl = fl}}) (m3 {{fl = fl}}) (MkTCEnv (sing sig) envFl) a b c eq1 eq2 eq3)
  where
    @0 go : ∀ (x : TCM A) (y : TCM B) (z : TCM C) (env : TCEnv) (a : A) (b : B) (c : C) →
            runTCM x env ≡ Right a → runTCM y env ≡ Right b → runTCM z env ≡ Right c →
            runTCM (k <$> x <*> y <*> z) env ≡ Right (k a b c)
    go x y z env a b c eq1 eq2 eq3 with runTCM x env | eq1 | runTCM y env | eq2 | runTCM z env | eq3
    ... | _ | refl | _ | refl | _ | refl = refl

@0 evIndep-conv :
  ∀ {A : Set} {m m' : {{fl : Fuel}} → TCM A} {v : A} →
  (∀ fl envFl → runTCM (m {{fl = fl}}) (MkTCEnv (sing sig) envFl)
                ≡ runTCM (m' {{fl = fl}}) (MkTCEnv (sing sig) envFl)) →
  EvTCMIndep m' v →
  EvTCMIndep m v
evIndep-conv eq (mkEvTCMIndep fl0 h) =
  mkEvTCMIndep fl0 (λ fl envFl le → trans (eq fl envFl) (h fl envFl le))

@0 evOkIndep-conv :
  ∀ {A : Set} {m m' : {{fl : Fuel}} → TCM A} →
  (∀ fl envFl → runTCM (m {{fl = fl}}) (MkTCEnv (sing sig) envFl)
                ≡ runTCM (m' {{fl = fl}}) (MkTCEnv (sing sig) envFl)) →
  EvTCMOkIndep m' →
  EvTCMOkIndep m
evOkIndep-conv eq (mkEvTCMOkIndep fl0 h) =
  mkEvTCMOkIndep fl0 (λ fl envFl le →
    let (v , hv) = h fl envFl le
    in v , trans (eq fl envFl) hv)

@0 evIndep-step :
  ∀ {A : Set} {m m' : {{fl : Fuel}} → TCM A} {v : A} →
  (∀ fl → m {{fl = More {{fl}}}} ≡ m' {{fl = fl}}) →
  EvTCMIndep m' v →
  EvTCMIndep m v
evIndep-step eq (mkEvTCMIndep fl0 h) =
  mkEvTCMIndep (More {{fl0}}) (λ { (More {{fl}}) envFl (flMore le) →
    trans (cong (λ k → runTCM k (MkTCEnv (sing sig) envFl)) (eq fl)) (h fl envFl le) })

@0 evIndep-more :
  ∀ {A : Set} {m : {{fl : Fuel}} → TCM A} {m' : {{fl : Fuel}} → TCM A} {v : A} →
  (∀ fl envFl → runTCM (m {{fl = More {{fl}}}}) (MkTCEnv (sing sig) envFl)
                ≡ runTCM (m' {{fl = fl}}) (MkTCEnv (sing sig) envFl)) →
  EvTCMIndep m' v →
  EvTCMIndep m v
evIndep-more eq (mkEvTCMIndep fl0 h) =
  mkEvTCMIndep (More {{fl0}}) (λ { (More {{fl}}) envFl (flMore le) → trans (eq fl envFl) (h fl envFl le) })

@0 evOkIndep-more :
  ∀ {A : Set} {m : {{fl : Fuel}} → TCM A} {m' : {{fl : Fuel}} → TCM A} →
  (∀ fl envFl → runTCM (m {{fl = More {{fl}}}}) (MkTCEnv (sing sig) envFl)
                ≡ runTCM (m' {{fl = fl}}) (MkTCEnv (sing sig) envFl)) →
  EvTCMOkIndep m' →
  EvTCMOkIndep m
evOkIndep-more eq (mkEvTCMOkIndep fl0 h) =
  mkEvTCMOkIndep (More {{fl0}}) (λ { (More {{fl}}) envFl (flMore le) →
    let (v , hv) = h fl envFl le
    in v , trans (eq fl envFl) hv })

------------------------------------------------------------------------
-- 5. Unconditional call-extraction + extraction-coverage duality (by `n : Nat`)

-- Bundled result for a single extraction & coverage proof on term/sort/type/etc.:
record ExtractResult
    (acc : List CallEdge)
    (mCol : {{fl : Fuel}} → TCM (List CallEdge))
    (A : List CallEdge → Set)
    (mChk : (g : List CallEdge) → {{fl : Fuel}} → TCM (A g))
    (ord : DefOrder) : Set where
  constructor mkExtractResult
  field
    erEdges   : List CallEdge
    erCol     : EvTCMIndep mCol erEdges
    erSub     : EdgeSub acc erEdges
    erWellDim : WellDimGraph maxDefN maxDefDim maxDefDim erEdges
    erAcyclic : AcyclicGraph ord acc → AcyclicGraph ord erEdges
    erChk     : ∀ g → EdgeSub erEdges g → EvTCMOkIndep (mChk g)

open ExtractResult public

-- Helper: `erAcyclic` doesn't need to hold when we don't have `CallsRespectOrder`,
-- so we parameterize by a Prop `P : Set` (`⊤` for unconditional, `CallsRespectOrder` for acyclic!).
-- Even cleaner: pass `hOrd : Maybe (CallsRespectOrder ...)` — or simply make `erAcyclic`
-- take `P` where `P` is a parameter of the theorem! Let's pass `(hOrd : P)`? No, we can
-- just define `OptCro` (`Either ⊤ (CallsRespectOrder ord caller t)`), OR even simpler:
-- prove `ExtractRes` WITHOUT `AcyclicGraph`, AND prove `AcyclicGraph` in a 40-line
-- corollary? Wait: if we include `P → AcyclicGraph ord acc → AcyclicGraph ord erEdges`
-- right inside `ExtractResult` with `P = CallsRespectOrder ord caller t` (which is
-- ALWAYS an argument of the function inside `ExtractResult`, NEVER required to construct
-- `ExtractResult`!), then we get BOTH unconditional extraction AND conditional acyclicity
-- IN ONE SINGLE PASS!!

record ExtractRes
    (acc : List CallEdge)
    (mCol : {{fl : Fuel}} → TCM (List CallEdge))
    (A : List CallEdge → Set)
    (mChk : (g : List CallEdge) → {{fl : Fuel}} → TCM (A g))
    (ord : DefOrder)
    (P : Set) : Set where
  constructor mkExtractRes
  field
    exEdges   : List CallEdge
    exCol     : EvTCMIndep mCol exEdges
    exSub     : EdgeSub acc exEdges
    exWellDim : WellDimGraph maxDefN maxDefDim maxDefDim exEdges
    exAcyclic : P → AcyclicGraph ord acc → AcyclicGraph ord exEdges
    exChk     : ∀ g → EdgeSub exEdges g → EvTCMOkIndep (mChk g)

open ExtractRes public

-- Helper: `checkDefHeadCallF` succeeds whenever the edge is in `g` and `args` are covered!
@0 checkDefHeadCallF-ok :
  ∀ g caller ar gd (env : SizeEnv α) eqs (t : Term α) h args
  (ueq : unAppSpine t ≡ (TDef h , args)) →
  (∀ body → getDefinition sig h ≡ FunctionDef body →
    edgeInBool (MkCallEdge caller (Suc ar) (nameInNat h)
                 (buildCallMat gd ar (funArity body) env eqs args)) g ≡ True) →
  EvTCMOkIndep (λ {{fl}} → checkListCallsF {{fl = fl}} g caller ar env eqs args) →
  EvTCMOkIndep (λ {{fl}} → checkDefHeadCallF {{fl = fl}} g caller ar gd env eqs t h args ueq)
checkDefHeadCallF-ok g caller ar gd env eqs t h args ueq hEdge hArgs =
  evOkIndep-conv (λ _ _ → refl) (go (getDefinition sig h) refl)
  where
    @0 go : (defn : SigDefinition) (heq : getDefinition sig h ≡ defn) →
            EvTCMOkIndep (λ {{fl}} → checkDefHeadCallFBody {{fl = fl}} g caller ar gd env eqs t h args ueq defn heq)
    go AxiomDef heq =
      let (mkEvTCMOkIndep fl0 h0) = hArgs
      in mkEvTCMOkIndep fl0 (λ fl envFl le →
           let (dargs , eq) = h0 fl envFl le
           in tcAxiomCall' h heq args ueq dargs ,
              either-bind-eq {m = runTCM (checkListCallsF {{fl = fl}} g caller ar env eqs args) (MkTCEnv (sing sig) envFl)}
                             {f = λ d → Right (tcAxiomCall' h heq args ueq d)} eq refl)
    go (FunctionDef hBody) heq =
      let ein = hEdge hBody heq
      in goIf _ ein _ refl
           (λ {{ein'}} {{fl}} → do
              dargs ← checkListCallsF {{fl = fl}} g caller ar env eqs args
              return (tcFunCall' h hBody heq args ueq ein' dargs))
           (λ ein' →
             let (mkEvTCMOkIndep fl0 h0) = hArgs
             in mkEvTCMOkIndep fl0 (λ fl envFl le →
                  let (dargs , eq) = h0 fl envFl le
                  in tcFunCall' h hBody heq args ueq ein' dargs ,
                     either-bind-eq {m = runTCM (checkListCallsF {{fl = fl}} g caller ar env eqs args) (MkTCEnv (sing sig) envFl)}
                                    {f = λ d → Right (tcFunCall' h hBody heq args ueq ein' d)} eq refl))
      where
        @0 goIf : (b : Bool) (eq : b ≡ True) (d : Dec (b ≡ True)) → value d ≡ (b == True) →
                  (fT : {{b ≡ True}} → {{fl : Fuel}} → TCM (TermCallsCovered g caller ar gd env eqs t)) →
                  (∀ (ein' : b ≡ True) → EvTCMOkIndep (fT {{ein'}})) →
                  EvTCMOkIndep (λ {{fl}} → ifDec d (λ where {{p}} → fT {{p}} {{fl = fl}}) (tcError "call edge missing from termination call graph"))
        goIf True refl (True  ⟨ p ⟩) _  _ hOk = hOk p
        goIf True refl (False ⟨ _ ⟩) () _ _

-- Helper: classify a spine head into `TDef h` / `isSpineHead` / other (zero unreachable cases!)
data HeadKind {α : Scope Name} : Term α → Set where
  hkDef   : ∀ h → HeadKind (TDef h)
  hkSpine : ∀ {t} → definitionHead t ≡ Nothing → isSpineHead t ≡ True → HeadKind t
  hkOther : ∀ {t} → definitionHead t ≡ Nothing → isSpineHead t ≡ False → HeadKind t

@0 classifyHead : ∀ (t : Term α) → HeadKind t
classifyHead (TDef h)          = hkDef h
classifyHead (TLam _ _)        = hkSpine refl refl
classifyHead (TCase _ _ _ _ _) = hkSpine refl refl
classifyHead (TAnn _ _)        = hkSpine refl refl
classifyHead (TLet _ _ _)      = hkSpine refl refl
classifyHead (TVar _)          = hkOther refl refl
classifyHead (TData _ _ _)     = hkOther refl refl
classifyHead (TRec _ _)        = hkOther refl refl
classifyHead (TDataCon _ _)    = hkOther refl refl
classifyHead (TRecCon _ _)     = hkOther refl refl
classifyHead (TApp _ _)        = hkOther refl refl
classifyHead (TProj _ _)       = hkOther refl refl
classifyHead (TPi _ _ _ _)     = hkOther refl refl
classifyHead (TSort _)         = hkOther refl refl
classifyHead TLevel            = hkOther refl refl
classifyHead TLZero            = hkOther refl refl
classifyHead (TLSuc _)         = hkOther refl refl
classifyHead (TLMax _ _)       = hkOther refl refl
classifyHead (TPrimTy _)       = hkOther refl refl
classifyHead (TLit _)          = hkOther refl refl

-- Helper: classify a case scrutinee into `TVar v` vs non-`TVar`
data ScrutKind {α : Scope Name} : Term α → Set where
  skVar   : ∀ v → ScrutKind (TVar v)
  skOther : ∀ {u} → scrutineeVar u ≡ Nothing → ScrutKind u

@0 classifyScrut : ∀ (u : Term α) → ScrutKind u
classifyScrut (TVar v)          = skVar v
classifyScrut (TDef _)          = skOther refl
classifyScrut (TData _ _ _)     = skOther refl
classifyScrut (TRec _ _)        = skOther refl
classifyScrut (TDataCon _ _)    = skOther refl
classifyScrut (TRecCon _ _)     = skOther refl
classifyScrut (TLam _ _)        = skOther refl
classifyScrut (TApp _ _)        = skOther refl
classifyScrut (TProj _ _)       = skOther refl
classifyScrut (TCase _ _ _ _ _) = skOther refl
classifyScrut (TPi _ _ _ _)     = skOther refl
classifyScrut (TSort _)         = skOther refl
classifyScrut TLevel            = skOther refl
classifyScrut TLZero            = skOther refl
classifyScrut (TLSuc _)         = skOther refl
classifyScrut (TLMax _ _)       = skOther refl
classifyScrut (TPrimTy _)       = skOther refl
classifyScrut (TLit _)          = skOther refl
classifyScrut (TLet _ _ _)      = skOther refl
classifyScrut (TAnn _ _)        = skOther refl

-- Helper: `checkSpineCallsF` on non-`TVar` scrutinee equals the `SCSCaseTerm` branch
@0 checkSpineCallsF-caseOther :
  ∀ {d} {@0 x : Name} {rx : Singleton (dataIxScope d)} {u : Term α} {bs} {m}
  (g : List CallEdge) caller ar gd env eqs rw rws →
  scrutineeVar u ≡ Nothing →
  ∀ fl envFl →
  runTCM (checkSpineCallsF {{fl = More {{fl}}}} g caller ar gd env eqs (rw ∷ rws) (TCase {x = x} d rx u bs m)) (MkTCEnv (sing sig) envFl)
  ≡ runTCM (SCSCaseTerm d rx
            <$> checkTermCallsF {{fl = fl}} g caller ar OUn env eqs u
            <*> checkTypeCallsF {{fl = fl}} g caller ar
                  (SEExtend (unknownRow ar) (extendSizeEnvR rx (unknownRow ar) env))
                  (weakenPatEqs (subBindDrop (subExtScope rx subRefl)) eqs) m
            <*> checkBranchesSpineCallsF {{fl = fl}} g caller ar gd env eqs (termSizeRow ar env eqs u) Nothing (rw ∷ rws) bs)
           (MkTCEnv (sing sig) envFl)
checkSpineCallsF-caseOther {u = TVar _}          _ _ _ _ _ _ _ _ () _ _
checkSpineCallsF-caseOther {u = TDef _}          _ _ _ _ _ _ _ _ _  _ _ = refl
checkSpineCallsF-caseOther {u = TData _ _ _}     _ _ _ _ _ _ _ _ _  _ _ = refl
checkSpineCallsF-caseOther {u = TRec _ _}        _ _ _ _ _ _ _ _ _  _ _ = refl
checkSpineCallsF-caseOther {u = TDataCon _ _}    _ _ _ _ _ _ _ _ _  _ _ = refl
checkSpineCallsF-caseOther {u = TRecCon _ _}     _ _ _ _ _ _ _ _ _  _ _ = refl
checkSpineCallsF-caseOther {u = TLam _ _}        _ _ _ _ _ _ _ _ _  _ _ = refl
checkSpineCallsF-caseOther {u = TApp _ _}        _ _ _ _ _ _ _ _ _  _ _ = refl
checkSpineCallsF-caseOther {u = TProj _ _}       _ _ _ _ _ _ _ _ _  _ _ = refl
checkSpineCallsF-caseOther {u = TCase _ _ _ _ _} _ _ _ _ _ _ _ _ _  _ _ = refl
checkSpineCallsF-caseOther {u = TPi _ _ _ _}     _ _ _ _ _ _ _ _ _  _ _ = refl
checkSpineCallsF-caseOther {u = TSort _}         _ _ _ _ _ _ _ _ _  _ _ = refl
checkSpineCallsF-caseOther {u = TLevel}          _ _ _ _ _ _ _ _ _  _ _ = refl
checkSpineCallsF-caseOther {u = TLZero}          _ _ _ _ _ _ _ _ _  _ _ = refl
checkSpineCallsF-caseOther {u = TLSuc _}         _ _ _ _ _ _ _ _ _  _ _ = refl
checkSpineCallsF-caseOther {u = TLMax _ _}       _ _ _ _ _ _ _ _ _  _ _ = refl
checkSpineCallsF-caseOther {u = TPrimTy _}       _ _ _ _ _ _ _ _ _  _ _ = refl
checkSpineCallsF-caseOther {u = TLit _}          _ _ _ _ _ _ _ _ _  _ _ = refl
checkSpineCallsF-caseOther {u = TLet _ _ _}      _ _ _ _ _ _ _ _ _  _ _ = refl
checkSpineCallsF-caseOther {u = TAnn _ _}        _ _ _ _ _ _ _ _ _  _ _ = refl

@0 checkTermCallsF-caseOther :
  ∀ {d} {@0 x : Name} {r : Singleton (dataIxScope d)} {u : Term α} {bs} {m}
  (g : List CallEdge) caller ar gd env eqs →
  scrutineeVar u ≡ Nothing →
  ∀ fl envFl →
  runTCM (checkTermCallsF {{fl = More {{fl}}}} g caller ar gd env eqs (TCase {x = x} d r u bs m)) (MkTCEnv (sing sig) envFl)
  ≡ runTCM (TCCaseTerm d r
            <$> checkTermCallsF {{fl = fl}} g caller ar OUn env eqs u
            <*> checkTypeCallsF {{fl = fl}} g caller ar
                  (SEExtend (unknownRow ar) (extendSizeEnvR r (unknownRow ar) env))
                  (weakenPatEqs (subBindDrop (subExtScope r subRefl)) eqs) m
            <*> checkBranchesCallsF {{fl = fl}} g caller ar gd env eqs (termSizeRow ar env eqs u) Nothing bs)
           (MkTCEnv (sing sig) envFl)
checkTermCallsF-caseOther {u = TVar _}          _ _ _ _ _ _ () _ _
checkTermCallsF-caseOther {u = TDef _}          _ _ _ _ _ _ _  _ _ = refl
checkTermCallsF-caseOther {u = TData _ _ _}     _ _ _ _ _ _ _  _ _ = refl
checkTermCallsF-caseOther {u = TRec _ _}        _ _ _ _ _ _ _  _ _ = refl
checkTermCallsF-caseOther {u = TDataCon _ _}    _ _ _ _ _ _ _  _ _ = refl
checkTermCallsF-caseOther {u = TRecCon _ _}     _ _ _ _ _ _ _  _ _ = refl
checkTermCallsF-caseOther {u = TLam _ _}        _ _ _ _ _ _ _  _ _ = refl
checkTermCallsF-caseOther {u = TApp _ _}        _ _ _ _ _ _ _  _ _ = refl
checkTermCallsF-caseOther {u = TProj _ _}       _ _ _ _ _ _ _  _ _ = refl
checkTermCallsF-caseOther {u = TCase _ _ _ _ _} _ _ _ _ _ _ _  _ _ = refl
checkTermCallsF-caseOther {u = TPi _ _ _ _}     _ _ _ _ _ _ _  _ _ = refl
checkTermCallsF-caseOther {u = TSort _}         _ _ _ _ _ _ _  _ _ = refl
checkTermCallsF-caseOther {u = TLevel}          _ _ _ _ _ _ _  _ _ = refl
checkTermCallsF-caseOther {u = TLZero}          _ _ _ _ _ _ _  _ _ = refl
checkTermCallsF-caseOther {u = TLSuc _}         _ _ _ _ _ _ _  _ _ = refl
checkTermCallsF-caseOther {u = TLMax _ _}       _ _ _ _ _ _ _  _ _ = refl
checkTermCallsF-caseOther {u = TPrimTy _}       _ _ _ _ _ _ _  _ _ = refl
checkTermCallsF-caseOther {u = TLit _}          _ _ _ _ _ _ _  _ _ = refl
checkTermCallsF-caseOther {u = TLet _ _ _}      _ _ _ _ _ _ _  _ _ = refl
checkTermCallsF-caseOther {u = TAnn _ _}        _ _ _ _ _ _ _  _ _ = refl

-- Main mutually-recursive extraction + coverage theorem by induction on `n : Nat`!
@0 extractTerm :
  ∀ (n : Nat) (ord : DefOrder) caller ar gd {env : SizeEnv α} eqs (t : Term α) acc →
  (termSize t <= n) ≡ True →
  (caller < maxDefN) ≡ True →
  (idxToNat ar <= maxDefAr) ≡ True →
  SizeEnvWidth ar env →
  WellDimGraph maxDefN maxDefDim maxDefDim acc →
  ExtractRes acc
    (λ {{fl}} → collectTermCallsF {{fl = fl}} caller ar gd env eqs t acc)
    (λ g → TermCallsCovered g caller ar gd env eqs t)
    (λ g {{fl}} → checkTermCallsF {{fl = fl}} g caller ar gd env eqs t)
    ord (CallsRespectOrder ord caller t)

@0 extractSort :
  ∀ (n : Nat) (ord : DefOrder) caller ar {env : SizeEnv α} eqs (s : Sort α) acc →
  (sortSize s <= n) ≡ True →
  (caller < maxDefN) ≡ True →
  (idxToNat ar <= maxDefAr) ≡ True →
  SizeEnvWidth ar env →
  WellDimGraph maxDefN maxDefDim maxDefDim acc →
  ExtractRes acc
    (λ {{fl}} → collectSortCallsF {{fl = fl}} caller ar env eqs s acc)
    (λ g → SortCallsCovered g caller ar env eqs s)
    (λ g {{fl}} → checkSortCallsF {{fl = fl}} g caller ar env eqs s)
    ord (SortCallsRespectOrder ord caller s)

@0 extractType :
  ∀ (n : Nat) (ord : DefOrder) caller ar {env : SizeEnv α} eqs (a : Type α) acc →
  (typeSize a <= n) ≡ True →
  (caller < maxDefN) ≡ True →
  (idxToNat ar <= maxDefAr) ≡ True →
  SizeEnvWidth ar env →
  WellDimGraph maxDefN maxDefDim maxDefDim acc →
  ExtractRes acc
    (λ {{fl}} → collectTypeCallsF {{fl = fl}} caller ar env eqs a acc)
    (λ g → TypeCallsCovered g caller ar env eqs a)
    (λ g {{fl}} → checkTypeCallsF {{fl = fl}} g caller ar env eqs a)
    ord (TypeCallsRespectOrder ord caller a)

@0 extractTermS :
  ∀ (n : Nat) (ord : DefOrder) caller ar gd {env : SizeEnv α} eqs (us : TermS α rβ) acc →
  (termSSize us <= n) ≡ True →
  (caller < maxDefN) ≡ True →
  (idxToNat ar <= maxDefAr) ≡ True →
  SizeEnvWidth ar env →
  WellDimGraph maxDefN maxDefDim maxDefDim acc →
  ExtractRes acc
    (λ {{fl}} → collectTermSCallsF {{fl = fl}} caller ar gd env eqs us acc)
    (λ g → TermSCallsCovered g caller ar gd env eqs us)
    (λ g {{fl}} → checkTermSCallsF {{fl = fl}} g caller ar gd env eqs us)
    ord (TermSCallsRespectOrder ord caller us)

@0 extractList :
  ∀ (n : Nat) (ord : DefOrder) caller ar {env : SizeEnv α} eqs (us : List (Term α)) acc →
  AllList (λ u → (termSize u <= n) ≡ True) us →
  (caller < maxDefN) ≡ True →
  (idxToNat ar <= maxDefAr) ≡ True →
  SizeEnvWidth ar env →
  WellDimGraph maxDefN maxDefDim maxDefDim acc →
  ExtractRes acc
    (λ {{fl}} → collectListCallsF {{fl = fl}} caller ar env eqs us acc)
    (λ g → ListCallsCovered g caller ar env eqs us)
    (λ g {{fl}} → checkListCallsF {{fl = fl}} g caller ar env eqs us)
    ord (AllList (CallsRespectOrder ord caller) us)

@0 extractBranches :
  ∀ (n : Nat) (ord : DefOrder) {d : NameData} {@0 cs : RScope (NameDataCon d)}
  caller ar gd {env : SizeEnv α} eqs srow msc (bs : Branches α d cs) acc →
  (branchesSize bs <= n) ≡ True →
  (caller < maxDefN) ≡ True →
  (idxToNat ar <= maxDefAr) ≡ True →
  SizeEnvWidth ar env →
  listLen srow ≡ idxToNat ar →
  WellDimGraph maxDefN maxDefDim maxDefDim acc →
  ExtractRes acc
    (λ {{fl}} → collectBranchesCallsF {{fl = fl}} {d = d} caller ar gd env eqs srow msc bs acc)
    (λ g → BranchesCallsCovered g caller ar gd env eqs srow msc bs)
    (λ g {{fl}} → checkBranchesCallsF {{fl = fl}} {d = d} g caller ar gd env eqs srow msc bs)
    ord (BranchesCallsRespectOrder ord caller bs)

@0 extractSpine :
  ∀ (n : Nat) (ord : DefOrder) caller ar gd {env : SizeEnv α} eqs argRows (t : Term α) acc →
  (termSize t <= n) ≡ True →
  (caller < maxDefN) ≡ True →
  (idxToNat ar <= maxDefAr) ≡ True →
  SizeEnvWidth ar env →
  AllList (λ r → listLen r ≡ idxToNat ar) argRows →
  WellDimGraph maxDefN maxDefDim maxDefDim acc →
  ExtractRes acc
    (λ {{fl}} → collectSpineCallsF {{fl = fl}} caller ar gd env eqs argRows t acc)
    (λ g → SpineCallsCovered g caller ar gd env eqs argRows t)
    (λ g {{fl}} → checkSpineCallsF {{fl = fl}} g caller ar gd env eqs argRows t)
    ord (CallsRespectOrder ord caller t)

@0 extractBranchesSpine :
  ∀ (n : Nat) (ord : DefOrder) {d : NameData} {@0 cs : RScope (NameDataCon d)}
  caller ar gd {env : SizeEnv α} eqs srow msc argRows (bs : Branches α d cs) acc →
  (branchesSize bs <= n) ≡ True →
  (caller < maxDefN) ≡ True →
  (idxToNat ar <= maxDefAr) ≡ True →
  SizeEnvWidth ar env →
  listLen srow ≡ idxToNat ar →
  AllList (λ r → listLen r ≡ idxToNat ar) argRows →
  WellDimGraph maxDefN maxDefDim maxDefDim acc →
  ExtractRes acc
    (λ {{fl}} → collectBranchesSpineCallsF {{fl = fl}} {d = d} caller ar gd env eqs srow msc argRows bs acc)
    (λ g → BranchesSpineCallsCovered g caller ar gd env eqs srow msc argRows bs)
    (λ g {{fl}} → checkBranchesSpineCallsF {{fl = fl}} {d = d} g caller ar gd env eqs srow msc argRows bs)
    ord (BranchesCallsRespectOrder ord caller bs)

-- Helper: `map (termSizeRow ...)` preserves width
@0 map-termSizeRow-width :
  ∀ {ar} {env : SizeEnv α} →
  SizeEnvWidth ar env →
  ∀ eqs (us : List (Term α)) →
  AllList (λ r → listLen r ≡ idxToNat ar) (map (termSizeRow ar env eqs) us)
map-termSizeRow-width _ _ [] = allNil
map-termSizeRow-width henv eqs (u ∷ us) =
  allCons (termSizeRow-len henv eqs u) (map-termSizeRow-width henv eqs us)

-- Implementations:
extractSort zero _ _ _ _ (STyp _)     _ ()
extractSort zero _ _ _ _ (SProp _)    _ ()
extractSort zero _ _ _ _ (SSSet _)    _ ()
extractSort zero _ _ _ _ (SInf _)     _ ()
extractSort zero _ _ _ _ (SPropInf _) _ ()
extractSort zero _ _ _ _ (SSSetInf _) _ ()
extractSort (suc n) ord caller ar eqs (STyp l) acc hs hSrc hAr henv hWD =
  let r = extractTerm n ord caller ar OUn eqs l acc hs hSrc hAr henv hWD
  in mkExtractRes (exEdges r) (exCol r) (exSub r) (exWellDim r)
       (λ { (scroTyp hl) ha → exAcyclic r hl ha })
       (λ g hsub → evOkIndep-map SCSortTyp (exChk r g hsub))
extractSort (suc n) ord caller ar eqs (SProp l) acc hs hSrc hAr henv hWD =
  let r = extractTerm n ord caller ar OUn eqs l acc hs hSrc hAr henv hWD
  in mkExtractRes (exEdges r) (exCol r) (exSub r) (exWellDim r)
       (λ { (scroProp hl) ha → exAcyclic r hl ha })
       (λ g hsub → evOkIndep-map SCSortProp (exChk r g hsub))
extractSort (suc n) ord caller ar eqs (SSSet l) acc hs hSrc hAr henv hWD =
  let r = extractTerm n ord caller ar OUn eqs l acc hs hSrc hAr henv hWD
  in mkExtractRes (exEdges r) (exCol r) (exSub r) (exWellDim r)
       (λ { (scroSSet hl) ha → exAcyclic r hl ha })
       (λ g hsub → evOkIndep-map SCSortSSet (exChk r g hsub))
extractSort (suc _) _ _ _ _ (SInf _) acc _ _ _ _ hWD =
  mkExtractRes acc (evIndep-return acc) (edgeSub-refl acc) hWD (λ _ ha → ha) (λ _ _ → evOkIndep-return SCSortInf)
extractSort (suc _) _ _ _ _ (SPropInf _) acc _ _ _ _ hWD =
  mkExtractRes acc (evIndep-return acc) (edgeSub-refl acc) hWD (λ _ ha → ha) (λ _ _ → evOkIndep-return SCSortPropInf)
extractSort (suc _) _ _ _ _ (SSSetInf _) acc _ _ _ _ hWD =
  mkExtractRes acc (evIndep-return acc) (edgeSub-refl acc) hWD (λ _ ha → ha) (λ _ _ → evOkIndep-return SCSortSSetInf)

extractType zero _ _ _ _ (El _ _) _ ()
extractType (suc n) ord caller ar {env = env} eqs (El s u) acc hs hSrc hAr henv hWD =
  let r1 = extractSort n ord caller ar eqs s acc (le-plusL {sortSize s} {termSize u} {n} hs) hSrc hAr henv hWD
      r2 = extractTerm n ord caller ar OUn eqs u (exEdges r1) (le-plusR {sortSize s} {termSize u} {n} hs) hSrc hAr henv (exWellDim r1)
  in mkExtractRes (exEdges r2)
       (evIndep-bind (λ a1 {{fl}} → collectTermCallsF {{fl = fl}} caller ar OUn env eqs u a1) (exCol r1) (exCol r2))
       (λ e h → exSub r2 e (exSub r1 e h))
       (exWellDim r2)
       (λ { (tcroEl hs' hu') ha → exAcyclic r2 hu' (exAcyclic r1 hs' ha) })
       (λ g hsub → evOkIndep-ap2 TCType (exChk r1 g (λ e h → hsub e (exSub r2 e h))) (exChk r2 g hsub))

extractTermS zero _ _ _ _ _ TSNil         _ ()
extractTermS zero _ _ _ _ _ (TSCons _ _)  _ ()
extractTermS (suc _) _ _ _ _ _ TSNil acc _ _ _ _ hWD =
  mkExtractRes acc (evIndep-return acc) (edgeSub-refl acc) hWD (λ _ ha → ha) (λ _ _ → evOkIndep-return TCSNil)
extractTermS (suc n) ord caller ar gd {env = env} eqs (TSCons u us) acc hs hSrc hAr henv hWD =
  let r1 = extractTerm n ord caller ar gd eqs u acc (le-plusL {termSize u} {termSSize us} {n} hs) hSrc hAr henv hWD
      r2 = extractTermS n ord caller ar gd eqs us (exEdges r1) (le-plusR {termSize u} {termSSize us} {n} hs) hSrc hAr henv (exWellDim r1)
  in mkExtractRes (exEdges r2)
       (evIndep-bind (λ a1 {{fl}} → collectTermSCallsF {{fl = fl}} caller ar gd env eqs us a1) (exCol r1) (exCol r2))
       (λ e h → exSub r2 e (exSub r1 e h))
       (exWellDim r2)
       (λ { (tscroCons hu' hus') ha → exAcyclic r2 hus' (exAcyclic r1 hu' ha) })
       (λ g hsub → evOkIndep-ap2 TCSCons (exChk r1 g (λ e h → hsub e (exSub r2 e h))) (exChk r2 g hsub))

extractList _ _ _ _ _ [] acc _ _ _ _ hWD =
  mkExtractRes acc (evIndep-return acc) (edgeSub-refl acc) hWD (λ _ ha → ha) (λ _ _ → evOkIndep-return TCLNil)
extractList n ord caller ar {env = env} eqs (u ∷ us) acc (allCons hu hus) hSrc hAr henv hWD =
  let r1 = extractTerm n ord caller ar OUn eqs u acc hu hSrc hAr henv hWD
      r2 = extractList n ord caller ar eqs us (exEdges r1) hus hSrc hAr henv (exWellDim r1)
  in mkExtractRes (exEdges r2)
       (evIndep-bind (λ a1 {{fl}} → collectListCallsF {{fl = fl}} caller ar env eqs us a1) (exCol r1) (exCol r2))
       (λ e h → exSub r2 e (exSub r1 e h))
       (exWellDim r2)
       (λ { (allCons hu' hus') ha → exAcyclic r2 hus' (exAcyclic r1 hu' ha) })
       (λ g hsub → evOkIndep-ap2 TCLCons (exChk r1 g (λ e h → hsub e (exSub r2 e h))) (exChk r2 g hsub))

extractBranches zero _ _ _ _ _ _ _ BsNil        _ ()
extractBranches zero _ _ _ _ _ _ _ (BsCons _ _) _ ()
extractBranches (suc _) _ _ _ _ _ _ _ BsNil acc _ _ _ _ _ hWD =
  mkExtractRes acc (evIndep-return acc) (edgeSub-refl acc) hWD (λ _ ha → ha) (λ _ _ → evOkIndep-return TCBsNil)
extractBranches (suc n) ord {d = d} caller ar gd {env = env} eqs srow msc (BsCons (BBranch (sing c) r rhs) rest) acc hs hSrc hAr henv hsrow hWD =
  let h1 : (termSize rhs <= n) ≡ True
      h1 = le-sucL {termSize rhs} {n}
             (le-plusL {suc (termSize rhs)} {branchesSize rest} {n} hs)
      h2 : (branchesSize rest <= n) ≡ True
      h2 = le-plusR {suc (termSize rhs)} {branchesSize rest} {n} hs
      henv1 = extendSizeEnvR-width r (trans (listLen-descRow srow) hsrow) henv
      r1 = extractTerm n ord caller ar gd (branchPatEqs d c r msc eqs) rhs acc h1 hSrc hAr henv1 hWD
      r2 = extractBranches n ord {d = d} caller ar gd eqs srow msc rest (exEdges r1) h2 hSrc hAr henv hsrow (exWellDim r1)
  in mkExtractRes (exEdges r2)
       (evIndep-bind (λ a1 {{fl}} → collectBranchesCallsF {{fl = fl}} {d = d} caller ar gd env eqs srow msc rest a1) (exCol r1) (exCol r2))
       (λ e h → exSub r2 e (exSub r1 e h))
       (exWellDim r2)
       (λ { (bscroCons (bcroBranch hr) hrest) ha → exAcyclic r2 hrest (exAcyclic r1 hr ha) })
       (λ g hsub → evOkIndep-ap2 TCBsCons (evOkIndep-map (TCBBranch c r) (exChk r1 g (λ e h → hsub e (exSub r2 e h)))) (exChk r2 g hsub))
extractBranches (suc n) ord {d = d} caller ar gd eqs srow msc (BsCons (BAbsurd (sing c) r) rest) acc hs hSrc hAr henv hsrow hWD =
  let h2 : (branchesSize rest <= n) ≡ True
      h2 = le-plusR {1} {branchesSize rest} {n} hs
      r2 = extractBranches n ord {d = d} caller ar gd eqs srow msc rest acc h2 hSrc hAr henv hsrow hWD
  in mkExtractRes (exEdges r2) (exCol r2) (exSub r2) (exWellDim r2)
       (λ { (bscroCons bcroAbsurd hrest) ha → exAcyclic r2 hrest ha })
       (λ g hsub → evOkIndep-map (TCBsCons (TCBAbsurd c r)) (exChk r2 g hsub))

extractBranchesSpine zero _ _ _ _ _ _ _ _ BsNil        _ ()
extractBranchesSpine zero _ _ _ _ _ _ _ _ (BsCons _ _) _ ()
extractBranchesSpine (suc _) _ _ _ _ _ _ _ _ BsNil acc _ _ _ _ _ _ hWD =
  mkExtractRes acc (evIndep-return acc) (edgeSub-refl acc) hWD (λ _ ha → ha) (λ _ _ → evOkIndep-return SCSBsNil)
extractBranchesSpine (suc n) ord {d = d} caller ar gd {env = env} eqs srow msc argRows (BsCons (BBranch (sing c) r rhs) rest) acc hs hSrc hAr henv hsrow hAR hWD =
  let h1 : (termSize rhs <= n) ≡ True
      h1 = le-sucL {termSize rhs} {n}
             (le-plusL {suc (termSize rhs)} {branchesSize rest} {n} hs)
      h2 : (branchesSize rest <= n) ≡ True
      h2 = le-plusR {suc (termSize rhs)} {branchesSize rest} {n} hs
      henv1 = extendSizeEnvR-width r (trans (listLen-descRow srow) hsrow) henv
      r1 = extractSpine n ord caller ar gd (branchPatEqs d c r msc eqs) argRows rhs acc h1 hSrc hAr henv1 hAR hWD
      r2 = extractBranchesSpine n ord {d = d} caller ar gd eqs srow msc argRows rest (exEdges r1) h2 hSrc hAr henv hsrow hAR (exWellDim r1)
  in mkExtractRes (exEdges r2)
       (evIndep-bind (λ a1 {{fl}} → collectBranchesSpineCallsF {{fl = fl}} {d = d} caller ar gd env eqs srow msc argRows rest a1) (exCol r1) (exCol r2))
       (λ e h → exSub r2 e (exSub r1 e h))
       (exWellDim r2)
       (λ { (bscroCons (bcroBranch hr) hrest) ha → exAcyclic r2 hrest (exAcyclic r1 hr ha) })
       (λ g hsub → evOkIndep-ap2 SCSBsCons (evOkIndep-map (SCSBBranch c r) (exChk r1 g (λ e h → hsub e (exSub r2 e h)))) (exChk r2 g hsub))
extractBranchesSpine (suc n) ord {d = d} caller ar gd eqs srow msc argRows (BsCons (BAbsurd (sing c) r) rest) acc hs hSrc hAr henv hsrow hAR hWD =
  let h2 : (branchesSize rest <= n) ≡ True
      h2 = le-plusR {1} {branchesSize rest} {n} hs
      r2 = extractBranchesSpine n ord {d = d} caller ar gd eqs srow msc argRows rest acc h2 hSrc hAr henv hsrow hAR hWD
  in mkExtractRes (exEdges r2) (exCol r2) (exSub r2) (exWellDim r2)
       (λ { (bscroCons bcroAbsurd hrest) ha → exAcyclic r2 hrest ha })
       (λ g hsub → evOkIndep-map (SCSBsCons (SCSBAbsurd c r)) (exChk r2 g hsub))

@0 spineDrop-eq :
  ∀ caller ar gd {env : SizeEnv α} eqs rw rws (t : Term α) acc →
  isSpineHead t ≡ False →
  (∀ fl envFl → runTCM (collectSpineCallsF {{fl = More {{fl}}}} caller ar gd env eqs (rw ∷ rws) t acc) (MkTCEnv (sing sig) envFl)
                ≡ runTCM (collectTermCallsF {{fl = fl}} caller ar OUn env eqs t acc) (MkTCEnv (sing sig) envFl))
  × (∀ g fl envFl → runTCM (checkSpineCallsF {{fl = More {{fl}}}} g caller ar gd env eqs (rw ∷ rws) t) (MkTCEnv (sing sig) envFl)
                    ≡ runTCM (SCSDrop <$> checkTermCallsF {{fl = fl}} g caller ar OUn env eqs t) (MkTCEnv (sing sig) envFl))
spineDrop-eq _ _ _ _ _ _ (TLam _ _)        _ ()
spineDrop-eq _ _ _ _ _ _ (TCase _ _ _ _ _) _ ()
spineDrop-eq _ _ _ _ _ _ (TAnn _ _)        _ ()
spineDrop-eq _ _ _ _ _ _ (TLet _ _ _)      _ ()
spineDrop-eq _ _ _ _ _ _ (TVar _)          _ _ = (λ _ _ → refl) , (λ _ _ _ → refl)
spineDrop-eq _ _ _ _ _ _ (TDef _)          _ _ = (λ _ _ → refl) , (λ _ _ _ → refl)
spineDrop-eq _ _ _ _ _ _ (TData _ _ _)     _ _ = (λ _ _ → refl) , (λ _ _ _ → refl)
spineDrop-eq _ _ _ _ _ _ (TRec _ _)        _ _ = (λ _ _ → refl) , (λ _ _ _ → refl)
spineDrop-eq _ _ _ _ _ _ (TDataCon _ _)    _ _ = (λ _ _ → refl) , (λ _ _ _ → refl)
spineDrop-eq _ _ _ _ _ _ (TRecCon _ _)     _ _ = (λ _ _ → refl) , (λ _ _ _ → refl)
spineDrop-eq _ _ _ _ _ _ (TApp _ _)        _ _ = (λ _ _ → refl) , (λ _ _ _ → refl)
spineDrop-eq _ _ _ _ _ _ (TProj _ _)       _ _ = (λ _ _ → refl) , (λ _ _ _ → refl)
spineDrop-eq _ _ _ _ _ _ (TPi _ _ _ _)     _ _ = (λ _ _ → refl) , (λ _ _ _ → refl)
spineDrop-eq _ _ _ _ _ _ (TSort _)         _ _ = (λ _ _ → refl) , (λ _ _ _ → refl)
spineDrop-eq _ _ _ _ _ _ TLevel            _ _ = (λ _ _ → refl) , (λ _ _ _ → refl)
spineDrop-eq _ _ _ _ _ _ TLZero            _ _ = (λ _ _ → refl) , (λ _ _ _ → refl)
spineDrop-eq _ _ _ _ _ _ (TLSuc _)         _ _ = (λ _ _ → refl) , (λ _ _ _ → refl)
spineDrop-eq _ _ _ _ _ _ (TLMax _ _)       _ _ = (λ _ _ → refl) , (λ _ _ _ → refl)
spineDrop-eq _ _ _ _ _ _ (TPrimTy _)       _ _ = (λ _ _ → refl) , (λ _ _ _ → refl)
spineDrop-eq _ _ _ _ _ _ (TLit _)          _ _ = (λ _ _ → refl) , (λ _ _ _ → refl)

extractSpine zero _ _ _ _ _ _ (TVar _)          _ ()
extractSpine zero _ _ _ _ _ _ (TDef _)          _ ()
extractSpine zero _ _ _ _ _ _ (TData _ _ _)     _ ()
extractSpine zero _ _ _ _ _ _ (TRec _ _)        _ ()
extractSpine zero _ _ _ _ _ _ (TDataCon _ _)    _ ()
extractSpine zero _ _ _ _ _ _ (TRecCon _ _)     _ ()
extractSpine zero _ _ _ _ _ _ (TLam _ _)        _ ()
extractSpine zero _ _ _ _ _ _ (TApp _ _)        _ ()
extractSpine zero _ _ _ _ _ _ (TProj _ _)       _ ()
extractSpine zero _ _ _ _ _ _ (TCase _ _ _ _ _) _ ()
extractSpine zero _ _ _ _ _ _ (TPi _ _ _ _)     _ ()
extractSpine zero _ _ _ _ _ _ (TSort _)         _ ()
extractSpine zero _ _ _ _ _ _ TLevel            _ ()
extractSpine zero _ _ _ _ _ _ TLZero            _ ()
extractSpine zero _ _ _ _ _ _ (TLSuc _)         _ ()
extractSpine zero _ _ _ _ _ _ (TLMax _ _)       _ ()
extractSpine zero _ _ _ _ _ _ (TPrimTy _)       _ ()
extractSpine zero _ _ _ _ _ _ (TLit _)          _ ()
extractSpine zero _ _ _ _ _ _ (TLet _ _ _)      _ ()
extractSpine zero _ _ _ _ _ _ (TAnn _ _)        _ ()
extractSpine (suc n) ord caller ar gd eqs [] t acc hs hSrc hAr henv _ hWD =
  let r = extractTerm (suc n) ord caller ar gd eqs t acc hs hSrc hAr henv hWD
  in mkExtractRes (exEdges r)
       (evIndep-more (λ _ _ → refl) (exCol r))
       (exSub r) (exWellDim r) (exAcyclic r)
       (λ g hsub → evOkIndep-more (λ _ _ → refl) (evOkIndep-map SCSDone (exChk r g hsub)))
extractSpine (suc n) ord caller ar gd eqs (rw ∷ rws) (TLam _ body) acc hs hSrc hAr henv (allCons hrw hrws) hWD =
  let r = extractSpine n ord caller ar gd (weakenPatEqs (subBindDrop subRefl) eqs) rws body acc hs hSrc hAr (sewExtend hrw henv) hrws hWD
  in mkExtractRes (exEdges r)
       (evIndep-more (λ _ _ → refl) (exCol r))
       (exSub r) (exWellDim r)
       (λ { (croLam hb) ha → exAcyclic r hb ha })
       (λ g hsub → evOkIndep-more (λ _ _ → refl) (evOkIndep-map SCSLam (exChk r g hsub)))
extractSpine (suc n) ord caller ar gd {env = env} eqs (rw ∷ rws) (TAnn u a) acc hs hSrc hAr henv hAR hWD =
  let r1 = extractSpine n ord caller ar gd eqs (rw ∷ rws) u acc (le-plusL {termSize u} {typeSize a} {n} hs) hSrc hAr henv hAR hWD
      r2 = extractType n ord caller ar eqs a (exEdges r1) (le-plusR {termSize u} {typeSize a} {n} hs) hSrc hAr henv (exWellDim r1)
  in mkExtractRes (exEdges r2)
       (evIndep-step (λ _ → refl) (evIndep-bind (λ a1 {{fl}} → collectTypeCallsF {{fl = fl}} caller ar env eqs a a1) (exCol r1) (exCol r2)))
       (λ e h → exSub r2 e (exSub r1 e h))
       (exWellDim r2)
       (λ { (croAnn hu ha) h → exAcyclic r2 ha (exAcyclic r1 hu h) })
       (λ g hsub → evOkIndep-more (λ _ _ → refl)
         (evOkIndep-ap2 SCSAnn (exChk r1 g (λ e h → hsub e (exSub r2 e h))) (exChk r2 g hsub)))
extractSpine (suc n) ord caller ar gd {env = env} eqs (rw ∷ rws) (TLet _ u v) acc hs hSrc hAr henv hAR hWD =
  let r1 = extractTerm n ord caller ar OUn eqs u acc (le-plusL {termSize u} {termSize v} {n} hs) hSrc hAr henv hWD
      henv1 = sewExtend (termSizeRow-len henv eqs u) henv
      r2 = extractSpine n ord caller ar gd (weakenPatEqs (subBindDrop subRefl) eqs) (rw ∷ rws) v (exEdges r1)
             (le-plusR {termSize u} {termSize v} {n} hs) hSrc hAr henv1 hAR (exWellDim r1)
  in mkExtractRes (exEdges r2)
       (evIndep-step (λ _ → refl) (evIndep-bind (λ a1 {{fl}} → collectSpineCallsF {{fl = fl}} caller ar gd (SEExtend (termSizeRow ar env eqs u) env) (weakenPatEqs (subBindDrop subRefl) eqs) (rw ∷ rws) v a1) (exCol r1) (exCol r2)))
       (λ e h → exSub r2 e (exSub r1 e h))
       (exWellDim r2)
       (λ { (croLet hu hv) h → exAcyclic r2 hv (exAcyclic r1 hu h) })
       (λ g hsub → evOkIndep-more (λ _ _ → refl)
         (evOkIndep-ap2 SCSLet (exChk r1 g (λ e h → hsub e (exSub r2 e h))) (exChk r2 g hsub)))
extractSpine (suc n) ord caller ar gd {env = env} eqs (rw ∷ rws) (TCase d rx u bs m) acc hs hSrc hAr henv hAR hWD
  with classifyScrut u
... | skVar v =
      let hm : (typeSize m <= n) ≡ True
          hm = le-plusL {typeSize m} {branchesSize bs} {n}
                 (le-plusR {1} {typeSize m + branchesSize bs} {n} hs)
          hbs : (branchesSize bs <= n) ≡ True
          hbs = le-plusR {typeSize m} {branchesSize bs} {n}
                  (le-plusR {1} {typeSize m + branchesSize bs} {n} hs)
          henvM = sewExtend (listLen-replicateIdx ar OUn) (extendSizeEnvR-width rx (listLen-replicateIdx ar OUn) henv)
          rM = extractType n ord caller ar (weakenPatEqs (subBindDrop (subExtScope rx subRefl)) eqs) m acc hm hSrc hAr henvM hWD
          rB = extractBranchesSpine n ord {d = d} caller ar gd eqs (lookupSizeEnv env v) (Just v) (rw ∷ rws) bs (exEdges rM)
                 hbs hSrc hAr henv (lookupSizeEnv-len henv v) hAR (exWellDim rM)
      in mkExtractRes (exEdges rB)
           (evIndep-step (λ _ → refl) (evIndep-bind (λ a1 {{fl}} → collectBranchesSpineCallsF {{fl = fl}} {d = d} caller ar gd env eqs (lookupSizeEnv env v) (Just v) (rw ∷ rws) bs a1) (exCol rM) (exCol rB)))
           (λ e h → exSub rB e (exSub rM e h))
           (exWellDim rB)
           (λ { (croCase _ hb hm') h → exAcyclic rB hb (exAcyclic rM hm' h) })
           (λ g hsub → evOkIndep-more (λ _ _ → refl)
             (evOkIndep-ap2 (SCSCaseVar d rx v) (exChk rM g (λ e h → hsub e (exSub rB e h))) (exChk rB g hsub)))
... | skOther hNotVar =
      let hu : (termSize u <= n) ≡ True
          hu = le-plusL {termSize u} {(typeSize m + branchesSize bs)} {n} hs
          hm : (typeSize m <= n) ≡ True
          hm = le-plusL {typeSize m} {branchesSize bs} {n}
                 (le-plusR {termSize u} {typeSize m + branchesSize bs} {n} hs)
          hbs : (branchesSize bs <= n) ≡ True
          hbs = le-plusR {typeSize m} {branchesSize bs} {n}
                  (le-plusR {termSize u} {typeSize m + branchesSize bs} {n} hs)
          rU = extractTerm n ord caller ar OUn eqs u acc hu hSrc hAr henv hWD
          henvM = sewExtend (listLen-replicateIdx ar OUn) (extendSizeEnvR-width rx (listLen-replicateIdx ar OUn) henv)
          rM = extractType n ord caller ar (weakenPatEqs (subBindDrop (subExtScope rx subRefl)) eqs) m (exEdges rU) hm hSrc hAr henvM (exWellDim rU)
          rB = extractBranchesSpine n ord {d = d} caller ar gd eqs (termSizeRow ar env eqs u) Nothing (rw ∷ rws) bs (exEdges rM)
                 hbs hSrc hAr henv (termSizeRow-len henv eqs u) hAR (exWellDim rM)
      in mkExtractRes (exEdges rB)
           (evIndep-more (λ fl envFl → goCol hNotVar fl envFl)
             (evIndep-bind (λ a1 {{fl}} →
                collectTypeCallsF {{fl = fl}} caller ar (SEExtend (unknownRow ar) (extendSizeEnvR rx (unknownRow ar) env))
                  (weakenPatEqs (subBindDrop (subExtScope rx subRefl)) eqs) m a1 >>= λ a2 →
                collectBranchesSpineCallsF {{fl = fl}} {d = d} caller ar gd env eqs (termSizeRow ar env eqs u) Nothing (rw ∷ rws) bs a2)
               (exCol rU)
               (evIndep-bind (λ a2 {{fl}} → collectBranchesSpineCallsF {{fl = fl}} {d = d} caller ar gd env eqs (termSizeRow ar env eqs u) Nothing (rw ∷ rws) bs a2)
                 (exCol rM) (exCol rB))))
           (λ e h → exSub rB e (exSub rM e (exSub rU e h)))
           (exWellDim rB)
           (λ { (croCase hu' hb hm') h → exAcyclic rB hb (exAcyclic rM hm' (exAcyclic rU hu' h)) })
           (λ g hsub → evOkIndep-more (checkSpineCallsF-caseOther g caller ar gd env eqs rw rws hNotVar)
             (evOkIndep-ap3 (SCSCaseTerm d rx)
               (exChk rU g (λ e h → hsub e (exSub rB e (exSub rM e h))))
               (exChk rM g (λ e h → hsub e (exSub rB e h)))
               (exChk rB g hsub)))
      where
        @0 goCol : scrutineeVar u ≡ Nothing → ∀ fl envFl →
                   runTCM (collectSpineCallsF {{fl = More {{fl}}}} caller ar gd env eqs (rw ∷ rws) (TCase d rx u bs m) acc) (MkTCEnv (sing sig) envFl)
                   ≡ runTCM (collectTermCallsF {{fl = fl}} caller ar OUn env eqs u acc >>= λ a1 →
                             collectTypeCallsF {{fl = fl}} caller ar (SEExtend (unknownRow ar) (extendSizeEnvR rx (unknownRow ar) env))
                               (weakenPatEqs (subBindDrop (subExtScope rx subRefl)) eqs) m a1 >>= λ a2 →
                             collectBranchesSpineCallsF {{fl = fl}} {d = d} caller ar gd env eqs (termSizeRow ar env eqs u) Nothing (rw ∷ rws) bs a2)
                            (MkTCEnv (sing sig) envFl)
        goCol eq _ _ rewrite eq = refl
extractSpine (suc n) ord caller ar gd eqs (rw ∷ rws) t@(TVar _) acc hs hSrc hAr henv _ hWD =
  let r = extractTerm (suc n) ord caller ar OUn eqs t acc hs hSrc hAr henv hWD
  in mkExtractRes (exEdges r) (evIndep-more (λ _ _ → refl) (exCol r)) (exSub r) (exWellDim r) (exAcyclic r)
       (λ g hsub → evOkIndep-more (λ _ _ → refl) (evOkIndep-map SCSDrop (exChk r g hsub)))
extractSpine (suc n) ord caller ar gd eqs (rw ∷ rws) t@(TDef _) acc hs hSrc hAr henv _ hWD =
  let r = extractTerm (suc n) ord caller ar OUn eqs t acc hs hSrc hAr henv hWD
  in mkExtractRes (exEdges r) (evIndep-more (λ _ _ → refl) (exCol r)) (exSub r) (exWellDim r) (exAcyclic r)
       (λ g hsub → evOkIndep-more (λ _ _ → refl) (evOkIndep-map SCSDrop (exChk r g hsub)))
extractSpine (suc n) ord caller ar gd eqs (rw ∷ rws) t@(TData _ _ _) acc hs hSrc hAr henv _ hWD =
  let r = extractTerm (suc n) ord caller ar OUn eqs t acc hs hSrc hAr henv hWD
  in mkExtractRes (exEdges r) (evIndep-more (λ _ _ → refl) (exCol r)) (exSub r) (exWellDim r) (exAcyclic r)
       (λ g hsub → evOkIndep-more (λ _ _ → refl) (evOkIndep-map SCSDrop (exChk r g hsub)))
extractSpine (suc n) ord caller ar gd eqs (rw ∷ rws) t@(TRec _ _) acc hs hSrc hAr henv _ hWD =
  let r = extractTerm (suc n) ord caller ar OUn eqs t acc hs hSrc hAr henv hWD
  in mkExtractRes (exEdges r) (evIndep-more (λ _ _ → refl) (exCol r)) (exSub r) (exWellDim r) (exAcyclic r)
       (λ g hsub → evOkIndep-more (λ _ _ → refl) (evOkIndep-map SCSDrop (exChk r g hsub)))
extractSpine (suc n) ord caller ar gd eqs (rw ∷ rws) t@(TDataCon _ _) acc hs hSrc hAr henv _ hWD =
  let r = extractTerm (suc n) ord caller ar OUn eqs t acc hs hSrc hAr henv hWD
  in mkExtractRes (exEdges r) (evIndep-more (λ _ _ → refl) (exCol r)) (exSub r) (exWellDim r) (exAcyclic r)
       (λ g hsub → evOkIndep-more (λ _ _ → refl) (evOkIndep-map SCSDrop (exChk r g hsub)))
extractSpine (suc n) ord caller ar gd eqs (rw ∷ rws) t@(TRecCon _ _) acc hs hSrc hAr henv _ hWD =
  let r = extractTerm (suc n) ord caller ar OUn eqs t acc hs hSrc hAr henv hWD
  in mkExtractRes (exEdges r) (evIndep-more (λ _ _ → refl) (exCol r)) (exSub r) (exWellDim r) (exAcyclic r)
       (λ g hsub → evOkIndep-more (λ _ _ → refl) (evOkIndep-map SCSDrop (exChk r g hsub)))
extractSpine (suc n) ord caller ar gd eqs (rw ∷ rws) t@(TApp _ _) acc hs hSrc hAr henv _ hWD =
  let r = extractTerm (suc n) ord caller ar OUn eqs t acc hs hSrc hAr henv hWD
  in mkExtractRes (exEdges r) (evIndep-more (λ _ _ → refl) (exCol r)) (exSub r) (exWellDim r) (exAcyclic r)
       (λ g hsub → evOkIndep-more (λ _ _ → refl) (evOkIndep-map SCSDrop (exChk r g hsub)))
extractSpine (suc n) ord caller ar gd eqs (rw ∷ rws) t@(TProj _ _) acc hs hSrc hAr henv _ hWD =
  let r = extractTerm (suc n) ord caller ar OUn eqs t acc hs hSrc hAr henv hWD
  in mkExtractRes (exEdges r) (evIndep-more (λ _ _ → refl) (exCol r)) (exSub r) (exWellDim r) (exAcyclic r)
       (λ g hsub → evOkIndep-more (λ _ _ → refl) (evOkIndep-map SCSDrop (exChk r g hsub)))
extractSpine (suc n) ord caller ar gd eqs (rw ∷ rws) t@(TPi _ _ _ _) acc hs hSrc hAr henv _ hWD =
  let r = extractTerm (suc n) ord caller ar OUn eqs t acc hs hSrc hAr henv hWD
  in mkExtractRes (exEdges r) (evIndep-more (λ _ _ → refl) (exCol r)) (exSub r) (exWellDim r) (exAcyclic r)
       (λ g hsub → evOkIndep-more (λ _ _ → refl) (evOkIndep-map SCSDrop (exChk r g hsub)))
extractSpine (suc n) ord caller ar gd eqs (rw ∷ rws) t@(TSort _) acc hs hSrc hAr henv _ hWD =
  let r = extractTerm (suc n) ord caller ar OUn eqs t acc hs hSrc hAr henv hWD
  in mkExtractRes (exEdges r) (evIndep-more (λ _ _ → refl) (exCol r)) (exSub r) (exWellDim r) (exAcyclic r)
       (λ g hsub → evOkIndep-more (λ _ _ → refl) (evOkIndep-map SCSDrop (exChk r g hsub)))
extractSpine (suc n) ord caller ar gd eqs (rw ∷ rws) t@TLevel acc hs hSrc hAr henv _ hWD =
  let r = extractTerm (suc n) ord caller ar OUn eqs t acc hs hSrc hAr henv hWD
  in mkExtractRes (exEdges r) (evIndep-more (λ _ _ → refl) (exCol r)) (exSub r) (exWellDim r) (exAcyclic r)
       (λ g hsub → evOkIndep-more (λ _ _ → refl) (evOkIndep-map SCSDrop (exChk r g hsub)))
extractSpine (suc n) ord caller ar gd eqs (rw ∷ rws) t@TLZero acc hs hSrc hAr henv _ hWD =
  let r = extractTerm (suc n) ord caller ar OUn eqs t acc hs hSrc hAr henv hWD
  in mkExtractRes (exEdges r) (evIndep-more (λ _ _ → refl) (exCol r)) (exSub r) (exWellDim r) (exAcyclic r)
       (λ g hsub → evOkIndep-more (λ _ _ → refl) (evOkIndep-map SCSDrop (exChk r g hsub)))
extractSpine (suc n) ord caller ar gd eqs (rw ∷ rws) t@(TLSuc _) acc hs hSrc hAr henv _ hWD =
  let r = extractTerm (suc n) ord caller ar OUn eqs t acc hs hSrc hAr henv hWD
  in mkExtractRes (exEdges r) (evIndep-more (λ _ _ → refl) (exCol r)) (exSub r) (exWellDim r) (exAcyclic r)
       (λ g hsub → evOkIndep-more (λ _ _ → refl) (evOkIndep-map SCSDrop (exChk r g hsub)))
extractSpine (suc n) ord caller ar gd eqs (rw ∷ rws) t@(TLMax _ _) acc hs hSrc hAr henv _ hWD =
  let r = extractTerm (suc n) ord caller ar OUn eqs t acc hs hSrc hAr henv hWD
  in mkExtractRes (exEdges r) (evIndep-more (λ _ _ → refl) (exCol r)) (exSub r) (exWellDim r) (exAcyclic r)
       (λ g hsub → evOkIndep-more (λ _ _ → refl) (evOkIndep-map SCSDrop (exChk r g hsub)))
extractSpine (suc n) ord caller ar gd eqs (rw ∷ rws) t@(TPrimTy _) acc hs hSrc hAr henv _ hWD =
  let r = extractTerm (suc n) ord caller ar OUn eqs t acc hs hSrc hAr henv hWD
  in mkExtractRes (exEdges r) (evIndep-more (λ _ _ → refl) (exCol r)) (exSub r) (exWellDim r) (exAcyclic r)
       (λ g hsub → evOkIndep-more (λ _ _ → refl) (evOkIndep-map SCSDrop (exChk r g hsub)))
extractSpine (suc n) ord caller ar gd eqs (rw ∷ rws) t@(TLit _) acc hs hSrc hAr henv _ hWD =
  let r = extractTerm (suc n) ord caller ar OUn eqs t acc hs hSrc hAr henv hWD
  in mkExtractRes (exEdges r) (evIndep-more (λ _ _ → refl) (exCol r)) (exSub r) (exWellDim r) (exAcyclic r)
       (λ g hsub → evOkIndep-more (λ _ _ → refl) (evOkIndep-map SCSDrop (exChk r g hsub)))

-- Now `extractTerm`:
extractTerm zero _ _ _ _ _ (TVar _)          _ ()
extractTerm zero _ _ _ _ _ (TDef _)          _ ()
extractTerm zero _ _ _ _ _ (TData _ _ _)     _ ()
extractTerm zero _ _ _ _ _ (TRec _ _)        _ ()
extractTerm zero _ _ _ _ _ (TDataCon _ _)    _ ()
extractTerm zero _ _ _ _ _ (TRecCon _ _)     _ ()
extractTerm zero _ _ _ _ _ (TLam _ _)        _ ()
extractTerm zero _ _ _ _ _ (TApp _ _)        _ ()
extractTerm zero _ _ _ _ _ (TProj _ _)       _ ()
extractTerm zero _ _ _ _ _ (TCase _ _ _ _ _) _ ()
extractTerm zero _ _ _ _ _ (TPi _ _ _ _)     _ ()
extractTerm zero _ _ _ _ _ (TSort _)         _ ()
extractTerm zero _ _ _ _ _ TLevel            _ ()
extractTerm zero _ _ _ _ _ TLZero            _ ()
extractTerm zero _ _ _ _ _ (TLSuc _)         _ ()
extractTerm zero _ _ _ _ _ (TLMax _ _)       _ ()
extractTerm zero _ _ _ _ _ (TPrimTy _)       _ ()
extractTerm zero _ _ _ _ _ (TLit _)          _ ()
extractTerm zero _ _ _ _ _ (TLet _ _ _)      _ ()
extractTerm zero _ _ _ _ _ (TAnn _ _)        _ ()

extractTerm (suc _) _ _ _ _ _ (TVar x) acc _ _ _ _ hWD =
  mkExtractRes acc (evIndep-more (λ _ _ → refl) (evIndep-return acc)) (edgeSub-refl acc) hWD (λ _ ha → ha)
    (λ _ _ → evOkIndep-more (λ _ _ → refl) (evOkIndep-return (TCVar x)))

extractTerm (suc _) ord caller ar gd {env = env} eqs (TDef h) acc _ hSrc hAr henv hWD =
  let defn = getDefinition sig h
      acc1 = addHeadCall caller ar gd env eqs h [] defn acc
  in mkExtractRes acc1
       (evIndep-more (λ _ _ → refl) (evIndep-return acc1))
       (addHeadCall-sub caller ar gd eqs h [] defn acc)
       (addHeadCall-wellDim caller ar gd eqs h [] defn acc hSrc hAr henv (λ _ e → e) hWD)
       (λ { (croDef ht) ha → addHeadCall-acyclic {ord = ord} caller ar gd eqs h [] defn acc ht (λ _ e → e) ha })
       (λ g hsub → evOkIndep-more (λ _ _ → refl)
         (checkDefHeadCallF-ok g caller ar gd env eqs (TDef h) h [] refl
           (λ body eq →
             let e = MkCallEdge caller (Suc ar) (nameInNat h) (buildCallMat gd ar (funArity body) env eqs [])
             in hsub e (transport (λ d → edgeInBool e (addHeadCall caller ar gd env eqs h [] d acc) ≡ True)
                                  (sym eq) (addUniqueEdge-mem e acc)))
           (evOkIndep-return TCLNil)))

extractTerm (suc n) ord caller ar _ {env = env} eqs (TData d ps is) acc hs hSrc hAr henv hWD =
  let r1 = extractTermS n ord caller ar OUn eqs ps acc (le-plusL {termSSize ps} {termSSize is} {n} hs) hSrc hAr henv hWD
      r2 = extractTermS n ord caller ar OUn eqs is (exEdges r1) (le-plusR {termSSize ps} {termSSize is} {n} hs) hSrc hAr henv (exWellDim r1)
  in mkExtractRes (exEdges r2)
       (evIndep-step (λ _ → refl) (evIndep-bind (λ a1 {{fl}} → collectTermSCallsF {{fl = fl}} caller ar OUn env eqs is a1) (exCol r1) (exCol r2)))
       (λ e h → exSub r2 e (exSub r1 e h))
       (exWellDim r2)
       (λ { (croData hps his) ha → exAcyclic r2 his (exAcyclic r1 hps ha) })
       (λ g hsub → evOkIndep-more (λ _ _ → refl)
         (evOkIndep-ap2 (TCData d) (exChk r1 g (λ e h → hsub e (exSub r2 e h))) (exChk r2 g hsub)))

extractTerm (suc n) ord caller ar _ eqs (TRec rn ps) acc hs hSrc hAr henv hWD =
  let r = extractTermS n ord caller ar OUn eqs ps acc hs hSrc hAr henv hWD
  in mkExtractRes (exEdges r)
       (evIndep-more (λ _ _ → refl) (exCol r))
       (exSub r) (exWellDim r)
       (λ { (croRec hps) ha → exAcyclic r hps ha })
       (λ g hsub → evOkIndep-more (λ _ _ → refl) (evOkIndep-map (TCRec rn) (exChk r g hsub)))

extractTerm (suc n) ord caller ar gd eqs (TDataCon c us) acc hs hSrc hAr henv hWD =
  let r = extractTermS n ord caller ar gd eqs us acc hs hSrc hAr henv hWD
  in mkExtractRes (exEdges r)
       (evIndep-more (λ _ _ → refl) (exCol r))
       (exSub r) (exWellDim r)
       (λ { (croDataCon hus) ha → exAcyclic r hus ha })
       (λ g hsub → evOkIndep-more (λ _ _ → refl) (evOkIndep-map (TCDataCon c) (exChk r g hsub)))

extractTerm (suc n) ord caller ar gd {env = env} eqs (TRecCon rn us) acc hs hSrc hAr henv hWD =
  let rt = sigRecs sig rn
      r  = extractTermS n ord caller ar (guardStep (recCoinductive rt) gd) eqs us acc hs hSrc hAr henv hWD
  in mkExtractRes (exEdges r)
       (evIndep-more (λ _ _ → refl) (exCol r))
       (exSub r) (exWellDim r)
       (λ { (croRecCon hus) ha → exAcyclic r hus ha })
       (λ g hsub →
         let (mkEvTCMOkIndep fl0 h0) = exChk r g hsub
         in mkEvTCMOkIndep (More {{fl0}}) (λ { (More {{fl}}) envFl (flMore le) →
              let (dus , eq) = h0 fl envFl le
              in tcRecCon' rn rt refl dus ,
                 either-bind-eq {m = runTCM (checkTermSCallsF {{fl = fl}} g caller ar (guardStep (recCoinductive rt) gd) env eqs us) (MkTCEnv (sing sig) envFl)}
                                {f = λ v → Right (tcRecCon' rn rt refl v)} eq refl }))

extractTerm (suc n) ord caller ar gd {env = env} eqs (TLam _ body) acc hs hSrc hAr henv hWD =
  let r = extractTerm n ord caller ar gd (weakenPatEqs (subBindDrop subRefl) eqs) body acc hs hSrc hAr (sewExtend (listLen-replicateIdx ar OUn) henv) hWD
  in mkExtractRes (exEdges r)
       (evIndep-more (λ _ _ → refl) (exCol r))
       (exSub r) (exWellDim r)
       (λ { (croLam hb) ha → exAcyclic r hb ha })
       (λ g hsub → evOkIndep-more (λ _ _ → refl) (evOkIndep-map TCLam (exChk r g hsub)))

extractTerm (suc n) ord caller ar gd {env = env} eqs (TApp u v) acc hs hSrc hAr henv hWD =
  let r = goApp (unAppSpine (TApp u v)) refl
  in mkExtractRes (exEdges r)
       (evIndep-more (λ _ _ → refl) (exCol r))
       (exSub r) (exWellDim r) (exAcyclic r)
       (λ g hsub → evOkIndep-more (λ _ _ → refl) (exChk r g hsub))
  where
    @0 goApp : (sp : Term _ × List (Term _)) (ueq : unAppSpine (TApp u v) ≡ sp) →
               ExtractRes acc
                 (λ {{fl}} → collectAppCallsF {{fl = fl}} caller ar gd env eqs u v sp acc)
                 (λ g → TermCallsCovered g caller ar gd env eqs (TApp u v))
                 (λ g {{fl}} → checkAppCallsF {{fl = fl}} g caller ar gd env eqs u v sp ueq)
                 ord (CallsRespectOrder ord caller (TApp u v))
    goApp (hd , args) ueq with classifyHead hd
    ... | hkDef h =
          let hwd0 = addHeadCall-wellDim caller ar gd eqs h args defn acc hSrc hAr henv (λ _ e → e) hWD
              hArgsLen = listTermSize-≤-all args (nat-≤-trans {listTermSize args} {termSize u + termSize v} {n}
                           (transport (λ p → (listTermSize (snd p) <= (termSize u + termSize v)) ≡ True) ueq (snd (unAppSpine-app-bounds u v))) hs)
              rA = extractList n ord caller ar eqs args acc0 hArgsLen hSrc hAr henv hwd0
          in mkExtractRes (exEdges rA)
               (evIndep-conv (λ _ _ → refl) (exCol rA))
               (λ e m → exSub rA e (addHeadCall-sub caller ar gd eqs h args defn acc e m))
               (exWellDim rA)
               (λ hc ha →
                 let (hHd , hAs) = transport (λ p → CallsRespectOrder ord caller (fst p) × AllList (CallsRespectOrder ord caller) (snd p))
                                             ueq (unAppSpine-respectsOrder hc)
                 in goAcy hHd hAs ha rA)
               (λ g hsub →
                 checkDefHeadCallF-ok g caller ar gd env eqs (TApp u v) h args ueq
                   (λ body eq →
                     let e = MkCallEdge caller (Suc ar) (nameInNat h) (buildCallMat gd ar (funArity body) env eqs args)
                     in hsub e (exSub rA e (transport (λ d → edgeInBool e (addHeadCall caller ar gd env eqs h args d acc) ≡ True)
                                                      (sym eq) (addUniqueEdge-mem e acc))))
                   (exChk rA g hsub))
          where
            defn : SigDefinition
            defn = getDefinition sig h
            acc0 : List CallEdge
            acc0 = addHeadCall caller ar gd env eqs h args defn acc
            @0 goAcy : CallsRespectOrder ord caller (TDef h) → AllList (CallsRespectOrder ord caller) args →
                       AcyclicGraph ord acc →
                       (rA' : ExtractRes acc0 _ _ _ ord (AllList (CallsRespectOrder ord caller) args)) →
                       AcyclicGraph ord (exEdges rA')
            goAcy (croDef ht) hAs ha rA' =
              exAcyclic rA' hAs (addHeadCall-acyclic {ord = ord} caller ar gd eqs h args defn acc ht (λ _ e → e) ha)
    ... | hkSpine hNoDef hSp =
          let hHdLen : (termSize hd <= n) ≡ True
              hHdLen = nat-≤-trans {termSize hd} {termSize u + termSize v} {n}
                         (transport (λ p → (termSize (fst p) <= (termSize u + termSize v)) ≡ True) ueq (fst (unAppSpine-app-bounds u v))) hs
              hArgsLen = listTermSize-≤-all args (nat-≤-trans {listTermSize args} {termSize u + termSize v} {n}
                           (transport (λ p → (listTermSize (snd p) <= (termSize u + termSize v)) ≡ True) ueq (snd (unAppSpine-app-bounds u v))) hs)
              rA = extractList n ord caller ar eqs args acc hArgsLen hSrc hAr henv hWD
              rS = extractSpine n ord caller ar gd eqs (map (termSizeRow ar env eqs) args) hd (exEdges rA)
                     hHdLen hSrc hAr henv (map-termSizeRow-width henv eqs args) (exWellDim rA)
              (mkEvTCMIndep flC hC) = evIndep-bind (λ a1 {{fl}} → collectSpineCallsF {{fl = fl}} caller ar gd env eqs (map (termSizeRow ar env eqs) args) hd a1) (exCol rA) (exCol rS)
          in mkExtractRes (exEdges rS)
               (mkEvTCMIndep flC (λ fl envFl le → trans (goColSp hNoDef hSp fl envFl) (hC fl envFl le)))
               (λ e m → exSub rS e (exSub rA e m))
               (exWellDim rS)
               (λ hc ha →
                 let (hHd , hAs) = transport (λ p → CallsRespectOrder ord caller (fst p) × AllList (CallsRespectOrder ord caller) (snd p))
                                             ueq (unAppSpine-respectsOrder hc)
                 in exAcyclic rS hHd (exAcyclic rA hAs ha))
               (λ g hsub →
                 let (mkEvTCMOkIndep flK hK) = evOkIndep-ap2 (tcSpine' hd args ueq) (exChk rA g (λ e m → hsub e (exSub rS e m))) (exChk rS g hsub)
                 in mkEvTCMOkIndep flK (λ fl envFl le →
                      let (d , hd') = hK fl envFl le
                      in d , trans (goChkSp g hd ueq hNoDef hSp fl envFl) hd'))
          where
            @0 goColSp : definitionHead hd ≡ Nothing → isSpineHead hd ≡ True → ∀ fl envFl →
                         runTCM (collectAppCallsF {{fl = fl}} caller ar gd env eqs u v (hd , args) acc) (MkTCEnv (sing sig) envFl)
                         ≡ runTCM (collectListCallsF {{fl = fl}} caller ar env eqs args acc >>= λ a1 →
                                   collectSpineCallsF {{fl = fl}} caller ar gd env eqs (map (termSizeRow ar env eqs) args) hd a1)
                                  (MkTCEnv (sing sig) envFl)
            goColSp hnd hsp _ _ rewrite hnd | hsp = refl
            @0 ap2-do : ∀ {A B C : Set} (k : A → B → C) (x : TCM A) (y : TCM B) (tcenv : TCEnv) →
                        runTCM (x >>= λ a → y >>= λ b → return (k a b)) tcenv ≡ runTCM (k <$> x <*> y) tcenv
            ap2-do _ x y tcenv with runTCM x tcenv | runTCM y tcenv
            ... | Left  _ | _       = refl
            ... | Right _ | Left  _ = refl
            ... | Right _ | Right _ = refl
            @0 goChkSp : ∀ g hd' (ueq' : unAppSpine (TApp u v) ≡ (hd' , args)) →
                         definitionHead hd' ≡ Nothing → isSpineHead hd' ≡ True →
                         ∀ fl envFl →
                         runTCM (checkAppCallsF {{fl = fl}} g caller ar gd env eqs u v (hd' , args) ueq') (MkTCEnv (sing sig) envFl)
                         ≡ runTCM (tcSpine' hd' args ueq'
                                    <$> checkListCallsF {{fl = fl}} g caller ar env eqs args
                                    <*> checkSpineCallsF {{fl = fl}} g caller ar gd env eqs (map (termSizeRow ar env eqs) args) hd')
                                  (MkTCEnv (sing sig) envFl)
            goChkSp _ (TDef _) _ () _ _ _
            goChkSp g hd'@(TLam _ _)        ueq' _ _ fl envFl = ap2-do (tcSpine' hd' args ueq') (checkListCallsF {{fl = fl}} g caller ar env eqs args) (checkSpineCallsF {{fl = fl}} g caller ar gd env eqs (map (termSizeRow ar env eqs) args) hd') (MkTCEnv (sing sig) envFl)
            goChkSp g hd'@(TCase _ _ _ _ _) ueq' _ _ fl envFl = ap2-do (tcSpine' hd' args ueq') (checkListCallsF {{fl = fl}} g caller ar env eqs args) (checkSpineCallsF {{fl = fl}} g caller ar gd env eqs (map (termSizeRow ar env eqs) args) hd') (MkTCEnv (sing sig) envFl)
            goChkSp g hd'@(TAnn _ _)        ueq' _ _ fl envFl = ap2-do (tcSpine' hd' args ueq') (checkListCallsF {{fl = fl}} g caller ar env eqs args) (checkSpineCallsF {{fl = fl}} g caller ar gd env eqs (map (termSizeRow ar env eqs) args) hd') (MkTCEnv (sing sig) envFl)
            goChkSp g hd'@(TLet _ _ _)      ueq' _ _ fl envFl = ap2-do (tcSpine' hd' args ueq') (checkListCallsF {{fl = fl}} g caller ar env eqs args) (checkSpineCallsF {{fl = fl}} g caller ar gd env eqs (map (termSizeRow ar env eqs) args) hd') (MkTCEnv (sing sig) envFl)
            goChkSp _ (TVar _)          _ _ () _ _ ; goChkSp _ (TData _ _ _) _ _ () _ _
            goChkSp _ (TRec _ _)        _ _ () _ _ ; goChkSp _ (TDataCon _ _) _ _ () _ _
            goChkSp _ (TRecCon _ _)     _ _ () _ _ ; goChkSp _ (TApp _ _) _ _ () _ _
            goChkSp _ (TProj _ _)       _ _ () _ _ ; goChkSp _ (TPi _ _ _ _) _ _ () _ _
            goChkSp _ (TSort _)         _ _ () _ _ ; goChkSp _ TLevel _ _ () _ _
            goChkSp _ TLZero            _ _ () _ _ ; goChkSp _ (TLSuc _) _ _ () _ _
            goChkSp _ (TLMax _ _)       _ _ () _ _ ; goChkSp _ (TPrimTy _) _ _ () _ _
            goChkSp _ (TLit _)          _ _ () _ _
    ... | hkOther hNoDef hNSp =
          let r1 = extractTerm n ord caller ar OUn eqs u acc (le-plusL {termSize u} {termSize v} {n} hs) hSrc hAr henv hWD
              r2 = extractTerm n ord caller ar OUn eqs v (exEdges r1) (le-plusR {termSize u} {termSize v} {n} hs) hSrc hAr henv (exWellDim r1)
              (mkEvTCMIndep flC hC) = evIndep-bind (λ a1 {{fl}} → collectTermCallsF {{fl = fl}} caller ar OUn env eqs v a1) (exCol r1) (exCol r2)
          in mkExtractRes (exEdges r2)
               (mkEvTCMIndep flC (λ fl envFl le → trans (goColNSp hNoDef hNSp fl envFl) (hC fl envFl le)))
               (λ e m → exSub r2 e (exSub r1 e m))
               (exWellDim r2)
               (λ { (croApp hu hv) ha → exAcyclic r2 hv (exAcyclic r1 hu ha) })
               (λ g hsub →
                 let (mkEvTCMOkIndep flK hK) = evOkIndep-ap2 TCApp (exChk r1 g (λ e m → hsub e (exSub r2 e m))) (exChk r2 g hsub)
                 in mkEvTCMOkIndep flK (λ fl envFl le →
                      let (d , hd') = hK fl envFl le
                      in d , trans (goChkNSp g hd ueq hNoDef hNSp fl envFl) hd'))
          where
            @0 goColNSp : definitionHead hd ≡ Nothing → isSpineHead hd ≡ False → ∀ fl envFl →
                          runTCM (collectAppCallsF {{fl = fl}} caller ar gd env eqs u v (hd , args) acc) (MkTCEnv (sing sig) envFl)
                          ≡ runTCM (collectTermCallsF {{fl = fl}} caller ar OUn env eqs u acc >>= λ a1 →
                                    collectTermCallsF {{fl = fl}} caller ar OUn env eqs v a1)
                                   (MkTCEnv (sing sig) envFl)
            goColNSp hnd hnsp _ _ rewrite hnd | hnsp = refl
            @0 goChkNSp : ∀ g hd' (ueq' : unAppSpine (TApp u v) ≡ (hd' , args)) →
                          definitionHead hd' ≡ Nothing → isSpineHead hd' ≡ False → ∀ fl envFl →
                          runTCM (checkAppCallsF {{fl = fl}} g caller ar gd env eqs u v (hd' , args) ueq') (MkTCEnv (sing sig) envFl)
                          ≡ runTCM (TCApp <$> checkTermCallsF {{fl = fl}} g caller ar OUn env eqs u
                                          <*> checkTermCallsF {{fl = fl}} g caller ar OUn env eqs v)
                                   (MkTCEnv (sing sig) envFl)
            goChkNSp _ (TDef _) _ () _ _ _
            goChkNSp _ (TLam _ _) _ _ () _ _ ; goChkNSp _ (TCase _ _ _ _ _) _ _ () _ _
            goChkNSp _ (TAnn _ _) _ _ () _ _ ; goChkNSp _ (TLet _ _ _) _ _ () _ _
            goChkNSp _ (TVar _) _ _ _ _ _ = refl ; goChkNSp _ (TData _ _ _) _ _ _ _ _ = refl
            goChkNSp _ (TRec _ _) _ _ _ _ _ = refl ; goChkNSp _ (TDataCon _ _) _ _ _ _ _ = refl
            goChkNSp _ (TRecCon _ _) _ _ _ _ _ = refl ; goChkNSp _ (TApp _ _) _ _ _ _ _ = refl
            goChkNSp _ (TProj _ _) _ _ _ _ _ = refl ; goChkNSp _ (TPi _ _ _ _) _ _ _ _ _ = refl
            goChkNSp _ (TSort _) _ _ _ _ _ = refl ; goChkNSp _ TLevel _ _ _ _ _ = refl
            goChkNSp _ TLZero _ _ _ _ _ = refl ; goChkNSp _ (TLSuc _) _ _ _ _ _ = refl
            goChkNSp _ (TLMax _ _) _ _ _ _ _ = refl ; goChkNSp _ (TPrimTy _) _ _ _ _ _ = refl
            goChkNSp _ (TLit _) _ _ _ _ _ = refl

extractTerm (suc n) ord caller ar _ eqs (TProj u f) acc hs hSrc hAr henv hWD =
  let r = extractTerm n ord caller ar OUn eqs u acc hs hSrc hAr henv hWD
  in mkExtractRes (exEdges r)
       (evIndep-more (λ _ _ → refl) (exCol r))
       (exSub r) (exWellDim r)
       (λ { (croProj hu) ha → exAcyclic r hu ha })
       (λ g hsub → evOkIndep-more (λ _ _ → refl) (evOkIndep-map (TCProj f) (exChk r g hsub)))

extractTerm (suc n) ord caller ar gd {env = env} eqs (TCase d r u bs m) acc hs hSrc hAr henv hWD
  with classifyScrut u
... | skVar v =
      let hm : (typeSize m <= n) ≡ True
          hm = le-plusL {typeSize m} {branchesSize bs} {n}
                 (le-plusR {1} {typeSize m + branchesSize bs} {n} hs)
          hbs : (branchesSize bs <= n) ≡ True
          hbs = le-plusR {typeSize m} {branchesSize bs} {n}
                  (le-plusR {1} {typeSize m + branchesSize bs} {n} hs)
          henvM = sewExtend (listLen-replicateIdx ar OUn) (extendSizeEnvR-width r (listLen-replicateIdx ar OUn) henv)
          rM = extractType n ord caller ar (weakenPatEqs (subBindDrop (subExtScope r subRefl)) eqs) m acc hm hSrc hAr henvM hWD
          rB = extractBranches n ord {d = d} caller ar gd eqs (lookupSizeEnv env v) (Just v) bs (exEdges rM)
                 hbs hSrc hAr henv (lookupSizeEnv-len henv v) (exWellDim rM)
      in mkExtractRes (exEdges rB)
           (evIndep-step (λ _ → refl) (evIndep-bind (λ a1 {{fl}} → collectBranchesCallsF {{fl = fl}} {d = d} caller ar gd env eqs (lookupSizeEnv env v) (Just v) bs a1) (exCol rM) (exCol rB)))
           (λ e h → exSub rB e (exSub rM e h))
           (exWellDim rB)
           (λ { (croCase _ hb hm') h → exAcyclic rB hb (exAcyclic rM hm' h) })
           (λ g hsub → evOkIndep-more (λ _ _ → refl)
             (evOkIndep-ap2 (TCCaseVar d r v) (exChk rM g (λ e h → hsub e (exSub rB e h))) (exChk rB g hsub)))
... | skOther hNotVar =
      let hu : (termSize u <= n) ≡ True
          hu = le-plusL {termSize u} {(typeSize m + branchesSize bs)} {n} hs
          hm : (typeSize m <= n) ≡ True
          hm = le-plusL {typeSize m} {branchesSize bs} {n}
                 (le-plusR {termSize u} {typeSize m + branchesSize bs} {n} hs)
          hbs : (branchesSize bs <= n) ≡ True
          hbs = le-plusR {typeSize m} {branchesSize bs} {n}
                  (le-plusR {termSize u} {typeSize m + branchesSize bs} {n} hs)
          rU = extractTerm n ord caller ar OUn eqs u acc hu hSrc hAr henv hWD
          henvM = sewExtend (listLen-replicateIdx ar OUn) (extendSizeEnvR-width r (listLen-replicateIdx ar OUn) henv)
          rM = extractType n ord caller ar (weakenPatEqs (subBindDrop (subExtScope r subRefl)) eqs) m (exEdges rU) hm hSrc hAr henvM (exWellDim rU)
          rB = extractBranches n ord {d = d} caller ar gd eqs (termSizeRow ar env eqs u) Nothing bs (exEdges rM)
                 hbs hSrc hAr henv (termSizeRow-len henv eqs u) (exWellDim rM)
      in mkExtractRes (exEdges rB)
           (evIndep-more (λ fl envFl → goCol hNotVar fl envFl)
             (evIndep-bind (λ a1 {{fl}} →
                collectTypeCallsF {{fl = fl}} caller ar (SEExtend (unknownRow ar) (extendSizeEnvR r (unknownRow ar) env))
                  (weakenPatEqs (subBindDrop (subExtScope r subRefl)) eqs) m a1 >>= λ a2 →
                collectBranchesCallsF {{fl = fl}} {d = d} caller ar gd env eqs (termSizeRow ar env eqs u) Nothing bs a2)
               (exCol rU)
               (evIndep-bind (λ a2 {{fl}} → collectBranchesCallsF {{fl = fl}} {d = d} caller ar gd env eqs (termSizeRow ar env eqs u) Nothing bs a2)
                 (exCol rM) (exCol rB))))
           (λ e h → exSub rB e (exSub rM e (exSub rU e h)))
           (exWellDim rB)
           (λ { (croCase hu' hb hm') h → exAcyclic rB hb (exAcyclic rM hm' (exAcyclic rU hu' h)) })
           (λ g hsub → evOkIndep-more (checkTermCallsF-caseOther g caller ar gd env eqs hNotVar)
             (evOkIndep-ap3 (TCCaseTerm d r)
               (exChk rU g (λ e h → hsub e (exSub rB e (exSub rM e h))))
               (exChk rM g (λ e h → hsub e (exSub rB e h)))
               (exChk rB g hsub)))
      where
        @0 goCol : scrutineeVar u ≡ Nothing → ∀ fl envFl →
                   runTCM (collectTermCallsF {{fl = More {{fl}}}} caller ar gd env eqs (TCase d r u bs m) acc) (MkTCEnv (sing sig) envFl)
                   ≡ runTCM (collectTermCallsF {{fl = fl}} caller ar OUn env eqs u acc >>= λ a1 →
                             collectTypeCallsF {{fl = fl}} caller ar (SEExtend (unknownRow ar) (extendSizeEnvR r (unknownRow ar) env))
                               (weakenPatEqs (subBindDrop (subExtScope r subRefl)) eqs) m a1 >>= λ a2 →
                             collectBranchesCallsF {{fl = fl}} {d = d} caller ar gd env eqs (termSizeRow ar env eqs u) Nothing bs a2)
                            (MkTCEnv (sing sig) envFl)
        goCol eq _ _ rewrite eq = refl

extractTerm (suc n) ord caller ar _ {env = env} eqs (TPi _ _ a b) acc hs hSrc hAr henv hWD =
  let r1 = extractType n ord caller ar eqs a acc (le-plusL {typeSize a} {typeSize b} {n} hs) hSrc hAr henv hWD
      r2 = extractType n ord caller ar (weakenPatEqs (subBindDrop subRefl) eqs) b (exEdges r1)
             (le-plusR {typeSize a} {typeSize b} {n} hs) hSrc hAr (sewExtend (listLen-replicateIdx ar OUn) henv) (exWellDim r1)
  in mkExtractRes (exEdges r2)
       (evIndep-step (λ _ → refl) (evIndep-bind (λ a1 {{fl}} → collectTypeCallsF {{fl = fl}} caller ar (SEExtend (unknownRow ar) env) (weakenPatEqs (subBindDrop subRefl) eqs) b a1) (exCol r1) (exCol r2)))
       (λ e h → exSub r2 e (exSub r1 e h))
       (exWellDim r2)
       (λ { (croPi ha hb) h → exAcyclic r2 hb (exAcyclic r1 ha h) })
       (λ g hsub → evOkIndep-more (λ _ _ → refl)
         (evOkIndep-ap2 TCPi (exChk r1 g (λ e h → hsub e (exSub r2 e h))) (exChk r2 g hsub)))

extractTerm (suc n) ord caller ar _ eqs (TSort s) acc hs hSrc hAr henv hWD =
  let r = extractSort n ord caller ar eqs s acc hs hSrc hAr henv hWD
  in mkExtractRes (exEdges r)
       (evIndep-more (λ _ _ → refl) (exCol r))
       (exSub r) (exWellDim r)
       (λ { (croSort hs') h → exAcyclic r hs' h })
       (λ g hsub → evOkIndep-more (λ _ _ → refl) (evOkIndep-map TCSort (exChk r g hsub)))

extractTerm (suc _) _ _ _ _ _ TLevel acc _ _ _ _ hWD =
  mkExtractRes acc (evIndep-more (λ _ _ → refl) (evIndep-return acc)) (edgeSub-refl acc) hWD (λ _ ha → ha)
    (λ _ _ → evOkIndep-more (λ _ _ → refl) (evOkIndep-return TCLevel))

extractTerm (suc _) _ _ _ _ _ TLZero acc _ _ _ _ hWD =
  mkExtractRes acc (evIndep-more (λ _ _ → refl) (evIndep-return acc)) (edgeSub-refl acc) hWD (λ _ ha → ha)
    (λ _ _ → evOkIndep-more (λ _ _ → refl) (evOkIndep-return TCLZero))

extractTerm (suc n) ord caller ar _ eqs (TLSuc u) acc hs hSrc hAr henv hWD =
  let r = extractTerm n ord caller ar OUn eqs u acc hs hSrc hAr henv hWD
  in mkExtractRes (exEdges r)
       (evIndep-more (λ _ _ → refl) (exCol r))
       (exSub r) (exWellDim r)
       (λ { (croLSuc hu) h → exAcyclic r hu h })
       (λ g hsub → evOkIndep-more (λ _ _ → refl) (evOkIndep-map TCLSuc (exChk r g hsub)))

extractTerm (suc n) ord caller ar _ {env = env} eqs (TLMax u v) acc hs hSrc hAr henv hWD =
  let r1 = extractTerm n ord caller ar OUn eqs u acc (le-plusL {termSize u} {termSize v} {n} hs) hSrc hAr henv hWD
      r2 = extractTerm n ord caller ar OUn eqs v (exEdges r1) (le-plusR {termSize u} {termSize v} {n} hs) hSrc hAr henv (exWellDim r1)
  in mkExtractRes (exEdges r2)
       (evIndep-step (λ _ → refl) (evIndep-bind (λ a1 {{fl}} → collectTermCallsF {{fl = fl}} caller ar OUn env eqs v a1) (exCol r1) (exCol r2)))
       (λ e h → exSub r2 e (exSub r1 e h))
       (exWellDim r2)
       (λ { (croLMax hu hv) h → exAcyclic r2 hv (exAcyclic r1 hu h) })
       (λ g hsub → evOkIndep-more (λ _ _ → refl)
         (evOkIndep-ap2 TCLMax (exChk r1 g (λ e h → hsub e (exSub r2 e h))) (exChk r2 g hsub)))

extractTerm (suc _) _ _ _ _ _ (TPrimTy _) acc _ _ _ _ hWD =
  mkExtractRes acc (evIndep-more (λ _ _ → refl) (evIndep-return acc)) (edgeSub-refl acc) hWD (λ _ ha → ha)
    (λ _ _ → evOkIndep-more (λ _ _ → refl) (evOkIndep-return TCPrimTy))

extractTerm (suc _) _ _ _ _ _ (TLit _) acc _ _ _ _ hWD =
  mkExtractRes acc (evIndep-more (λ _ _ → refl) (evIndep-return acc)) (edgeSub-refl acc) hWD (λ _ ha → ha)
    (λ _ _ → evOkIndep-more (λ _ _ → refl) (evOkIndep-return TCLit))

extractTerm (suc n) ord caller ar gd {env = env} eqs (TLet _ u v) acc hs hSrc hAr henv hWD =
  let r1 = extractTerm n ord caller ar OUn eqs u acc (le-plusL {termSize u} {termSize v} {n} hs) hSrc hAr henv hWD
      henv1 = sewExtend (termSizeRow-len henv eqs u) henv
      r2 = extractTerm n ord caller ar gd (weakenPatEqs (subBindDrop subRefl) eqs) v (exEdges r1)
             (le-plusR {termSize u} {termSize v} {n} hs) hSrc hAr henv1 (exWellDim r1)
  in mkExtractRes (exEdges r2)
       (evIndep-step (λ _ → refl) (evIndep-bind (λ a1 {{fl}} → collectTermCallsF {{fl = fl}} caller ar gd (SEExtend (termSizeRow ar env eqs u) env) (weakenPatEqs (subBindDrop subRefl) eqs) v a1) (exCol r1) (exCol r2)))
       (λ e h → exSub r2 e (exSub r1 e h))
       (exWellDim r2)
       (λ { (croLet hu hv) h → exAcyclic r2 hv (exAcyclic r1 hu h) })
       (λ g hsub → evOkIndep-more (λ _ _ → refl)
         (evOkIndep-ap2 TCLet (exChk r1 g (λ e h → hsub e (exSub r2 e h))) (exChk r2 g hsub)))

extractTerm (suc n) ord caller ar gd {env = env} eqs (TAnn u a) acc hs hSrc hAr henv hWD =
  let r1 = extractTerm n ord caller ar gd eqs u acc (le-plusL {termSize u} {typeSize a} {n} hs) hSrc hAr henv hWD
      r2 = extractType n ord caller ar eqs a (exEdges r1) (le-plusR {termSize u} {typeSize a} {n} hs) hSrc hAr henv (exWellDim r1)
  in mkExtractRes (exEdges r2)
       (evIndep-step (λ _ → refl) (evIndep-bind (λ a1 {{fl}} → collectTypeCallsF {{fl = fl}} caller ar env eqs a a1) (exCol r1) (exCol r2)))
       (λ e h → exSub r2 e (exSub r1 e h))
       (exWellDim r2)
       (λ { (croAnn hu ha) h → exAcyclic r2 ha (exAcyclic r1 hu h) })
       (λ g hsub → evOkIndep-more (λ _ _ → refl)
         (evOkIndep-ap2 TCAnn (exChk r1 g (λ e h → hsub e (exSub r2 e h))) (exChk r2 g hsub)))

------------------------------------------------------------------------
-- 6. Lifting to `collectPeelCallsF`, `collectDefCalls`, and `collectAllDefCalls`

-- Helper: non-`TLam` classifier for `collectPeelCallsF` / `checkPeelCallsF`
isLamTerm : Term α → Bool
isLamTerm (TLam _ _) = True
isLamTerm _          = False

@0 peelNonLam-eq :
  ∀ caller totalAr cur {env : SizeEnv α} (b : Term α) acc →
  isLamTerm b ≡ False →
  (∀ fl envFl → runTCM (collectPeelCallsF {{fl = fl}} caller totalAr cur env b acc) (MkTCEnv (sing sig) envFl)
                ≡ runTCM (collectTermCallsF {{fl = fl}} caller totalAr OLe env [] b acc) (MkTCEnv (sing sig) envFl))
  × (∀ g fl envFl → runTCM (checkPeelCallsF {{fl = fl}} g caller totalAr cur env b) (MkTCEnv (sing sig) envFl)
                    ≡ runTCM (PLBody <$> checkTermCallsF {{fl = fl}} g caller totalAr OLe env [] b) (MkTCEnv (sing sig) envFl))
peelNonLam-eq _ _ _ (TLam _ _)        _ ()
peelNonLam-eq _ _ _ (TVar _)          _ _ = (λ _ _ → refl) , (λ _ _ _ → refl)
peelNonLam-eq _ _ _ (TDef _)          _ _ = (λ _ _ → refl) , (λ _ _ _ → refl)
peelNonLam-eq _ _ _ (TData _ _ _)     _ _ = (λ _ _ → refl) , (λ _ _ _ → refl)
peelNonLam-eq _ _ _ (TRec _ _)        _ _ = (λ _ _ → refl) , (λ _ _ _ → refl)
peelNonLam-eq _ _ _ (TDataCon _ _)    _ _ = (λ _ _ → refl) , (λ _ _ _ → refl)
peelNonLam-eq _ _ _ (TRecCon _ _)     _ _ = (λ _ _ → refl) , (λ _ _ _ → refl)
peelNonLam-eq _ _ _ (TApp _ _)        _ _ = (λ _ _ → refl) , (λ _ _ _ → refl)
peelNonLam-eq _ _ _ (TProj _ _)       _ _ = (λ _ _ → refl) , (λ _ _ _ → refl)
peelNonLam-eq _ _ _ (TCase _ _ _ _ _) _ _ = (λ _ _ → refl) , (λ _ _ _ → refl)
peelNonLam-eq _ _ _ (TPi _ _ _ _)     _ _ = (λ _ _ → refl) , (λ _ _ _ → refl)
peelNonLam-eq _ _ _ (TSort _)         _ _ = (λ _ _ → refl) , (λ _ _ _ → refl)
peelNonLam-eq _ _ _ TLevel            _ _ = (λ _ _ → refl) , (λ _ _ _ → refl)
peelNonLam-eq _ _ _ TLZero            _ _ = (λ _ _ → refl) , (λ _ _ _ → refl)
peelNonLam-eq _ _ _ (TLSuc _)         _ _ = (λ _ _ → refl) , (λ _ _ _ → refl)
peelNonLam-eq _ _ _ (TLMax _ _)       _ _ = (λ _ _ → refl) , (λ _ _ _ → refl)
peelNonLam-eq _ _ _ (TPrimTy _)       _ _ = (λ _ _ → refl) , (λ _ _ _ → refl)
peelNonLam-eq _ _ _ (TLit _)          _ _ = (λ _ _ → refl) , (λ _ _ _ → refl)
peelNonLam-eq _ _ _ (TLet _ _ _)      _ _ = (λ _ _ → refl) , (λ _ _ _ → refl)
peelNonLam-eq _ _ _ (TAnn _ _)        _ _ = (λ _ _ → refl) , (λ _ _ _ → refl)

@0 extractPeelNonLam :
  ∀ (ord : DefOrder) caller totalAr cur {env : SizeEnv α} (body : Term α) acc →
  isLamTerm body ≡ False →
  (caller < maxDefN) ≡ True →
  (idxToNat totalAr <= maxDefAr) ≡ True →
  SizeEnvWidth totalAr env →
  WellDimGraph maxDefN maxDefDim maxDefDim acc →
  ExtractRes acc
    (λ {{fl}} → collectPeelCallsF {{fl = fl}} caller totalAr cur env body acc)
    (λ g → PeelCallsCovered g caller totalAr cur env body)
    (λ g {{fl}} → checkPeelCallsF {{fl = fl}} g caller totalAr cur env body)
    ord (CallsRespectOrder ord caller body)
extractPeelNonLam ord caller totalAr cur {env = env} body acc hNotLam hSrc hAr henv hWD =
  let r = extractTerm (termSize body) ord caller totalAr OLe [] body acc (nat-≤-refl (termSize body)) hSrc hAr henv hWD
      (eqC , eqK) = peelNonLam-eq caller totalAr cur body acc hNotLam
      (mkEvTCMIndep flC hC) = exCol r
  in mkExtractRes (exEdges r)
       (mkEvTCMIndep flC (λ fl envFl le → trans (eqC fl envFl) (hC fl envFl le)))
       (exSub r) (exWellDim r) (exAcyclic r)
       (λ g hsub →
         let (mkEvTCMOkIndep flK hK) = evOkIndep-map PLBody (exChk r g hsub)
         in mkEvTCMOkIndep flK (λ fl envFl le →
              let (v , hv) = hK fl envFl le
              in v , trans (eqK g fl envFl) hv))

@0 extractPeel :
  ∀ (ord : DefOrder) caller totalAr cur {env : SizeEnv α} (body : Term α) acc →
  (caller < maxDefN) ≡ True →
  (idxToNat totalAr <= maxDefAr) ≡ True →
  SizeEnvWidth totalAr env →
  WellDimGraph maxDefN maxDefDim maxDefDim acc →
  ExtractRes acc
    (λ {{fl}} → collectPeelCallsF {{fl = fl}} caller totalAr cur env body acc)
    (λ g → PeelCallsCovered g caller totalAr cur env body)
    (λ g {{fl}} → checkPeelCallsF {{fl = fl}} g caller totalAr cur env body)
    ord (CallsRespectOrder ord caller body)
extractPeel ord caller totalAr cur {env = env} (TLam _ body) acc hSrc hAr henv hWD =
  let r = extractPeel ord caller totalAr (Suc cur) body acc hSrc hAr (sewExtend (listLen-unitRow cur totalAr) henv) hWD
  in mkExtractRes (exEdges r) (exCol r) (exSub r) (exWellDim r)
       (λ { (croLam hb) ha → exAcyclic r hb ha })
       (λ g hsub → evOkIndep-map PLLam (exChk r g hsub))
extractPeel ord c ta cur b@(TVar _)          acc = extractPeelNonLam ord c ta cur b acc refl
extractPeel ord c ta cur b@(TDef _)          acc = extractPeelNonLam ord c ta cur b acc refl
extractPeel ord c ta cur b@(TData _ _ _)     acc = extractPeelNonLam ord c ta cur b acc refl
extractPeel ord c ta cur b@(TRec _ _)        acc = extractPeelNonLam ord c ta cur b acc refl
extractPeel ord c ta cur b@(TDataCon _ _)    acc = extractPeelNonLam ord c ta cur b acc refl
extractPeel ord c ta cur b@(TRecCon _ _)     acc = extractPeelNonLam ord c ta cur b acc refl
extractPeel ord c ta cur b@(TApp _ _)        acc = extractPeelNonLam ord c ta cur b acc refl
extractPeel ord c ta cur b@(TProj _ _)       acc = extractPeelNonLam ord c ta cur b acc refl
extractPeel ord c ta cur b@(TCase _ _ _ _ _) acc = extractPeelNonLam ord c ta cur b acc refl
extractPeel ord c ta cur b@(TPi _ _ _ _)     acc = extractPeelNonLam ord c ta cur b acc refl
extractPeel ord c ta cur b@(TSort _)         acc = extractPeelNonLam ord c ta cur b acc refl
extractPeel ord c ta cur b@TLevel            acc = extractPeelNonLam ord c ta cur b acc refl
extractPeel ord c ta cur b@TLZero            acc = extractPeelNonLam ord c ta cur b acc refl
extractPeel ord c ta cur b@(TLSuc _)         acc = extractPeelNonLam ord c ta cur b acc refl
extractPeel ord c ta cur b@(TLMax _ _)       acc = extractPeelNonLam ord c ta cur b acc refl
extractPeel ord c ta cur b@(TPrimTy _)       acc = extractPeelNonLam ord c ta cur b acc refl
extractPeel ord c ta cur b@(TLit _)          acc = extractPeelNonLam ord c ta cur b acc refl
extractPeel ord c ta cur b@(TLet _ _ _)      acc = extractPeelNonLam ord c ta cur b acc refl
extractPeel ord c ta cur b@(TAnn _ _)        acc = extractPeelNonLam ord c ta cur b acc refl

-- Per-definition extraction + coverage:
@0 extractDef :
  ∀ (ord : DefOrder) (f : NameIn defScope) acc →
  WellDimGraph maxDefN maxDefDim maxDefDim acc →
  Σ[ acc' ∈ List CallEdge ]
    (EventuallyValue (λ fl → runTCM (collectDefCalls f acc) (MkTCEnv (sing sig) fl)) acc'
     × (EdgeSub acc acc'
        × (WellDimGraph maxDefN maxDefDim maxDefDim acc'
           × ((AcyclicDefinitions ord → AcyclicGraph ord acc → AcyclicGraph ord acc')
              × (∀ g → EdgeSub acc' g →
                 EventuallyEither (λ fl → runTCM (checkDefCalls g f) (MkTCEnv (sing sig) fl)))))))
extractDef ord f acc hWD = go (getDefinition sig f) refl
  where
    @0 go : (defn : SigDefinition) (eqDef : getDefinition sig f ≡ defn) →
            Σ[ acc' ∈ List CallEdge ]
              (EventuallyValue (λ fl → runTCM (collectDefCalls f acc) (MkTCEnv (sing sig) fl)) acc'
               × (EdgeSub acc acc'
                  × (WellDimGraph maxDefN maxDefDim maxDefDim acc'
                     × ((AcyclicDefinitions ord → AcyclicGraph ord acc → AcyclicGraph ord acc')
                        × (∀ g → EdgeSub acc' g →
                           EventuallyEither (λ fl → runTCM (checkDefCallsBody {{fl = fl}} g f defn eqDef) (MkTCEnv (sing sig) fl)))))))
    go AxiomDef eqDef =
      acc ,
      ((None , λ fl _ → goCol eqDef fl) ,
       (edgeSub-refl acc ,
        (hWD ,
         ((λ _ ha → ha) ,
          (λ g _ → None , λ fl _ → dccAxiom' f eqDef , refl)))))
      where
        @0 goCol : getDefinition sig f ≡ AxiomDef → ∀ fl →
                   runTCM (collectDefCalls f acc) (MkTCEnv (sing sig) fl) ≡ Right acc
        goCol eq _ rewrite eq = refl
    go (FunctionDef body) eqDef =
      let r = extractPeel ord (nameInNat f) (funArity body) Zero {env = SEEmpty} body acc
                (defName-lt-maxDefN f) (funArity-≤-maxDefAr f body eqDef) sewEmpty hWD
          (mkEvTCMIndep flC hC) = exCol r
      in exEdges r ,
         ((flC , λ fl le → trans (goCol eqDef fl) (hC fl fl le)) ,
          (exSub r ,
           (exWellDim r ,
            ((λ hAcy ha → exAcyclic r (hAcy f body eqDef) ha) ,
             (λ g hsub →
               let (mkEvTCMOkIndep flK hK) = exChk r g hsub
               in flK , λ fl le →
                    let (d , hd) = hK fl fl le
                    in dccFun' f body eqDef d , goMap d hd)))))
      where
        @0 goCol : getDefinition sig f ≡ FunctionDef body → ∀ fl →
                   runTCM (collectDefCalls f acc) (MkTCEnv (sing sig) fl)
                   ≡ runTCM (collectPeelCallsF {{fl = fl}} (nameInNat f) (funArity body) Zero SEEmpty body acc) (MkTCEnv (sing sig) fl)
        goCol eq _ rewrite eq = refl
        @0 goMap : ∀ {A B : Set} {m : Either String A} {k : A → B} (d : A) →
                   m ≡ Right d → (m >>= λ x → Right (k x)) ≡ Right (k d)
        goMap _ refl = refl

-- Whole-table extraction + coverage:
@0 evEither-ap2 :
  ∀ {A B C : Set} (k : A → B → C)
  {f : Fuel → Either String A} {g : Fuel → Either String B} →
  EventuallyEither f → EventuallyEither g →
  EventuallyEither (λ fl → k <$> f fl <*> g fl)
evEither-ap2 k {f} {g} (fl1 , h1) (fl2 , h2) =
  maxF fl1 fl2 , λ fl le →
    let (a , eq1) = h1 fl (fl-trans (fl-maxL fl1 fl2) le)
        (b , eq2) = h2 fl (fl-trans (fl-maxR fl1 fl2) le)
    in k a b , go eq1 eq2
  where
    @0 go : ∀ {x : Either String _} {y : Either String _} {a b} → x ≡ Right a → y ≡ Right b → (k <$> x <*> y) ≡ Right (k a b)
    go refl refl = refl

opaque
  unfolding ScopeThings RScope inSplitCase collectAllDefCalls checkAllDefCalls

  @0 extractAllDefs :
    ∀ (ord : DefOrder) {@0 β : Scope Name} (s : Singleton β) (f : NameIn β → NameIn defScope) acc →
    WellDimGraph maxDefN maxDefDim maxDefDim acc →
    Σ[ acc' ∈ List CallEdge ]
      (EventuallyValue (λ fl → collectAllDefCalls sig fl s f acc) acc'
       × (EdgeSub acc acc'
          × (WellDimGraph maxDefN maxDefDim maxDefDim acc'
             × ((AcyclicDefinitions ord → AcyclicGraph ord acc → AcyclicGraph ord acc')
                × (∀ g → EdgeSub acc' g →
                   EventuallyEither (λ fl → checkAllDefCalls sig fl g s f))))))
  extractAllDefs _ ([] ⟨ refl ⟩) _ acc hWD =
    acc ,
    (ev-val-const acc ,
     (edgeSub-refl acc ,
      (hWD ,
       ((λ _ ha → ha) ,
        (λ _ _ → None , λ _ _ → WTTNil , refl)))))
  extractAllDefs ord ((Erased x ∷ s) ⟨ refl ⟩) f acc hWD =
    let (acc1 , (ev1 , (sub1 , (wd1 , (acy1 , chk1))))) = extractDef ord (f (⟨ x ⟩ inHere)) acc hWD
        (acc2 , (ev2 , (sub2 , (wd2 , (acy2 , chk2))))) =
          extractAllDefs ord (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y))) acc1 wd1
    in acc2 ,
       (evVal-bind rs sig {m = λ fl → runTCM (collectDefCalls (f (⟨ x ⟩ inHere)) acc) (MkTCEnv (sing sig) fl)}
                   {f = λ fl a → collectAllDefCalls sig fl (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y))) a}
                   ev1 ev2 ,
        ((λ e h → sub2 e (sub1 e h)) ,
         (wd2 ,
          ((λ hAcy ha → acy2 hAcy (acy1 hAcy ha)) ,
           (λ g hsub →
             evEither-ap2 WTTCons
               (chk1 g (λ e h → hsub e (sub2 e h)))
               (chk2 g hsub))))))

-- MAIN UNCONDITIONAL EXTRACTION + COVERAGE DUALITY THEOREM:
-- Holds for EVERY well-scoped signature `sig` (no acyclicity or syntactic restrictions!).
@0 collectAllDefCalls-complete :
  ∀ (ord : DefOrder) →
  Σ[ g0 ∈ List CallEdge ]
    (EventuallyValue (λ fl → collectAllDefCalls sig fl singDefScope id []) g0
     × (WellDimGraph maxDefN maxDefDim maxDefDim g0
        × ((AcyclicDefinitions ord → AcyclicGraph ord g0)
           × (∀ g* → EdgeSub g0 g* →
              EventuallyEither (λ fl → checkAllDefCalls sig fl g* singDefScope id)))))
collectAllDefCalls-complete ord =
  let (g0 , (ev , (_ , (wd , (acy , chk))))) = extractAllDefs ord singDefScope id [] allNil
  in g0 , (ev , (wd , ((λ hAcy → acy hAcy allNil) , chk)))
