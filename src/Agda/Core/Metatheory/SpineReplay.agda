{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce using (lookupBranch)
open import Agda.Core.Rules.Termination
open import Agda.Core.Metatheory.ErasureCorrectness using
  (EvalC; EvalC-det; EvCAppBeta; EvCLam; EvCAnn; EvCLet; EvCCaseBranch)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (just-inj)
open import Agda.Core.Metatheory.ConversionSubst using
  (substTerm-liftBind-cons-closed; substTerm-extKeep-extSubst-closed)
open import Agda.Core.Metatheory.ParallelReduction using (lookupBranch-subst)

module Agda.Core.Metatheory.SpineReplay
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 α : Scope Name
  u v w : Term mempty

@0 apps : Term α → List (Term α) → Term α
apps t [] = t
apps t (a ∷ xs) = apps (TApp t a) xs

-- Reconstruct the original term before closing it. No head stability
-- under substitution is required.
@0 rebuild : (t : Term α) (xs : List (Term α)) →
  let h , args = unAppsAcc t xs in apps h args ≡ apps t xs
rebuild (TApp t a) xs = rebuild t (a ∷ xs)
rebuild (TVar _) _ = refl
rebuild (TDef _) _ = refl
rebuild (TData _ _ _) _ = refl
rebuild (TRec _ _) _ = refl
rebuild (TDataCon _ _) _ = refl
rebuild (TRecCon _ _) _ = refl
rebuild (TLam _ _) _ = refl
rebuild (TProj _ _) _ = refl
rebuild (TCase _ _ _ _ _) _ = refl
rebuild (TPi _ _ _ _) _ = refl
rebuild (TSort _) _ = refl
rebuild (TLevel) _ = refl
rebuild (TLZero) _ = refl
rebuild (TLSuc _) _ = refl
rebuild (TLMax _ _) _ = refl
rebuild (TPrimTy _) _ = refl
rebuild (TLit _) _ = refl
rebuild (TLet _ _ _) _ = refl
rebuild (TAnn _ _) _ = refl

@0 close-apps : (θ : Subst α mempty) (t : Term α) (xs : List (Term α)) →
  apps (substTerm θ t) (map (substTerm θ) xs) ≡ substTerm θ (apps t xs)
close-apps θ t [] = refl
close-apps θ t (a ∷ xs) = close-apps θ (TApp t a) xs

@0 original : (θ : Subst α mempty) (t : Term α) {h : Term α} {xs : List (Term α)} →
  unAppSpine t ≡ (h , xs) → apps (substTerm θ h) (map (substTerm θ) xs) ≡ substTerm θ t
original θ t {h} {xs} refl = trans (close-apps θ h xs) (cong (substTerm θ) (rebuild t []))

record Same (t s : Term mempty) : Set where
  constructor both
  field
    @0 forward : ∀ {z} → EvalC t z → EvalC s z
    @0 backward : ∀ {z} → EvalC s z → EvalC t z
open Same public

@0 compose : Same u v → Same v w → Same u w
compose p q = both (λ e → forward q (forward p e)) (λ e → backward p (backward q e))

@0 equal : u ≡ v → Same u v
equal refl = both id id

@0 under : ∀ xs → Same u v → Same (apps u xs) (apps v xs)
under [] p = p
under (a ∷ xs) p = under xs (both
  (λ where (EvCAppBeta f b) → EvCAppBeta (forward p f) b)
  (λ where (EvCAppBeta f b) → EvCAppBeta (backward p f) b))

@0 beta : ∀ {x} (θ : Subst α mempty) (b : Term (α ▸ x)) a →
  Same (TApp (substTerm θ (TLam x b)) a) (substTerm (θ ▹ x ↦ a) b)
beta θ b a = compose (both (λ where (EvCAppBeta EvCLam e) → e) (EvCAppBeta EvCLam))
  (equal (sym (substTerm-liftBind-cons-closed θ a b)))

@0 local-let : ∀ {x} (θ : Subst α mempty) e (b : Term (α ▸ x)) →
  Same (substTerm θ (TLet x e b)) (substTerm (θ ▹ x ↦ substTerm θ e) b)
local-let θ e b = compose (both (λ where (EvCLet p) → p) EvCLet)
  (equal (sym (substTerm-liftBind-cons-closed θ (substTerm θ e) b)))

@0 annotation : ∀ {a} → Same (TAnn u a) u
annotation = both (λ where (EvCAnn e) → e) EvCAnn

@0 choose : ∀ {y d r m} {bs : Branches mempty d (AllNameCon d)}
  {c : NameDataCon d} {fields rf body} → EvalC u (TDataCon {d = d} c fields) →
  lookupBranch bs c ≡ Just (rf , body) →
  Same (TCase {x = y} d r u bs m) (substTerm (extSubst SNil fields) body)
choose {u = u} {y} {d} {r} {m} {bs} {fields = fields} {body = body} scr hit = both go (EvCCaseBranch scr hit)
  where
    go : ∀ {z} → EvalC (TCase {x = y} d r u bs m) z → EvalC (substTerm (extSubst SNil fields) body) z
    go (EvCCaseBranch e eq ev) with EvalC-det scr e
    ... | refl with just-inj (trans (sym hit) eq)
    ...   | refl = ev

@0 select : ∀ {g caller ar gd} {env : SizeEnv α} {ps row v rows d cs}
  {bs : Branches α d cs} →
  BranchesSpineCallsCovered g caller ar gd env ps row v rows bs →
  (c : NameDataCon d) {rf : Singleton (dataFieldScope c)} {b : Term (α ◂▸ dataFieldScope c)} →
  lookupBranch bs c ≡ Just (rf , b) →
  SpineCallsCovered g caller ar gd (extendSizeEnvR rf (descRow row) env)
    (branchPatEqs d c rf v ps) rows b
select SCSBsNil c ()
select (SCSBsCons (SCSBBranch h r p) rest) c eq with decNamesInR h c
... | True ⟨ refl ⟩ with just-inj eq
...   | refl = p
select (SCSBsCons (SCSBBranch h r p) rest) c eq | False ⟨ _ ⟩ = select rest c eq
select (SCSBsCons (SCSBAbsurd h r) rest) c eq with decNamesInR h c
... | True ⟨ refl ⟩ = impossible eq
  where
    impossible : ∀ {A B : Set} {x : A} → Nothing ≡ Just x → B
    impossible ()
... | False ⟨ _ ⟩ = select rest c eq

@0 open-case : ∀ {x d r m} {bs : Branches α d (AllNameCon d)}
  (θ : Subst α mempty) (e : Term α) (c : NameDataCon d) {fields : TermS mempty (dataFieldScope c)} {rf : Singleton (dataFieldScope c)} {body : Term (α ◂▸ dataFieldScope c)} →
  EvalC (substTerm θ e) (TDataCon {d = d} c fields) →
  lookupBranch bs c ≡ Just (rf , body) →
  Same (substTerm θ (TCase {x = x} d r e bs m))
       (substTerm (extSubst θ fields) body)
open-case {bs = bs} θ e c {fields} {rf} {body} scr hit =
  compose (choose scr (lookupBranch-subst θ bs c hit))
    (equal (sym (substTerm-extKeep-extSubst-closed rf θ fields body)))
