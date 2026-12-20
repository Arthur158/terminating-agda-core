{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Reduce using (lookupBranch)
open import Agda.Core.Rules.Termination
open import Agda.Core.Rules.Typing
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.CoreMetatheory using (SatOrd)
open import Agda.Core.Metatheory.SizeDomain using (natural; Access; no-chain)
open import Agda.Core.Metatheory.OptimizePassesCorrectness using (≤ℕ-refl; z≤n; s≤s)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (substType-comp)
open import Agda.Core.Metatheory.CoreSubjectReduction using (substType-SNil-id)
open import Agda.Core.Metatheory.ErasureCorrectness using (EvalC)
open import Agda.Core.Metatheory.SpineReplay using (Same; compose; equal; open-case)
import Agda.Core.Metatheory.CheckedReduction as SR
import Agda.Core.Metatheory.SignatureTermination as ST
import Agda.Core.Metatheory.RecursivePreservation as RP

module Agda.Core.Metatheory.ListFoldPreservation (rs : RawSignature) where

private
  instance
    @0 ig : Globals
    ig = buildGlobals rs
  open module @0 G = Globals ig
  @0 ε : Scope Name
  ε = mempty

@0 scope : Scope Name
scope = (ε ▸ "x") ▸ "x"

@0 close : Term ε → Term ε → Subst scope ε
close n xs = (SNil ▹ "x" ↦ n) ▹ "x" ↦ xs

@0 scr : Term scope
scr = TVar (⟨ "x" ⟩ inHere)

@0 sizes : Nat → Index → Nat
sizes k (Suc (Suc Zero)) = k
sizes k _ = 0

module Checked {{@0 sig : Signature}} (fl : Fuel) (s : SC.Scoped.WfFullSignature rs sig)
    (@0 ok : SC.Scoped.checkRawSignature rs fl ≡ Right (sig , s)) (f : NameIn defScope) where

  private module @0 R = ST.Run rs {{sig}} natural (λ (_ : Nat) → nameInNat f) sizes

  @0 graph : List CallEdge
  graph = R.graph (R.certificate s)

  @0 matrix : Order → CallMat
  matrix o = (OLe ∷ OUn ∷ OUn ∷ []) ∷
             (OUn ∷ OUn ∷ o ∷ []) ∷
             (OUn ∷ OUn ∷ OLt ∷ []) ∷ []

  @0 Present : Order → Set
  Present o = edgeInBool (MkCallEdge (nameInNat f) (Suc (Suc (Suc Zero)))
    (nameInNat f) (matrix o)) graph ≡ True

  @0 find-edge : Maybe (Σ[ o ∈ Order ] Present o)
  find-edge = search (OLt ∷ OLe ∷ OUn ∷ [])
    where
    @0 search : List Order → Maybe (Σ[ o ∈ Order ] Present o)
    search [] = Nothing
    search (o ∷ os) with edgeInBool (MkCallEdge (nameInNat f) (Suc (Suc (Suc Zero)))
      (nameInNat f) (matrix o)) graph in eq
    ... | True = Just (o , eq)
    ... | False = search os

  @0 call : Term ε → Term ε → Term ε
  call n xs = TApp (TApp (TDef f) n) xs

  -- A closed, nondependent binary signature. No datatype names or
  -- constructor positions occur in the call typing lemma.
  @0 arrow : Type ε → Type ε → Type ε
  arrow A L = El levelSort (TPi QOmega "x" A
    (El levelSort (TPi QOmega "x" (substType SNil L) (substType SNil A))))

  @0 typed : ∀ {A L n xs} → getType sig f ≡ arrow A L →
    CtxEmpty ⊢ n ∶ A → CtxEmpty ⊢ xs ∶ L → CtxEmpty ⊢ call n xs ∶ A
  typed {A} {L} {n} {xs} decl p q =
    let fun = transport (λ B → CtxEmpty ⊢ TDef f ∶ B) decl TyDef
        θ = idSubst (singScope CtxEmpty) ▹ "x" ↦ n
        τ = idSubst (singScope CtxEmpty) ▹ "x" ↦ xs
        ρ = liftBindSubst {x = "x"} {y = "x"} θ
        dom = trans (substType-comp SNil θ L) (substType-SNil-id L)
        arg = transport (λ B → CtxEmpty ⊢ xs ∶ B) (sym dom) q
        cod = trans (cong (substType τ) (substType-comp SNil ρ A))
          (trans (substType-comp SNil τ A) (substType-SNil-id A))
    in transport (λ B → CtxEmpty ⊢ call n xs ∶ B) cod (TyApp (TyApp fun p) arg)

  record Scheme : Set₁ where
    field
      A L : Type ε
      E : Term ε → Set
      d : NameData
      nil cons : NameDataCon d
      nil-fields : TermS ε (dataFieldScope nil)
      fields : Term ε → Term ε → TermS ε (dataFieldScope cons)
      change : Term ε → Term ε → Term ε
      arms : Branches scope d (AllNameCon d)
      motive : Type (scope ◂▸ dataIxScope d ▸ "x")
      base : Term (scope ◂▸ dataFieldScope nil)
      again : Term (scope ◂▸ dataFieldScope cons)
      declaration : getType sig f ≡ arrow A L
      definition : getBody sig f ≡ Just (TLam "x" (TLam "x"
        (TCase {x = "x"} d (sing (dataIxScope d)) scr arms motive)))
      nil-hit : lookupBranch arms nil ≡ Just (sing (dataFieldScope nil) , base)
      cons-hit : lookupBranch arms cons ≡ Just (sing (dataFieldScope cons) , again)
      nil-law : ∀ n xs → substTerm (extSubst (close n xs) nil-fields) base ≡ n
      cons-law : ∀ n xs m ms → substTerm (extSubst (close n xs) (fields m ms)) again ≡
        call (change n m) ms
      advance : ∀ {n m} → SR.Preserved n A → E m → SR.Preserved (change n m) A
      witness : Σ[ o ∈ Order ] Present o
  @0 below : ∀ o k → SatOrd o zero (suc k)
  below OUn k = tt
  below OLe k = z≤n
  below OLt k = s≤s z≤n

  @0 access : ∀ k → Access (R.G.Related graph) k
  access = R.from-raw fl s ok (R.G.Related graph) (λ _ _ h → h)

  @0 unchanged : ∀ k → R.G.Related graph k k → ⊥
  unchanged k e = no-chain (λ _ → k) (access k) (λ _ → e)

  module Run (@0 shape : Scheme) where
    open module @0 S = Scheme shape

    @0 empty : Term ε
    empty = TDataCon {d = d} nil nil-fields
    @0 pair : Term ε → Term ε → Term ε
    pair m ms = TDataCon {d = d} cons (fields m ms)

    data Items : Term ε → Nat → Set where
      stop : ∀ {xs} → CtxEmpty ⊢ xs ∶ L → EvalC xs empty → Items xs zero
      cell : ∀ {xs m ms k} → CtxEmpty ⊢ xs ∶ L → EvalC xs (pair m ms) →
        E m → Items ms k → Items xs (suc k)

    record Inputs (k : Nat) : Set where
      constructor args
      field
        seed xs : Term ε
        initial : SR.Preserved seed A
        spine : Items xs k

    @0 start : ∀ k → Inputs k → Term ε
    start _ (args n xs _ _) = call n xs
    module @0 Rec = RP.Calls (R.G.Related graph) Inputs start (λ _ _ → A)

    @0 edge : ∀ k → R.G.Related graph (suc k) k
    edge k = R.G.realize (Suc (Suc (Suc Zero))) (matrix (fst witness)) (snd witness)
      ((z≤n , tt , tt , tt) , (tt , tt , below (fst witness) k , tt) , (tt , tt , ≤ℕ-refl , tt) , tt)

    opaque
      unfolding ScopeThings
      @0 body : Term scope
      body = TCase {x = "x"} d (sing (dataIxScope d)) scr arms motive

      @0 done : ∀ n xs → EvalC xs empty → Same (call n xs) n
      done n xs ev = compose (RP.binary {f = f} body definition n xs)
        (compose (open-case {x = "x"} {d = d} {r = sing (dataIxScope d)} {m = motive}
          {bs = arms} (close n xs) scr nil {fields = nil-fields} {body = base} ev nil-hit)
          (equal (nil-law n xs)))

      @0 descend : ∀ n xs m ms → EvalC xs (pair m ms) →
        Same (call n xs) (call (change n m) ms)
      descend n xs m ms ev = compose (RP.binary {f = f} body definition n xs)
        (compose (open-case {x = "x"} {d = d} {r = sing (dataIxScope d)} {m = motive}
          {bs = arms} (close n xs) scr cons {fields = fields m ms} {body = again} ev cons-hit)
          (equal (cons-law n xs m ms)))

    @0 fold : ∀ {xs k} → Items xs k → Term ε → Term ε
    fold (stop _ _) n = n
    fold (cell {m = m} _ _ _ rest) n = fold rest (change n m)

    @0 simulate : ∀ {xs k} (ts : Items xs k) n → Same (call n xs) (fold ts n)
    simulate (stop _ ev) n = done n _ ev
    simulate (cell {m = m} {ms} _ ev _ rest) n =
      compose (descend n _ m ms ev) (simulate rest (change n m))

    @0 step : Rec.Step
    step zero rec (args n xs p (stop q ev)) =
      RP.rewind (done n xs ev) (typed declaration (SR.Preserved.original p) q) p
    step (suc k) rec (args n xs p (cell {m = m} {ms} q ev h tail)) =
      RP.rewind (descend n xs m ms ev) (typed declaration (SR.Preserved.original p) q)
        (rec k (edge k) (args (change n m) ms (advance p h) tail))

    @0 preserve : ∀ {k n xs} → SR.Preserved n A → Items xs k →
      SR.Preserved (call n xs) A
    preserve {k} {n} {xs} p ts = Rec.prove access step k (args n xs p ts)
