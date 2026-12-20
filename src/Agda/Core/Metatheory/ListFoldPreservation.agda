{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Checkers.Converter using (synEqTerm)
open import Agda.Core.Metatheory.DependentTransport using (same-type)
open import Agda.Core.TCM.Instances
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
import Agda.Core.Metatheory.FoldUpdate as U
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

  -- The reader only suggests an update. Reconstruct the entire recursive
  -- arm before accepting it, including the target and the tail argument.
  module Recognize (A L : Type ε) (d : NameData) (nil cons : NameDataCon d)
      (base : Term (scope ◂▸ dataFieldScope nil))
      (tail : Term (scope ◂▸ dataFieldScope cons))
      (motive : Type (scope ◂▸ dataIxScope d ▸ "x"))
      (Op : Set) (update : Op → Term (scope ◂▸ dataFieldScope cons)) where

    @0 again : Op → Term (scope ◂▸ dataFieldScope cons)
    again op = TApp (TApp (TDef f) (update op)) tail

    @0 body : Branches scope d (AllNameCon d) → Term ε
    body bs = TLam "x" (TLam "x" (TCase {x = "x"} d (sing (dataIxScope d)) scr bs motive))

    record Match (op : Op) : Set where
      constructor hit
      field
        arms : Branches scope d (AllNameCon d)
        decl : getType sig f ≡ arrow A L
        def : getBody sig f ≡ Just (body arms)
        empty-arm : lookupBranch arms nil ≡ Just (sing (dataFieldScope nil) , base)
        step-arm : lookupBranch arms cons ≡ Just (sing (dataFieldScope cons) , again op)
        edge : Σ[ o ∈ Order ] Present o

    @0 out : (u : Maybe (Term ε)) → Maybe
      (Σ[ bs ∈ Branches scope d (AllNameCon d) ] u ≡ Just (body bs))
    out (Just (TLam x (TLam y (TCase {x = z} e (sing _) t bs m)))) =
      ifDec ((x == "x") ⟨ isEquality x "x" ⟩) (λ { {{refl}} →
        ifDec ((y == "x") ⟨ isEquality y "x" ⟩) (λ { {{refl}} →
          ifDec ((z == "x") ⟨ isEquality z "x" ⟩) (λ { {{refl}} →
            ifDec (decNamesIn e d) (λ { {{refl}} → do
              Erased refl ← synEqTerm t scr
              Erased refl ← same-type m motive
              Just (bs , refl) }) Nothing }) Nothing }) Nothing }) Nothing
    out _ = Nothing

    @0 arm : ∀ {c : NameDataCon d} (u : Maybe (Singleton (dataFieldScope c) ×
      Term (scope ◂▸ dataFieldScope c))) (v : Term (scope ◂▸ dataFieldScope c)) →
      Maybe (u ≡ Just (sing (dataFieldScope c) , v))
    arm (Just (sing _ , t)) v = do
      Erased eq ← synEqTerm t v
      Just (cong (λ w → Just (sing _ , w)) eq)
    arm Nothing v = Nothing

    @0 detect : (Term (scope ◂▸ dataFieldScope cons) → Maybe Op) →
      Maybe (Σ[ op ∈ Op ] Match op)
    detect read = do
      Erased ty ← same-type (getType sig f) (arrow A L)
      bs , def ← out (getBody sig f)
      p ← arm {nil} (lookupBranch bs nil) base
      op ← candidate (lookupBranch bs cons)
      q ← arm {cons} (lookupBranch bs cons) (again op)
      w ← find-edge
      Just (op , hit bs ty def p q w)
      where
      @0 candidate : Maybe (Singleton (dataFieldScope cons) ×
        Term (scope ◂▸ dataFieldScope cons)) → Maybe Op
      candidate (Just (_ , TApp (TApp (TDef _) v) _)) = read v
      candidate _ = Nothing

    -- The representation supplies the field layout once. Substitution of
    -- the recursive call follows from the update and tail equations.
    @0 assemble : ∀ {op} → Match op →
      (E : Term ε → Set) →
      (us : TermS ε (dataFieldScope nil)) →
      (vs : Term ε → Term ε → TermS ε (dataFieldScope cons)) →
      (change : Term ε → Term ε → Term ε) →
      (∀ n xs → substTerm (extSubst (close n xs) us) base ≡ n) →
      (∀ n xs m ms → substTerm (extSubst (close n xs) (vs m ms)) tail ≡ ms) →
      (∀ n xs m ms → substTerm (extSubst (close n xs) (vs m ms)) (update op) ≡ change n m) →
      (∀ {n m} → SR.Preserved n A → E m → SR.Preserved (change n m) A) →
      Scheme
    assemble {op} (hit bs ty def p q w) E us vs change seed rest inst advance = record
      { A = A ; L = L ; E = E ; d = d ; nil = nil ; cons = cons
      ; nil-fields = us ; fields = vs ; change = change ; arms = bs ; motive = motive
      ; base = base ; again = again op ; declaration = ty ; definition = def
      ; nil-hit = p ; cons-hit = q ; nil-law = seed
      ; cons-law = λ n xs m ms → cong₂ call (inst n xs m ms) (rest n xs m ms)
      ; advance = advance ; witness = w }

  -- Recover variable positions and substitution laws from the field scopes.
  -- No particular datatype, constructor index or field name is required.
  record EmptyLayout (r : RScope Name) : Set where
    field
      base : Term (scope ◂▸ r)
      us : TermS ε r
      seed : ∀ n xs → substTerm (extSubst (close n xs) us) base ≡ n

  record CellLayout (r : RScope Name) : Set where
    field
      acc element rest : Term (scope ◂▸ r)
      vs : Term ε → Term ε → TermS ε r
      acc-law : ∀ n xs m ms → substTerm (extSubst (close n xs) (vs m ms)) acc ≡ n
      element-law : ∀ n xs m ms → substTerm (extSubst (close n xs) (vs m ms)) element ≡ m
      rest-law : ∀ n xs m ms → substTerm (extSubst (close n xs) (vs m ms)) rest ≡ ms

  opaque
    unfolding ScopeThings RScope extScope subExtScope
    @0 empty-layout : ∀ {r} → r ≡ mempty → EmptyLayout r
    empty-layout refl = record
      { base = TVar (⟨ "x" ⟩ (inThere inHere)) ; us = TSNil ; seed = λ _ _ → refl }

    @0 cell-layout : ∀ {r a b} → r ≡ (a ◂ b ◂ mempty) → CellLayout r
    cell-layout {a = a} {b} refl = record
      { acc = TVar (⟨ "x" ⟩ (inThere (inThere (inThere inHere))))
      ; element = TVar (⟨ a ⟩ (inThere inHere)) ; rest = TVar (⟨ b ⟩ inHere)
      ; vs = λ m ms → TSCons m (TSCons ms TSNil)
      ; acc-law = λ _ _ _ _ → refl ; element-law = λ _ _ _ _ → refl
      ; rest-law = λ _ _ _ _ → refl }

  module Standard (A L : Type ε) (d : NameData) (nil cons : NameDataCon d)
      (@0 empty : EmptyLayout (dataFieldScope nil))
      (@0 cell : CellLayout (dataFieldScope cons))
      (motive : Type (scope ◂▸ dataIxScope d ▸ "x"))
      (Op : Set) (@0 change : ∀ {@0 α} → Op → Term α → Term α → Term α) where
    private
      open module @0 Z = EmptyLayout empty
      open module @0 K = CellLayout cell
    open module @0 Search = Recognize A L d nil cons base rest motive Op
      (λ op → change op acc element) public using (Match; module Match; hit; detect)

    @0 build : ∀ {op} → Match op → (E : Term ε → Set) →
      (∀ {@0 α} (σ : Subst α ε) n m →
        substTerm σ (change op n m) ≡ change op (substTerm σ n) (substTerm σ m)) →
      (∀ {n m} → SR.Preserved n A → E m → SR.Preserved (change op n m) A) →
      Scheme
    build {op} p E stable advance =
      Recognize.assemble A L d nil cons base rest motive Op (λ o → change o acc element)
        p E us vs (change op) seed rest-law
        (λ n xs m ms → trans (stable (extSubst (close n xs) (vs m ms)) acc element)
          (cong₂ (change op) (acc-law n xs m ms) (element-law n xs m ms))) advance

  opaque
    unfolding ScopeThings RScope
    @0 read-empty : ∀ r → Maybe (EmptyLayout r)
    read-empty [] = Just (empty-layout refl)
    read-empty _ = Nothing

    @0 read-cell : ∀ r → Maybe (CellLayout r)
    read-cell (Erased a ∷ Erased b ∷ []) = Just (cell-layout {a = a} {b = b} refl)
    read-cell _ = Nothing

  module Discover (A L : Type ε) (d : NameData) (nil cons : NameDataCon d)
      (Op : Set) (@0 change : ∀ {@0 α} → Op → Term α → Term α → Term α) where
    module @0 S (z : EmptyLayout (dataFieldScope nil)) (k : CellLayout (dataFieldScope cons)) =
      Standard A L d nil cons z k (substType SNil A) Op change
      using (Match; detect; build)

    record Found : Set where
      constructor found
      field
        z : EmptyLayout (dataFieldScope nil)
        k : CellLayout (dataFieldScope cons)
        op : Op
        match : S.Match z k op

    -- Supply the seed and head in the actual branch scope to the reader.
    @0 search : (∀ {@0 α} → Term α → Term α → Term α → Maybe Op) → Maybe Found
    search read = do
      z ← read-empty (dataFieldScope nil)
      k ← read-cell (dataFieldScope cons)
      op , p ← S.detect z k (read (CellLayout.acc k) (CellLayout.element k))
      Just (found z k op p)

    @0 scheme : (p : Found) → (E : Term ε → Set) →
      (∀ {@0 α} (σ : Subst α ε) n m →
        substTerm σ (change (Found.op p) n m) ≡
          change (Found.op p) (substTerm σ n) (substTerm σ m)) →
      (∀ {n m} → SR.Preserved n A → E m → SR.Preserved (change (Found.op p) n m) A) →
      Scheme
    scheme (found z k op p) = S.build z k p

  -- For an unindexed, unparameterized list, reconstruct both closed
  -- types and try the two constructor orientations from the stored case.
  module Auto (Op : Set) (@0 change : ∀ {@0 α} → Op → Term α → Term α → Term α) where
    record Result : Set where
      constructor result
      field
        A L : Type ε
        d : NameData
        nil cons : NameDataCon d
        evidence : Discover.Found A L d nil cons Op change

      @0 operation : Op
      operation = Discover.Found.op evidence

      @0 build : (E : Term ε → Set) →
        (∀ {@0 α} (σ : Subst α ε) n m →
          substTerm σ (change operation n m) ≡
            change operation (substTerm σ n) (substTerm σ m)) →
        (∀ {n m} → SR.Preserved n A → E m → SR.Preserved (change operation n m) A) →
        Scheme
      build = Discover.scheme A L d nil cons Op change evidence

    module Scan (@0 read : ∀ {@0 α} → Term α → Term α → Term α → Maybe Op) where
      @0 try : (A L : Type ε) (d : NameData) → NameDataCon d → NameDataCon d → Maybe Result
      try A L d c e = result A L d c e <$> Discover.search A L d c e Op change read

      @0 choose : ∀ {@0 α} (A : Type ε) (d : NameData) {@0 cs : RScope (NameDataCon d)} → Branches α d cs → Maybe Result
      choose A d (BsCons (BBranch (sing c) _ _) (BsCons (BBranch (sing e) _ _) BsNil)) = do
        p ← read-empty (dataParScope d)
        q ← read-empty (dataIxScope d)
        let L = El levelSort (TData d (EmptyLayout.us p) (EmptyLayout.us q))
        first A L d c e
        where
        @0 first : (A L : Type ε) (d : NameData) → NameDataCon d → NameDataCon d → Maybe Result
        first A L d c e with try A L d c e
        ... | Just r = Just r
        ... | Nothing = try A L d e c
      choose _ _ _ = Nothing

      @0 inspect : Type ε → Maybe (Term ε) → Maybe Result
      inspect (El _ (TPi _ _ A _)) (Just (TLam _ (TLam _ (TCase d _ _ bs _)))) = choose A d bs
      inspect _ _ = Nothing

      @0 run : Maybe Result
      run = inspect (getType sig f) (getBody sig f)

  -- The only external choices are the element type and what a caller
  -- can establish about each head. The update comes from the body.
  module Synthesis (H : Type ε) (E : Term ε → Set)
      (@0 typed : ∀ {m} → E m → CtxEmpty ⊢ m ∶ H)
      (@0 selected : Maybe (∀ {m} → E m → SR.Preserved m H)) where
    module @0 Parser = Auto (Term U.γ) U.apply
    @0 select : (A : Type ε) → Maybe (∀ {m} → E m → SR.Preserved m A)
    select A = do
      Erased refl ← same-type A H
      selected

    module @0 Update (A : Type ε) = U.Check.Evidence A H E typed (select A)

    record Certificate : Set where
      constructor certified
      field
        parsed : Parser.Result
        advance : Update.Keeps (Parser.Result.A parsed) (Parser.Result.operation parsed)

      @0 scheme : Scheme
      scheme = Parser.Result.build parsed E (U.stable (Parser.Result.operation parsed)) advance

    @0 complete : Parser.Result → Maybe Certificate
    complete p =
      finish p (Update.compile (Parser.Result.A p) (Parser.Result.operation p))
      where
      @0 finish : (p : Parser.Result) → Maybe (Update.Keeps (Parser.Result.A p) (Parser.Result.operation p)) → Maybe Certificate
      finish p Nothing = Nothing
      finish p (Just h) = Just (certified p h)

    @0 infer : Maybe Certificate
    infer = Parser.Scan.run U.read >>= complete

  -- Choose a sufficient head predicate from the actual constructor
  -- telescope. Try typing alone before asking for head evaluation.
  module Automatic where
    module @0 Parser = Auto (Term U.γ) U.apply
    module @0 Weak (H : Type ε) = Synthesis H (λ m → CtxEmpty ⊢ m ∶ H) (λ p → p) Nothing
    module @0 Strong (H : Type ε) = Synthesis H (λ m → SR.Preserved m H)
      SR.Preserved.original (Just (λ p → p))

    data Result : Set where
      typing-only : ∀ H → Weak.Certificate H → Result
      evaluated : ∀ H → Strong.Certificate H → Result

    @0 scheme : Result → Scheme
    scheme (typing-only H p) = Weak.Certificate.scheme H p
    scheme (evaluated H p) = Strong.Certificate.scheme H p

    @0 first : ∀ {@0 r} → Telescope ε r → Maybe (Type ε)
    first EmptyTel = Nothing
    first (ExtendTel _ _ a _) = Just a

    @0 choose : (H : Type ε) → Parser.Result → Maybe Result
    choose H p with Weak.complete H p
    ... | Just q = Just (typing-only H q)
    ... | Nothing = evaluated H <$> Strong.complete H p

    @0 infer : Maybe Result
    infer = do
      p ← Parser.Scan.run U.read
      let d = Parser.Result.d p
          c = Parser.Result.cons p
      pars ← read-empty (dataParScope d)
      H ← first (instConIndTel (sigCons sig d c) (EmptyLayout.us pars))
      choose H p
