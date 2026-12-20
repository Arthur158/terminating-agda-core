{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce using (lookupBranch)
open import Agda.Core.Rules.Termination
open import Agda.Core.Metatheory.SpineReplay using (Same; backward; beta; annotation; local-let; open-case)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (lookupSubst-cons-there-c)
open import Agda.Core.Metatheory.CoreMetatheory using (maxNat; VecVal; SatMat; SatOrd)
open import Agda.Core.Metatheory.ErasureCorrectness using (EvalC; EvCDataCon)
open import Agda.Core.Metatheory.ErasedCorrectness using (⊥-elim)
open import Agda.Core.Metatheory.CheckerCompleteness using (_≤F_)
import Agda.Core.Metatheory.ConstructorRanks as H

module Agda.Core.Metatheory.FiniteCases
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals

-- Every scoped constructor occurs in the full branch index. This is
-- positional membership, independent of the spelling of a name.
data Member {A : Set} (a : A) : @0 RScope A → Set where
  here : ∀ {@0 xs} → Member a (a ◂ xs)
  there : ∀ {@0 b xs} → Member a xs → Member a (b ◂ xs)
opaque
  unfolding RScope ScopeThings mapRScope rScopeToRScopeNameInR AllNameCon
  @0 mapped : ∀ {A B : Set} (f : A → B) {a xs} →
    Member a xs → Member (f a) (mapRScope f xs)
  mapped f here = here
  mapped f (there p) = there (mapped f p)
  @0 listed : ∀ (xs : RScope Name) (c : NameInR xs) → Member c (rScopeToRScopeNameInR xs)
  listed [] (⟨ _ ⟩ (_ ⟨ () ⟩))
  listed (Erased _ ∷ xs) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) = here
  listed (Erased _ ∷ xs) (⟨ y ⟩ (Suc i ⟨ IsSucR p ⟩)) =
    there (mapped (λ where (⟨ _ ⟩ t) → ⟨ _ ⟩ (inRThere t)) (listed xs (⟨ y ⟩ (i ⟨ p ⟩))))
  @0 present : ∀ {d} (c : NameDataCon d) → Member c (AllNameCon d)
  present {d} = listed (G.dataConstructors d)
-- One constructor family throughout the tree. The fragment checks
-- computational shape only. It makes no claim about typing or indices.
module Family (d : NameData) where
  private variable
    @0 α : Scope Name
    @0 β : RScope Name
    @0 x : Name
    θ : Subst α mempty
    t u : Term mempty
    n : Nat

  mutual
    data Tree (t : Term mempty) : Nat → Set where
      node : ∀ {c : NameDataCon d} {ts n} →
        EvalC t (TDataCon {d = d} c ts) → Trees ts n → Tree t n

    data Trees : ∀ {@0 β} → TermS mempty β → Nat → Set where
      nil : Trees TSNil zero
      cons : ∀ {@0 β x} {t m n} {ts : TermS mempty β} →
        Tree t m → Trees ts n → Trees (TSCons {x = x} t ts) (maxNat (suc m) n)

  mutual
    @0 finite : Tree t n → H.Finite t n
    finite (node e ts) = H.node e (forest ts)

    @0 forest : ∀ {ts : TermS mempty β} → Trees ts n → H.Forest ts n
    forest nil = H.nil
    forest (cons p ps) = H.cons (finite p) (forest ps)

  @0 Value : Term mempty → Set
  Value t = Σ[ n ∈ Nat ] Tree t n

  @0 rewind : Same t u → Value u → Value t
  rewind eq (n , node p ps) = n , node (backward eq p) ps

  @0 Inputs : Subst α mempty → Set
  Inputs θ = ∀ i → Value (substTerm θ (TVar i))

  opaque
    unfolding ScopeThings
    @0 empty : Inputs SNil
    empty (⟨ _ ⟩ (_ ⟨ () ⟩))

    @0 extend : Inputs θ → Value t → Inputs (θ ▹ x ↦ t)
    extend ρ p (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) = p
    extend {θ = θ} {t} {x} ρ p (⟨ y ⟩ (Suc k ⟨ IsSuc q ⟩)) =
      transport Value (sym (lookupSubst-cons-there-c {y = x} θ t y (k ⟨ q ⟩))) (ρ (⟨ y ⟩ (k ⟨ q ⟩)))

  opaque
    unfolding ScopeThings RScope extScope
    @0 enter : (r : Singleton β) (ts : TermS mempty β) →
      Inputs θ → Trees ts n → Inputs (extSubst θ ts)
    enter (sing []) TSNil ρ nil = ρ
    enter {θ = θ} (sing (Erased x ∷ xs)) (TSCons t ts) ρ (cons p ps) =
      enter {θ = θ ▹ x ↦ t} (sing xs) ts (extend {θ = θ} {x = x} ρ (_ , p)) ps

  -- A table entry proves evaluation for every finite input of this
  -- family. In particular it must handle suspended constructor fields.
  @0 Action : NameIn defScope → Set
  Action f = ∀ u → Value u → Value (TApp (TDef f) u)

  @0 Table : Set
  Table = (f : NameIn defScope) → Maybe (Action f)

  data Registered {@0 A : Set} : @0 Maybe A → Set where
    present-entry : ∀ {@0 a} → Registered (Just a)

  @0 registered? : ∀ {A : Set} (m : Maybe A) → Maybe (Registered m)
  registered? Nothing = Nothing
  registered? (Just _) = Just present-entry

  @0 registered-complete : ∀ {A : Set} (m : Maybe A) (p : Registered m) →
    registered? m ≡ Just p
  registered-complete (Just _) present-entry = refl

  @0 apply-entry : ∀ {A : Set} (m : Maybe A) → Registered m → A
  apply-entry (Just a) present-entry = a

  module WithCalls (@0 table : Table) where
    mutual
      data Expr {@0 α : Scope Name} : Term α → Set where
        var : ∀ i → Expr (TVar i)
        con : ∀ {c : NameDataCon d} {ts} → Fields ts → Expr (TDataCon {d = d} c ts)
        ann : ∀ {e A} → Expr e → Expr (TAnn e A)
        local-bind : ∀ {x e b} → Expr e → Expr b → Expr (TLet x e b)
        app : ∀ {x b e} → Expr e → Expr b → Expr (TApp (TLam x b) e)
        invoke : ∀ {f e} → Registered (table f) → Expr e → Expr (TApp (TDef f) e)
        match : ∀ {x r e m} {bs : Branches α d (AllNameCon d)} → Expr e → Arms bs → Expr (TCase {x = x} d r e bs m)

      data Fields {@0 α : Scope Name} : ∀ {@0 β} → TermS α β → Set where
        none : Fields TSNil
        more : ∀ {@0 β x} {e} {es : TermS α β} →
          Expr e → Fields es → Fields (TSCons {x = x} e es)

      data Arms {@0 α : Scope Name} : ∀ {@0 cs : RScope (NameDataCon d)} → Branches α d cs → Set where
        end : Arms {α = α} BsNil
        arm : ∀ {c : NameDataCon d} {@0 cs : RScope (NameDataCon d)} {r : Singleton (dataFieldScope c)} {b : Term (α ◂▸ dataFieldScope c)} {bs : Branches α d cs} →
          Expr b → Arms bs → Arms (BsCons (BBranch (sing c) r b) bs)


    opaque
      unfolding RScope
      @0 skip : ∀ {h c : NameDataCon d} {cs : RScope (NameDataCon d)} →
        (h ≡ c → ⊥) → Member c (h ◂ cs) → Member c cs
      skip neq here = ⊥-elim (neq refl)
      skip _ (there p) = p
      @0 absent : ∀ {c : NameDataCon d} → Member c mempty → ⊥
      absent ()
    mutual
      @0 close : (θ : Subst α mempty) → Inputs θ → ∀ e → Expr e → Value (substTerm θ e)
      close θ ρ (TVar i) (var _) = ρ i
      close θ ρ (TDataCon c ts) (con h) with close-fields θ ρ ts h
      ... | n , ps = n , node EvCDataCon ps
      close θ ρ (TAnn e A) (ann p) = rewind annotation (close θ ρ e p)
      close θ ρ (TLet x e b) (local-bind p q) = rewind (local-let θ e b)
        (close (θ ▹ x ↦ substTerm θ e) (extend {θ = θ} {x = x} ρ (close θ ρ e p)) b q)
      close θ ρ (TApp (TLam x b) e) (app p q) = rewind (beta θ b (substTerm θ e))
        (close (θ ▹ x ↦ substTerm θ e) (extend {θ = θ} {x = x} ρ (close θ ρ e p)) b q)
      close θ ρ (TApp (TDef f) e) (invoke hit p) =
        apply-entry (table f) hit (substTerm θ e) (close θ ρ e p)
      close θ ρ (TCase {x = x} _ r e bs m) (match p arms) with close θ ρ e p
      ... | n , node {c} {ts} ev kids =
        close-arm θ ρ c ts kids bs arms (present c)
          (λ rf b hit → rewind (open-case {x = x} {r = r} {m = m} {bs = bs} θ e c ev hit))

      @0 close-fields : (θ : Subst α mempty) → Inputs θ → (es : TermS α β) → Fields es →
        Σ[ n ∈ Nat ] Trees (substTermS θ es) n
      close-fields θ ρ TSNil none = zero , nil
      close-fields θ ρ (TSCons e es) (more p ps) with close θ ρ e p | close-fields θ ρ es ps
      ... | m , h | n , hs = maxNat (suc m) n , cons h hs

      private
        @0 close-arm : ∀ {A : Set} {cs : RScope (NameDataCon d)} (θ : Subst α mempty) →
          Inputs θ → (c : NameDataCon d) (ts : TermS mempty (dataFieldScope c)) → Trees ts n →
          (bs : Branches α d cs) → Arms bs → Member c cs →
          (∀ rf b → lookupBranch bs c ≡ Just (rf , b) → Value (substTerm (extSubst θ ts) b) → A) → A
        close-arm θ ρ c ts kids BsNil end member k = ⊥-elim (absent member)
        close-arm θ ρ c ts kids (BsCons (BBranch (sing h) r b) bs) (arm q rest) member k
          with decNamesInR h c
        ... | False ⟨ neq ⟩ = close-arm θ ρ c ts kids bs rest (skip neq member) k
        ... | True ⟨ refl ⟩ = k r b refl
          (close (extSubst θ ts) (enter {θ = θ} r ts ρ kids) b q)


    -- Check every arm structurally, even those skipped on a particular
    -- input. An absurd branch needs separate unreachability evidence.
    mutual
      @0 inspect : (e : Term α) → Maybe (Expr e)
      inspect (TVar i) = Just (var i)
      inspect (TDataCon {d = h} c ts) with decNamesIn d h
      ... | False ⟨ _ ⟩ = Nothing
      ... | True ⟨ refl ⟩ = con <$> inspect-fields ts
      inspect (TAnn e A) = ann <$> inspect e
      inspect (TLet _ e b) = local-bind <$> inspect e <*> inspect b
      inspect (TApp (TLam _ b) e) = app <$> inspect e <*> inspect b
      inspect (TApp (TDef f) e) = invoke <$> registered? (table f) <*> inspect e
      inspect (TCase h r e bs m) with decNamesIn d h
      ... | False ⟨ _ ⟩ = Nothing
      ... | True ⟨ refl ⟩ = match <$> inspect e <*> inspect-arms bs
      inspect _ = Nothing

      @0 inspect-fields : (ts : TermS α β) → Maybe (Fields ts)
      inspect-fields TSNil = Just none
      inspect-fields (TSCons e es) = more <$> inspect e <*> inspect-fields es

      @0 inspect-arms : ∀ {cs : RScope (NameDataCon d)} (bs : Branches α d cs) → Maybe (Arms bs)
      inspect-arms BsNil = Just end
      inspect-arms (BsCons (BAbsurd _ _) _) = Nothing
      inspect-arms (BsCons (BBranch (sing _) _ b) bs) = arm <$> inspect b <*> inspect-arms bs

    mutual
      @0 complete : ∀ {e : Term α} (p : Expr e) → inspect e ≡ Just p
      complete (var _) = refl
      complete (con ps) with decNamesIn d d
      ... | False ⟨ neq ⟩ = ⊥-elim (neq refl)
      ... | True ⟨ refl ⟩ rewrite complete-fields ps = refl
      complete (ann p) rewrite complete p = refl
      complete (local-bind p q) rewrite complete p | complete q = refl
      complete (app p q) rewrite complete p | complete q = refl
      complete (invoke {f} hit p) rewrite registered-complete (table f) hit | complete p = refl
      complete (match p ps) with decNamesIn d d
      ... | False ⟨ neq ⟩ = ⊥-elim (neq refl)
      ... | True ⟨ refl ⟩ rewrite complete p | complete-arms ps = refl

      @0 complete-fields : ∀ {ts : TermS α β} (ps : Fields ts) → inspect-fields ts ≡ Just ps
      complete-fields none = refl
      complete-fields (more p ps) rewrite complete p | complete-fields ps = refl

      @0 complete-arms : ∀ {cs : RScope (NameDataCon d)} {bs : Branches α d cs}
        (ps : Arms bs) → inspect-arms bs ≡ Just ps
      complete-arms end = refl
      complete-arms (arm p ps) rewrite complete p | complete-arms ps = refl

    @0 Prefix : Index → List (Term α) → Set
    Prefix Zero _ = ⊤
    Prefix (Suc _) [] = ⊤
    Prefix (Suc k) (e ∷ es) = Expr e × Prefix k es

    module Call {@0 α : Scope Name} (ar : Index) (env : SizeEnv α) (ps : List (PatEq α))
      (θ : Subst α mempty) (v : VecVal) (f : H.Frame env ps θ v) (@0 ρ : Inputs θ) where
      module A = H.At ar env ps θ v f

      @0 heights : ∀ k es → Prefix k es → Σ[ ns ∈ List Nat ] A.Samples k es ns
      heights Zero _ _ = [] , A.stop
      heights (Suc k) [] _ = [] , A.missing
      heights (Suc k) (e ∷ es) (p , rest) with close θ ρ e p | heights k es rest
      ... | n , q | ns , qs = (n ∷ ns) , A.next (finite q) qs

      @0 eventual : ∀ k es → Prefix k es → ∀ gd guard (g : SatOrd gd guard (v Zero)) →
        Σ[ bound ∈ Fuel ] Σ[ w ∈ VecVal ] ∀ fl → bound ≤F fl →
          Σ[ p ∈ SatMat (buildCallMat gd ar k env ps es) w v ]
            A.certify fl gd guard g k es ≡ Just (w , p)
      eventual k es ok gd guard g with heights k es ok
      ... | ns , qs = A.sample-cost qs , A.read (guard ∷ ns) ,
        λ fl le → A.certified qs le gd guard g

  -- Existing clients keep the original syntax unless they supply a table.
  open WithCalls (λ _ → Nothing) public
