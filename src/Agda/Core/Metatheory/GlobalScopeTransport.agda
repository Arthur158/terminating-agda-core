{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.RawSignatureExtension using (Prefix; Slot; embed)
import Agda.Core.Metatheory.ScopedSignatureExtension as Map
open import Agda.Core.Metatheory.RawSignatureExtension using (start; keep)

module Agda.Core.Metatheory.GlobalScopeTransport where

private
  @0 Forward : ∀ {A B : Set} → (A → B) → Either String A → Either String B → Set
  Forward f l r = ∀ {x} → l ≡ Right x → r ≡ Right (f x)

  @0 unary : ∀ {A B C D : Set} {f : A → B} {g : C → D}
    (a : A → C) (b : B → D) → (∀ x → g (a x) ≡ b (f x)) →
    {l : Either String A} {r : Either String B} → Forward f l r →
    Forward g (a <$> l) (b <$> r)
  unary a b h {Left _} k ()
  unary a b h {Right x} k refl rewrite k refl | h x = refl

  @0 binary : ∀ {A B C D E F : Set} {f : A → B} {g : C → D} {h : E → F}
    (a : A → C → E) (b : B → D → F) → (∀ x y → h (a x y) ≡ b (f x) (g y)) →
    {l : Either String A} {r : Either String B} {m : Either String C} {n : Either String D} →
    Forward f l r → Forward g m n → Forward h (a <$> l <*> m) (b <$> r <*> n)
  binary a b eq {Left _} k j ()
  binary a b eq {Right x} {m = Left _} k j ()
  binary a b eq {Right x} {m = Right y} k j refl rewrite k refl | j refl | eq x y = refl

opaque
  unfolding ScopeThings SC.listToScope SC.scopeCheckNatInGo embed
  @0 slot : ∀ {xs ys} (p : Prefix xs ys) (n i : Nat) →
    Forward (embed p)
      (SC.scopeCheckNatInGo n i (sing (SC.listToScope rawDefName xs)))
      (SC.scopeCheckNatInGo n i (sing (SC.listToScope rawDefName ys)))
  slot start n i ()
  slot (keep {x} {xs} {ys} p) n i = go (i == n) (slot p n (i + 1))
    where
      @0 push : ∀ {zs} → Bool → Either String (Slot zs) → Either String (Slot (x ∷ zs))
      push b z = if b then Right (⟨ rawDefName x ⟩ (Zero ⟨ IsZero refl ⟩))
        else either Left (λ where (⟨ y ⟩ (k ⟨ q ⟩)) → Right (⟨ y ⟩ (Suc k ⟨ IsSuc q ⟩))) z

      @0 go : (b : Bool) {l : Either String (Slot xs)} {r : Either String (Slot ys)} →
        Forward (embed p) l r → Forward (embed (keep {x} p)) (push {xs} b l) (push {ys} b r)
      go True h refl = refl
      go False {Left _} h ()
      go False {Right (⟨ y ⟩ (k ⟨ q ⟩))} h refl rewrite h refl with embed p (⟨ y ⟩ (k ⟨ q ⟩))
      ... | ⟨ z ⟩ (j ⟨ t ⟩) = refl

data Simple : RawTerm → Set
data SimpleType : RawType → Set
data SimpleSort : RawSort → Set

data SimpleArgs : List RawTerm → Set
data SimpleBranches : List RawBranch → Set

data Simple where
  data′ : ∀ d {ps is} → SimpleArgs ps → SimpleArgs is → Simple (RData d ps is)
  con′ : ∀ d c {us} → SimpleArgs us → Simple (RDataCon d c us)
  rec′ : ∀ n {ps} → SimpleArgs ps → Simple (RRec n ps)
  build′ : ∀ n {us} → SimpleArgs us → Simple (RRecCon n us)
  proj′ : ∀ n {u} f → Simple u → Simple (RProj n u f)
  case′ : ∀ d {u bs a} → Simple u → SimpleBranches bs → SimpleType a → Simple (RCase d u bs a)
  var : ∀ i → Simple (RVar i)
  def : ∀ i → Simple (RDef i)
  lam : ∀ {u} → Simple u → Simple (RLam u)
  app : ∀ {u v} → Simple u → Simple v → Simple (RApp u v)
  let′ : ∀ {u v} → Simple u → Simple v → Simple (RLet u v)
  ann : ∀ {u a} → Simple u → SimpleType a → Simple (RAnn u a)
  pi′ : ∀ q {a b} → SimpleType a → SimpleType b → Simple (RPi q a b)
  sort′ : ∀ {s} → SimpleSort s → Simple (RSort s)
  level : Simple RLevel
  lz : Simple RLZero
  ls : ∀ {u} → Simple u → Simple (RLSuc u)
  lm : ∀ {u v} → Simple u → Simple v → Simple (RLMax u v)
  lit : ∀ l → Simple (RLit l)
  prim : ∀ t → Simple (RPrimTy t)

data SimpleArgs where
  nil : SimpleArgs []
  cons : ∀ {u us} → Simple u → SimpleArgs us → SimpleArgs (u ∷ us)

data SimpleBranches where
  done : SimpleBranches []
  arm : ∀ i {u bs} → Simple u → SimpleBranches bs → SimpleBranches (RBBranch i u ∷ bs)
  absurd′ : ∀ i {bs} → SimpleBranches bs → SimpleBranches (RBAbsurd i ∷ bs)

data SimpleType where
  el : ∀ {s u} → SimpleSort s → Simple u → SimpleType (REl s u)

data SimpleSort where
  typ : ∀ {u} → Simple u → SimpleSort (RSTyp u)
  sprop : ∀ {u} → Simple u → SimpleSort (RSProp u)
  sstrict : ∀ {u} → Simple u → SimpleSort (RSSSet u)
  sinf′ : ∀ n → SimpleSort (RSInf n)
  pinf : ∀ n → SimpleSort (RSPropInf n)
  sinf : ∀ n → SimpleSort (RSSSetInf n)

module Grow {xs ys} (p : Prefix xs ys) (ds : List RawDataEntry) (rs : List RawRecEntry) where
  private
    src = SC.buildGlobals (MkRawSignature xs ds rs)
    dst = SC.buildGlobals (MkRawSignature ys ds rs)
    module A = SC.Scoped (MkRawSignature xs ds rs)
    module B = SC.Scoped (MkRawSignature ys ds rs)
    module E = Map p ds rs
    open module @0 G = Globals src
    variable
      @0 α : Scope Name

  opaque
    unfolding Map.term SC.Scoped.ScopeCheckThings SC.scopeCheckNatIn RScope Globals.AllNameCon
    @0 global-slot : (n : Nat) → Forward (embed p)
      (SC.scopeCheckNatIn n A.singDefScope) (SC.scopeCheckNatIn n B.singDefScope)
    global-slot n with A.singDefScope | B.singDefScope
    ... | sing _ | sing _ = slot p n 0

    @0 tm : ∀ (r : Singleton α) {u} → Simple u →
      Forward E.term (A.scopeCheckTerm r u) (B.scopeCheckTerm r u)
    @0 ty : ∀ (r : Singleton α) {a} → SimpleType a →
      Forward E.ty (A.scopeCheckType r a) (B.scopeCheckType r a)
    @0 kind : ∀ (r : Singleton α) {s} → SimpleSort s →
      Forward E.kind (A.scopeCheckSort r s) (B.scopeCheckSort r s)
    @0 args : ∀ {@0 β} (r : Singleton α) (s : Singleton β) {us} → SimpleArgs us →
      Forward E.args (A.scopeCheckTermS r s us) (B.scopeCheckTermS r s us)
    @0 branches : ∀ (r : Singleton α) (d : NameData) {@0 cs}
      (c : SC.RList (NameDataCon d) cs) {bs} → SimpleBranches bs →
      Forward E.branches (A.scopeCheckBranches r d c bs) (B.scopeCheckBranches r d c bs)
    args r (sing []) nil refl = refl
    args r (sing []) (cons _ _) ()
    args r (sing (_ ∷ _)) nil ()
    args r (sing (Erased x ∷ xs′)) (cons h hs) =
      binary {f = E.term} {g = E.args} {h = E.args} (TSCons {{src}} {x = x})
        (TSCons {{dst}} {x = x}) (λ _ _ → refl) (tm r h) (args r (sing xs′) hs)
    tm r (data′ n {ps} {is} h j) with SC.scopeCheckNatIn n A.singDataScope
    ... | Left _ = λ ()
    ... | Right d with A.scopeCheckTermS r (A.singDataParScope d) ps in hp
    ...   | Left _ = λ ()
    ...   | Right vs with A.scopeCheckTermS r (A.singDataIxScope d) is in hi
    ...     | Left _ = λ ()
    ...     | Right ws rewrite args r (A.singDataParScope d) h hp | args r (A.singDataIxScope d) j hi = λ { refl → refl }
    tm r (con′ n k {us} h) with SC.scopeCheckNatIn n A.singDataScope
    ... | Left _ = λ ()
    ... | Right d with SC.scopeCheckNatInR k (A.singDataCons d)
    ...   | Left _ = λ ()
    ...   | Right c with A.scopeCheckTermS r (A.singDataFieldScope {d} c) us in hu
    ...     | Left _ = λ ()
    ...     | Right vs rewrite args r (A.singDataFieldScope {d} c) h hu = λ { refl → refl }
    tm r (rec′ n {ps} h) with SC.scopeCheckNatIn n A.singRecScope
    ... | Left _ = λ ()
    ... | Right k with A.scopeCheckTermS r (A.singRecParScope k) ps in hp
    ...   | Left _ = λ ()
    ...   | Right vs rewrite args r (A.singRecParScope k) h hp = λ { refl → refl }
    tm r (build′ n {us} h) with SC.scopeCheckNatIn n A.singRecScope
    ... | Left _ = λ ()
    ... | Right k with A.scopeCheckTermS r (A.singRecFieldScope k) us in hu
    ...   | Left _ = λ ()
    ...   | Right vs rewrite args r (A.singRecFieldScope k) h hu = λ { refl → refl }
    tm r (proj′ n {u} f h) with SC.scopeCheckNatIn n A.singRecScope
    ... | Left _ = λ ()
    ... | Right k with SC.scopeCheckNatInR f (A.singRecFieldScope k)
    ...   | Left _ = λ ()
    ...   | Right l with A.scopeCheckTerm r u in hu
    ...     | Left _ = λ ()
    ...     | Right v rewrite tm r h hu = λ { refl → refl }
    tm r (case′ n {u} {bs} {a} h j l) with SC.scopeCheckNatIn n A.singDataScope
    ... | Left _ = λ ()
    ... | Right d with A.scopeCheckTerm r u in hu
    ...   | Left _ = λ ()
    ...   | Right v with A.scopeCheckBranches r d (A.allConRun d) bs in hb
    ...     | Left _ = λ ()
    ...     | Right vs with A.scopeCheckType (singBind {x = "x"} (singExtScope r (A.singDataIxScope d))) a in ha
    ...       | Left _ = λ ()
    ...       | Right b rewrite tm r h hu | branches r d (A.allConRun d) j hb
        | ty (singBind {x = "x"} (singExtScope r (A.singDataIxScope d))) l ha = λ { refl → refl }
    tm r (var i) = unary {f = id} {g = E.term} (TVar {{src}}) (TVar {{dst}}) (λ _ → refl) id
    tm r (def i) = unary {f = embed p} {g = E.term} (TDef {{src}}) (TDef {{dst}}) (λ _ → refl) (global-slot i)
    tm r (lam h) = unary {f = E.term} {g = E.term} (TLam {{src}} "x") (TLam {{dst}} "x") (λ _ → refl) (tm (singBind r) h)
    tm r (app h j) = binary {f = E.term} {g = E.term} {h = E.term} (TApp {{src}}) (TApp {{dst}}) (λ _ _ → refl) (tm r h) (tm r j)
    tm r (let′ h j) = binary {f = E.term} {g = E.term} {h = E.term} (TLet {{src}} "x") (TLet {{dst}} "x") (λ _ _ → refl) (tm r h) (tm (singBind r) j)
    tm r (ann h j) = binary {f = E.term} {g = E.ty} {h = E.term} (TAnn {{src}}) (TAnn {{dst}}) (λ _ _ → refl) (tm r h) (ty r j)
    tm r (pi′ q h j) = binary {f = E.ty} {g = E.ty} {h = E.term} (TPi {{src}} q "x") (TPi {{dst}} q "x") (λ _ _ → refl) (ty r h) (ty (singBind r) j)
    tm r (sort′ h) = unary {f = E.kind} {g = E.term} (TSort {{src}}) (TSort {{dst}}) (λ _ → refl) (kind r h)
    tm r level refl = refl
    tm r lz refl = refl
    tm r (ls h) = unary {f = E.term} {g = E.term} (TLSuc {{src}}) (TLSuc {{dst}}) (λ _ → refl) (tm r h)
    tm r (lm h j) = binary {f = E.term} {g = E.term} {h = E.term} (TLMax {{src}}) (TLMax {{dst}}) (λ _ _ → refl) (tm r h) (tm r j)
    tm r (lit l) refl = refl
    tm r (prim t) refl = refl
    ty r (el h j) = binary {f = E.kind} {g = E.term} {h = E.ty} (El {{src}}) (El {{dst}}) (λ _ _ → refl) (kind r h) (tm r j)
    kind r (typ h) = unary {f = E.term} {g = E.kind} (STyp {{src}}) (STyp {{dst}}) (λ _ → refl) (tm r h)
    kind r (sprop h) = unary {f = E.term} {g = E.kind} (SProp {{src}}) (SProp {{dst}}) (λ _ → refl) (tm r h)
    kind r (sstrict h) = unary {f = E.term} {g = E.kind} (SSSet {{src}}) (SSSet {{dst}}) (λ _ → refl) (tm r h)
    kind r (sinf′ n) refl = refl
    kind r (pinf n) refl = refl
    kind r (sinf n) refl = refl
    branches r d SC.RLNil done refl = refl
    branches r d SC.RLNil (arm _ _ _) ()
    branches r d SC.RLNil (absurd′ _ _) ()
    branches r d (SC.RLCons _ _) done ()
    branches r d (SC.RLCons c cs) (arm n {u} {bs} h j) with SC.scopeCheckNatInR n (A.singDataCons d)
    ... | Left _ = λ ()
    ... | Right k with decNamesInR c k
    ...   | False ⟨ _ ⟩ = λ ()
    ...   | True ⟨ refl ⟩ with A.scopeCheckTerm (singExtScope r (A.singDataFieldScope {d} c)) u in hu
    ...     | Left _ = λ ()
    ...     | Right v with A.scopeCheckBranches r d cs bs in hb
    ...       | Left _ = λ ()
    ...       | Right vs rewrite tm (singExtScope r (A.singDataFieldScope {d} c)) h hu
        | branches r d cs j hb = λ { refl → refl }
    branches r d (SC.RLCons c cs) (absurd′ n {bs} j) with SC.scopeCheckNatInR n (A.singDataCons d)
    ... | Left _ = λ ()
    ... | Right k with decNamesInR c k
    ...   | False ⟨ _ ⟩ = λ ()
    ...   | True ⟨ refl ⟩ with A.scopeCheckBranches r d cs bs in hb
    ...     | Left _ = λ ()
    ...     | Right vs rewrite branches r d cs j hb = λ { refl → refl }
