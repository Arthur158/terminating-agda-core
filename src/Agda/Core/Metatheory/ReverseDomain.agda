{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce using (ReducesTo)
import Agda.Core.Metatheory.NeutralImages as N
open import Agda.Core.Metatheory.CoreTypingMetatheory using (sing-eq)
open import Agda.Core.Rules.Conversion
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.Converter using (convertType; synEqTerm; neutralLookup; reduceToPi; reduceToRec; reduceToData; convertTermCheck; convertTypeCheck)
open import Agda.Core.Metatheory.ConversionConfluence using (convSort-sym; renameTopType-refl)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra
open import Agda.Core.Metatheory.ReductionSubst using (Law; Equations; equations; IsStableWHNF)
import Agda.Core.Metatheory.EquationInspection as I
open import Agda.Core.Metatheory.IntrinsicLets using (compose-law)
open import Agda.Core.Metatheory.StableConversion using (canonical)
open import Agda.Core.Metatheory.DeclarativeConversionMetatheory using (renameTop-substitution)
import Agda.Core.Metatheory.EquationConversion as C
open import Agda.Core.Metatheory.CoreSubjectReduction using (eqPrimType-sound; ReducesTo-refl-Pi; ReducesTo-refl-Rec; ReducesTo-refl-Data)

module Agda.Core.Metatheory.ReverseDomain
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β γ : Scope Name
  @0 Γ : Context α
  @0 u v : Term α
  @0 a b : Type α

-- Renaming the right codomain into the left context and back cancels.
opaque
  unfolding _≈S_
  @0 cancel : ∀ {@0 x y} (r : Singleton α) (e : Type (α ▸ y)) →
    renameTopType {y = y} r (renameTopType {y = x} r e) ≡ e
  cancel {x = x} {y} r e =
    trans (substType-comp (liftBindSubst {x = y} {y = x} (idSubst r))
      (liftBindSubst {x = x} {y = y} (idSubst r)) e)
      (trans (substType-ext agree e) (renameTopType-refl r e))
    where
    @0 agree : composeSubst (liftBindSubst {x = y} {y = x} (idSubst r))
      (liftBindSubst {x = x} {y = y} (idSubst r)) ≈S liftBindSubst {x = y} {y = y} (idSubst r)
    agree w k = trans (composeSubst-liftBind {x = y} {y = x} {z = y} (idSubst r) (idSubst r) w k)
      (liftBindSubst-ext {x = y} {y = y} {σ₁ = composeSubst (idSubst r) (idSubst r)} {σ₂ = idSubst r}
        (λ j i → trans (lookup-composeSubst (idSubst r) (idSubst r) j i)
          (substTerm-id r (lookupSubst (idSubst r) j i))) w k)

@0 unit-law : (Γ : Context α) → Law (idSubst (singScope Γ)) Γ Γ
unit-law Γ {w} k v eq = Right (k , substTerm-id (singScope Γ) (TVar (⟨ w ⟩ k)) ,
  trans eq (cong Just (sym (substTerm-id (singScope Γ) v))))

-- Only binder changes need the extra guarantee. General clients may
-- still substitute a lambda for a variable when the result is stable.
data Mode : Set where
  arbitrary rigid : Mode

private
  @0 Env : Mode → (α ⇒ β) → Context α → Context β → Set
  Env arbitrary σ Γ Δ = Equations σ Γ Δ
  Env rigid σ Γ Δ = Equations σ Γ Δ × N.Free σ Γ Δ

  @0 identity : ∀ (m : Mode) (Γ : Context α) → Env m (idSubst (singScope Γ)) Γ Γ
  identity arbitrary Γ = equations (unit-law Γ)
  identity rigid Γ = equations (unit-law Γ) , N.unit Γ

  @0 lift : ∀ (m : Mode) {@0 x y} {σ : α ⇒ β} {Γ Δ} (a : Type α) (b : Type β) →
    Env m σ Γ Δ → Env m (liftBindSubst {x = x} {y = y} σ) (Γ , x ∶ a) (Δ , y ∶ b)
  lift arbitrary a b h = C.rebind a b h
  lift rigid a b (h , k) = C.rebind a b h , N.lift a b k

  @0 chain : ∀ (m : Mode) {σ : α ⇒ β} {τ : β ⇒ γ} {Γ Δ Θ} →
    Env m σ Γ Δ → Env m τ Δ Θ → Env m (composeSubst σ τ) Γ Θ
  chain arbitrary {σ = σ} {τ} {Γ} {Δ} {Θ} (equations p) (equations q) =
    equations (compose-law {σ = σ} {τ} {Γ} {Δ} {Θ} p q)
  chain rigid (p , r) (q , t) = chain arbitrary p q , N.compose r t

  @0 accepts : Mode → Term α → Set
  accepts arbitrary = IsStableWHNF
  accepts rigid = λ _ → ⊤

  @0 inspect : (m : Mode) (t : Term α) → Maybe (accepts m t)
  inspect arbitrary = canonical
  inspect rigid = λ _ → Just tt

  @0 reduce : ∀ (m : Mode) {σ : α ⇒ β} {Γ Δ u v} → Env m σ Γ Δ →
    ReducesTo Γ u v → accepts m v → ReducesTo Δ (substTerm σ u) (substTerm σ v)
  reduce arbitrary e p h = C.reduce-image e p h
  reduce rigid (e , h) p _ = N.preserve e h p

module Under (m : Mode) where
  -- The fields have the same names but their types can depend on
  -- different parameters. Lift the chosen environment at each field.
  opaque
    unfolding RScope extScope substExtScopeKeep
    @0 telescope : ∀ {σ : α ⇒ β} {Γ Δ} {@0 r : RScope Name} (rs : Singleton r)
      (as : Telescope α r) (bs : Telescope β r) → Env m σ Γ Δ →
      Env m (substExtScopeKeep rs σ) (addContextTel Γ as) (addContextTel Δ bs)
    telescope (sing []) ⌈⌉ ⌈⌉ h = h
    telescope (sing (_ ∷ r)) (ExtendTel _ x a as) (ExtendTel _ .x b bs) h =
      telescope (sing r) as bs (lift m a b h)

  private
    @0 keep : ∀ {σ : α ⇒ β} {@0 x} {Γ Δ} (a : Type α) → Env m σ Γ Δ →
      Env m (liftBindSubst {x = x} {y = x} σ) (Γ , x ∶ a) (Δ , x ∶ substType σ a)
    keep {σ = σ} a = lift m a (substType σ a)

  module Check = I.Inspect (accepts m) (inspect m)
  module Push = C.Transport (accepts m) (Env m) keep (reduce m)

  -- Keep a function for future substitutions. Inspecting the result of
  -- transporting a proof would force cancellation at each nested binder.
  record Mobile (Γ : Context α) (a b : Type α) : Set where
    constructor mobile
    field
      @0 use : ∀ {@0 β} {σ : _ ⇒ β} {Δ} → Env m σ Γ Δ →
        Δ ⊢ substType σ a ≅ᵀ substType σ b
  open Mobile public

  record MobileHead (Γ : Context α) (u v : Term α) : Set where
    constructor mobile-head
    field
      @0 run : ∀ {@0 β} {σ : _ ⇒ β} {Δ} → Env m σ Γ Δ →
        Δ ⊢ substTerm σ u ≅ᵀᵐ substTerm σ v
  open MobileHead public

  @0 switch : ∀ {@0 x y} {d d′} {e : Type (α ▸ x)} {e′ : Type (α ▸ y)} {Γ : Context α} →
    Mobile (Γ , x ∶ d) (renameTopType (singScope Γ) e′) e →
    Mobile (Γ , y ∶ d′) e′ (renameTopType (singScope Γ) e)
  switch {x = x} {y} {d} {d′} {e} {e′} {Γ} p = mobile λ {σ = σ} {Δ} witness →
    let r = singScope Γ
        l = liftBindSubst {x = x} {y = y} (idSubst r)
        first = lift m {x = x} {y = y} {σ = idSubst r} {Γ} {Γ} d d′ (identity m Γ)
        eq = chain m {σ = l} {τ = σ} {Γ , x ∶ d} {Γ , y ∶ d′} {Δ} first witness
        left = trans (sym (substType-comp l σ (renameTopType r e′)))
          (cong (substType σ) (cancel {x = x} r e′))
    in transport (λ a → Δ ⊢ a ≅ᵀ substType σ (renameTopType r e)) left
         (transport (λ b → Δ ⊢ _ ≅ᵀ b) (sym (substType-comp l σ e)) (use p eq))

  @0 now : Mobile Γ a b → Γ ⊢ a ≅ᵀ b
  now {Γ = Γ} {a} {b} p =
    let r = singScope Γ
    in transport (λ u → Γ ⊢ u ≅ᵀ b) (substType-id r a)
      (transport (λ v → Γ ⊢ _ ≅ᵀ v) (substType-id r b) (use p (identity m Γ)))

  @0 function : ∀ {@0 x y q} {d d′} {e : Type (α ▸ x)} {e′ : Type (α ▸ y)} {Γ : Context α} →
    Mobile Γ d′ d → Mobile (Γ , y ∶ d′) e′ (renameTopType (singScope Γ) e) →
    MobileHead Γ (TPi q y d′ e′) (TPi q x d e)
  function {y = y} {d′ = d′} {e} {Γ = Γ} p k = mobile-head λ {σ = σ} {Δ} eq →
    CTPi (use p eq) (transport (λ b → _ ⊢ _ ≅ᵀ b)
      (renameTop-substitution {x = y} σ (singScope Γ) (singScope Δ) e)
      (use k (lift m {x = y} d′ (substType σ d′) eq)))

  @0 portable : Γ ⊢ a ≅ᵀ b → Maybe (Mobile Γ b a)
  @0 portable-head : Γ ⊢ u ≅ᵀᵐ v → Maybe (MobileHead Γ v u)
  portable CTypeRefl = Just (mobile (λ _ → CTypeRefl))
  portable (CType s h) = do
    ok ← Check.inspect-sorts (convSort-sym s)
    p ← portable-head h
    Just (mobile λ eq → CType (Push.sorts eq (convSort-sym s) ok) (run p eq))

  portable-head CTRefl = Just (mobile-head (λ _ → CTRefl))
  portable-head (CTRedL {u' = w} r h) = do
    ok ← inspect m w
    p ← portable-head h
    Just (mobile-head λ eq → CTRedR (reduce m eq r ok) (run p eq))
  portable-head (CTRedR {v' = w} r h) = do
    ok ← inspect m w
    p ← portable-head h
    Just (mobile-head λ eq → CTRedL (reduce m eq r ok) (run p eq))
  portable-head (CTSort s) = do
    ok ← Check.inspect-sorts (convSort-sym s)
    Just (mobile-head λ eq → CTSort (Push.sorts eq (convSort-sym s) ok))
  portable-head CTLevel = Just (mobile-head (λ _ → CTLevel))
  portable-head (CTPrimTy p q eq) with eqPrimType-sound {p1 = p} {p2 = q} eq
  ... | refl = Just (mobile-head (λ _ → CTRefl))
  portable-head {v = TPi _ y d′ e′} (CTPi dom cod) = do
    d ← portable dom
    p ← portable cod
    Just (function d (switch {y = y} {d′ = d′} {e′ = e′} p))
  portable-head {u = u} {v} _ with synEqTerm u v
  ... | Just (Erased refl) = Just (mobile-head (λ _ → CTRefl))
  ... | Nothing = Nothing

open Under arbitrary public hiding (telescope)
module Rename = Under rigid

-- A free variable can acquire a different type on rebinding. Rebuild the
-- spine from its new root and instantiate each codomain with the new left
-- argument. The original neutral result index is deliberately discarded.
module Target where
  private open module @0 G = Globals globals
  @0 immediate : (Δ : Context β) (v : Term β) →
    TCM (Σ[ q ∈ Qty ] Σ0[ x ∈ Name ]
      ∃[ (d , e) ∈ Type β × Type (β ▸ x) ] ReducesTo Δ v (TPi q x d e))
  immediate Δ (TPi q x d e) = return (q , (⟨ x ⟩ ((d , e) ⟨ ReducesTo-refl-Pi ⟩)))
  immediate Δ _ = tcError "product head is hidden"

  @0 expose : (Δ : Context β) (v : Term β) →
    TCM (Σ[ q ∈ Qty ] Σ0[ x ∈ Name ]
      ∃[ (d , e) ∈ Type β × Type (β ▸ x) ] ReducesTo Δ v (TPi q x d e))
  expose Δ v = tryTCM (immediate Δ v) (reduceToPi Δ v "replay expected a function")

  @0 record-head : (Δ : Context β) (v : Term β) →
    TCM (Σ[ rn ∈ NameRec ] ∃[ ps ∈ TermS β (recParScope rn) ] ReducesTo Δ v (TRec rn ps))
  record-head Δ (TRec rn ps) = return (rn , ps ⟨ ReducesTo-refl-Rec ⟩)
  record-head Δ v = reduceToRec Δ v "replay expected a record"

  @0 data-head : (Δ : Context β) (v : Term β) →
    TCM (Σ[ d ∈ NameData ] ∃[ (ps , is) ∈ TermS β (dataParScope d) × TermS β (dataIxScope d) ]
      ReducesTo Δ v (TData d ps is))
  data-head Δ (TData d ps is) = return (d , (ps , is) ⟨ ReducesTo-refl-Data ⟩)
  data-head Δ v = reduceToData Δ v "replay expected a datatype"

  open Rename public using (telescope)

  @0 root : (Δ : Context β) (t : Term β) → TCM (Σ[ a ∈ Type β ] Δ ⊢ t ~ t ∶ a)
  root Δ (TVar x) = neutralLookup Δ x (lookupLet Δ (proj₂ x)) refl
  root Δ _ = tcError "replay expected a variable"

  @0 across : ∀ {σ : α ⇒ β} {Γ Δ} {@0 x y} (d : Type α) (b : Type β) →
    Env rigid σ Γ Δ → Env rigid
      (composeSubst (liftBindSubst {x = x} {y = y} (idSubst (singScope Γ)))
        (liftBindSubst {x = y} {y = y} σ)) (Γ , x ∶ d) (Δ , y ∶ b)
  across {σ = σ} {Γ} {Δ} {x} {y} d b h = chain rigid
    (lift rigid {x = x} {y = y} {σ = idSubst (singScope Γ)} {Γ} {Γ} d d (identity rigid Γ))
    (lift rigid {x = y} {y = y} d b h)

  @0 types : ∀ {σ : α ⇒ β} {Γ Δ a b} → Env rigid σ Γ Δ → Γ ⊢ a ≅ᵀ b →
    TCM (Δ ⊢ substType σ b ≅ᵀ substType σ a)
  @0 terms : ∀ {σ : α ⇒ β} {Γ Δ u v} → Env rigid σ Γ Δ → Γ ⊢ u ≅ᵀᵐ v →
    TCM (Δ ⊢ substTerm σ v ≅ᵀᵐ substTerm σ u)

  -- Both Pi codomains and case motives compare under the left binder.
  -- Reversal changes the binder and can change its type independently.
  @0 binder : ∀ {σ : α ⇒ β} {Γ Δ} {@0 x y} {d : Type α} {b : Type β}
    (r : Singleton α) (t : Singleton β) (e : Type (α ▸ x)) (e′ : Type (α ▸ y)) →
    Env rigid σ Γ Δ → (Γ , x ∶ d) ⊢ e ≅ᵀ renameTopType r e′ →
    TCM ((Δ , y ∶ b) ⊢ substType (liftBindSubst σ) e′ ≅ᵀ
      renameTopType t (substType (liftBindSubst {x = x} {y = x} σ) e))

  @0 rebuild : ∀ {σ : α ⇒ β} {Γ Δ u v a} → Env rigid σ Γ Δ → Γ ⊢ u ~ v ∶ a →
    TCM (Σ[ b ∈ Type β ] Δ ⊢ substTerm σ v ~ substTerm σ u ∶ b)
  @0 argument : ∀ {σ : α ⇒ β} {Γ Δ u v a} → Env rigid σ Γ Δ → Γ ⊢ u ≅ v ∶ a →
    (b : Type β) → TCM (Δ ⊢ substTerm σ v ≅ substTerm σ u ∶ b)

  @0 branches : ∀ {σ : α ⇒ β} {Γ Δ} {d : NameData} {@0 x y}
    {ps} {m : Type (α ◂▸ dataIxScope d ▸ x)} {cs} {bs bp : Branches α d cs} →
    Env rigid σ Γ Δ → (qs : TermS β (dataParScope d)) (t : Type (β ◂▸ dataIxScope d ▸ y)) →
    ConvBranches Γ (sigData sig d) ps m bs bp →
    TCM (ConvBranches Δ (sigData sig d) qs t (substBranches σ bp) (substBranches σ bs))

  rebuild {σ = σ} {Δ = Δ} h (CNVar {x} _) = root Δ (substTerm σ (TVar x))
  rebuild h (CNDef e) = return (_ , CNDef e)
  rebuild {Δ = Δ} h (CNApp n _ p) = do
    t , spine ← rebuild h n
    _ , (⟨ x ⟩ ((d , e) ⟨ r ⟩)) ← expose Δ (unType t)
    arg ← argument h p d
    return (_ , CNApp spine r arg)
  rebuild {Δ = Δ} h (CNProj {rn = rn} fields n _) = do
    t , spine ← rebuild h n
    rn′ , ps ⟨ r ⟩ ← record-head Δ (unType t)
    ifDec (decNamesIn rn rn′)
      (λ where {{refl}} → return (_ , CNProj fields spine r))
      (tcError "replay found a different record")
  rebuild {σ = σ} {Γ} {Δ} h (CNCase {x = x} {y} d r@(sing _) s@(sing _) {pars = ps} bs bp m p n _ cmp arms) = do
    a , spine ← rebuild h n
    d′ , (qs , is) ⟨ red ⟩ ← data-head Δ (unType a)
    ifDec (decNamesIn d d′)
      (λ where {{refl}} → do
        I {{fl}} ← tcmFuel
        let left = substType (liftBindSubst {x = y} {y = y} (substExtScopeKeep s σ)) p
            right = substType (liftBindSubst {x = x} {y = x} (substExtScopeKeep r σ)) m
            dt = sigData sig d
            env = telescope r (instDataIxTel dt ps) (instDataIxTel dt qs) h
            top = singExtScope (singScope Δ) r
        cm ← tryTCM (binder (singExtScope (singScope Γ) s) top m p env cmp)
          (convertTypeCheck (caseMotiveCtx Δ d dt s qs y) left (renameTopType top right))
        cb ← branches h qs left arms
        return (_ , CNCase d s r (substBranches σ bp) (substBranches σ bs) left right spine red cm cb))
      (tcError "replay found a different datatype")

  branches h qs t CBranchesNil = return CBranchesNil
  branches h qs t (CBranchesCons (CBAbsurd c (sing .c) r s) rest) =
    CBranchesCons (CBAbsurd c (sing c) s r) <$> branches h qs t rest
  branches {σ = σ} {Δ = Δ} {d} {ps = ps} h qs t
    (CBranchesCons (CBBranch c (sing .c) r@(sing _) s@(sing _) u v p) rest) = do
    let con = sigCons sig d c
        env = telescope r (instConIndTel con ps) (instConIndTel con qs) h
    arg ← argument env p (branchReturnType Δ c con s qs t)
    tail ← branches h qs t rest
    return (CBranchesCons (CBBranch c (sing c) s r
      (substTerm (substExtScopeKeep s σ) v) (substTerm (substExtScopeKeep r σ) u) arg) tail)

  -- The source type reduction need not apply to the target domain.
  -- Reinterpret the inner proof at that domain before checking afresh.
  argument {σ = σ} {Δ = Δ} {u} {v} h (CTyRed _ p) b =
    tryTCM (argument h p b) (do
      I {{fl}} ← tcmFuel
      convertTermCheck Δ (substTerm σ v) (substTerm σ u) b)
  argument h CRefl b = return CRefl
  argument h (CPropIrrel _) (El (SProp _) _) = return (CPropIrrel refl)
  argument h (CPropIrrel _) (El (SPropInf _) _) = return (CPropIrrel refl)
  argument h (CRedL r p) b = CRedR (reduce rigid h r tt) <$> argument h p b
  argument h (CRedR r p) b = CRedL (reduce rigid h r tt) <$> argument h p b
  argument h (CNeu n) b = do
    _ , p ← rebuild h n
    return (CNeu p)
  argument h (CLevel p q) (El _ TLevel)
    with Rename.Check.inspect-levels q | Rename.Check.inspect-levels p
  ... | Just i | Just j = return (CLevel (Rename.Push.levels h q i) (Rename.Push.levels h p j))
  ... | _ | _ = tcError "unsupported level comparison"
  argument {σ = σ} {Δ = Δ} {u} {v} _ _ b = do
    I {{fl}} ← tcmFuel
    convertTermCheck Δ (substTerm σ v) (substTerm σ u) b

  types h CTypeRefl = return CTypeRefl
  types h (CType s p) with Rename.Check.inspect-sorts (convSort-sym s)
  ... | Nothing = tcError "unsupported sort comparison"
  ... | Just ok = CType (Rename.Push.sorts h (convSort-sym s) ok) <$> terms h p

  terms h (CTNeu n) = do
    _ , p ← rebuild h n
    return (CTNeu p)
  terms h (CTRedL r p) = CTRedR (reduce rigid h r tt) <$> terms h p
  terms h (CTRedR r p) = CTRedL (reduce rigid h r tt) <$> terms h p
  terms {σ = σ} {Γ} {Δ} {TPi _ x d e} {TPi _ y d′ e′} h (CTPi dom cod) = do
    u ← types h dom
    v ← binder (singScope Γ) (singScope Δ) e e′ h cod
    return (CTPi u v)
  terms h p with Rename.portable-head p
  ... | Just k = return (Rename.run k h)
  ... | Nothing = tcError "unsupported type head"

  binder {σ = σ} {Γ} {Δ} {x} {y} {d} {b} r t e e′ h cod with sing-eq r (singScope Γ)
  ... | refl = do
    let l = liftBindSubst {x = x} {y = y} (idSubst r)
        τ = liftBindSubst {x = y} {y = y} σ
        left = trans (sym (substType-comp l τ (renameTopType r e′)))
          (cong (substType τ) (cancel {x = x} r e′))
        right = trans (sym (substType-comp l τ e)) (renameTop-substitution {x = y} σ r t e)
    v ← types (across {x = x} {y = y} d b h) cod
    return (transport (λ a → _ ⊢ a ≅ᵀ _) left (transport (λ b → _ ⊢ _ ≅ᵀ b) right v))

  @0 reverse-type : Γ ⊢ a ≅ᵀ b → TCM (Γ ⊢ b ≅ᵀ a)
  reverse-type {Γ = Γ} {a} {b} p = do
    k ← types (identity rigid Γ) p
    let r = singScope Γ
    return (transport (λ u → Γ ⊢ u ≅ᵀ a) (substType-id r b)
      (transport (λ v → Γ ⊢ _ ≅ᵀ v) (substType-id r a) k))

-- Recursively reverse both components before transporting the codomain.
@0 replay : Γ ⊢ a ≅ᵀ b → Maybe (Γ ⊢ b ≅ᵀ a)
@0 heads : Γ ⊢ u ≅ᵀᵐ v → Maybe (Γ ⊢ v ≅ᵀᵐ u)
replay CTypeRefl = Just CTypeRefl
replay (CType s h) = CType (convSort-sym s) <$> heads h

heads CTRefl = Just CTRefl
heads (CTRedL r p) = CTRedR r <$> heads p
heads (CTRedR r p) = CTRedL r <$> heads p
heads (CTSort s) = Just (CTSort (convSort-sym s))
heads CTLevel = Just CTLevel
heads (CTPrimTy p q eq) with eqPrimType-sound {p1 = p} {p2 = q} eq
... | refl = Just CTRefl
heads {v = TPi _ y d′ e′} (CTPi dom cod) = do
  d ← replay dom
  p ← Rename.portable cod
  Just (CTPi d (Rename.now (Rename.switch {y = y} {d′ = d′} {e′ = e′} p)))
heads {u = u} {v} _ with synEqTerm u v
... | Just (Erased refl) = Just CTRefl
... | Nothing = Nothing

@0 backward : Γ ⊢ a ≅ᵀ b → TCM (Γ ⊢ b ≅ᵀ a)
backward {Γ = Γ} {a} {b} cv with replay cv
... | Just p = return p
... | Nothing = tryTCM (Target.reverse-type cv) (convertType Γ b a)
