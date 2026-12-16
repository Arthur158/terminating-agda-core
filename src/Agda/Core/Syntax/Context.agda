open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax.Term

module Agda.Core.Syntax.Context
  {{@0 globals : Globals}}
  where

private variable
  a b c d e  : Set
  @0 x y     : Name
  @0 α       : Scope Name
  @0 rβ rγ   : RScope Name

---------------------------------------------------------------------------------------------------
                                          {- Context -}
---------------------------------------------------------------------------------------------------
data Context : @0 Scope Name → Set where
  CtxEmpty  : Context mempty
  CtxExtend : Context α → (@0 x : Name) → Type α → Context (α ▸ x)
  CtxLet    : Context α → (@0 x : Name) → Term α → Type α → Context (α ▸ x)

infix 4 _,_∶_
pattern _,_∶_ Γ x a = CtxExtend Γ x a

infix 4 _,_∶_≔_
pattern _,_∶_≔_ Γ x a u = CtxLet Γ x u a

{-# COMPILE AGDA2HS Context #-}

singScope : (Γ : Context α) → Singleton α
singScope CtxEmpty = sing _
singScope (CtxExtend g x _) =
  singCong (λ t → t <> (singleton x)) (singScope g)
singScope (CtxLet g x _ _) =
  singCong (λ t → t <> (singleton x)) (singScope g)

{-# COMPILE AGDA2HS singScope #-}
---------------------------------------------------------------------------------------------------
                                        {- Telescopes -}
---------------------------------------------------------------------------------------------------
{- Telescopes are like contexts, mapping variables to types.
   Unlike contexts, they aren't closed.
   Telescope α β is like an extension of Context α with β.-}

data Telescope (@0 α : Scope Name) : @0 RScope Name → Set where
  EmptyTel  : Telescope α mempty
  ExtendTel : Qty → (@0 x : Name) → Type α → Telescope (α ▸ x) rβ  → Telescope α (x ◂ rβ)

pattern ⌈⌉ = EmptyTel
infix 6 _∶_◂_
pattern _∶_◂_ x t Δ = ExtendTel QOmega x t Δ

{-# COMPILE AGDA2HS Telescope #-}

singTel : Telescope α rβ → Singleton rβ
singTel ⌈⌉ = sing _
singTel (ExtendTel _ x _ t) = singCong (λ t → x ◂ t) (singTel t)

{-# COMPILE AGDA2HS singTel #-}

telQtys : Telescope α rβ → List Qty
telQtys EmptyTel               = []
telQtys (ExtendTel q _ _ rest) = q ∷ telQtys rest
{-# COMPILE AGDA2HS telQtys #-}

telQtyAt : Telescope α rβ → NameInR rβ → Qty
telQtyAt EmptyTel               f = nameInRemptyCase f
telQtyAt (ExtendTel q _ _ rest) f =
  nameInRBindCase f (λ f' → telQtyAt rest (⟨ _ ⟩ f')) (λ _ → q)
{-# COMPILE AGDA2HS telQtyAt #-}

opaque
  addTel : Telescope α rβ → Telescope (α ◂▸ rβ) rγ → Telescope α (rβ <> rγ)
  addTel ⌈⌉ tel0 =
    subst0 (λ α → Telescope α _) extScopeEmpty
    (subst0 (Telescope _) (sym (leftIdentity _)) tel0)
  addTel {α = α} {rγ = rγ} (ExtendTel q x ty s) tel0 =
    subst0 (Telescope α) (associativity (x ◂) _ rγ)
    (ExtendTel q x ty (addTel s (subst0 (λ δ → Telescope δ rγ) extScopeBind tel0)))
  {-# COMPILE AGDA2HS addTel #-}

opaque
  unfolding RScope

  caseTelEmpty : (tel : Telescope α mempty)
               → (@0 {{tel ≡ ⌈⌉}} → e)
               → e
  caseTelEmpty ⌈⌉ f = f

  caseTelBind : (tel : Telescope α (x ◂ rβ))
              → ((q : Qty) (a : Type α) (rest : Telescope (α ▸ x) rβ) → @0 ⦃ tel ≡ ExtendTel q x a rest ⦄ → e)
              → e
  caseTelBind (ExtendTel q _ a tel) f = f q a tel

{-# COMPILE AGDA2HS caseTelEmpty #-}
{-# COMPILE AGDA2HS caseTelBind #-}

---------------------------------------------------------------------------------------------------
                                      {- Useful functions -}
---------------------------------------------------------------------------------------------------

addContextTel : Context α → Telescope α rβ  → Context (α ◂▸ rβ)
addContextTel c ⌈⌉ =
  subst0 Context (sym extScopeEmpty) c
addContextTel c (ExtendTel _ x ty telt) =
  subst0 Context (sym extScopeBind) (addContextTel (c , x ∶ ty) telt)
{-# COMPILE AGDA2HS addContextTel #-}
