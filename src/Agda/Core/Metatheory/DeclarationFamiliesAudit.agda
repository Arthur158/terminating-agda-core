{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.BranchAudit using (branch-globals; sig)
import Agda.Core.Metatheory.DeclarationFamilies as D
import Agda.Core.Metatheory.BodyFamilies as B
import Agda.Core.Metatheory.IntrinsicApplicationAudit as A
import Agda.Core.Metatheory.IntrinsicSubstitution as I
import Agda.Core.Metatheory.IntrinsicLets as L

import Agda.Core.Metatheory.ProductFormation as P
import Agda.Core.Metatheory.TypeReadback as T
import Agda.Core.Metatheory.ConversionFormation as C
open import Agda.Core.Metatheory.IntrinsicUniverses
module Agda.Core.Metatheory.DeclarationFamiliesAudit where

private
  instance
    @0 ig : Globals
    ig = branch-globals

  @0 present : ∀ {P : Set} → Maybe P → Set
  present (Just _) = ⊤
  present Nothing = ⊥

  @0 require-present : ∀ {P : Set} (r : Maybe P) → present r → P
  require-present (Just p) _ = p

opaque
  unfolding ScopeThings RScope extScope subExtScope subToSubst A.ctx A.fn A.cod A.ok A.raw

  -- f : (l : Level) → Set l. No lambda or implementation of f.
  @0 f : Term (mempty ▸ "f")
  f = TVar (⟨ "f" ⟩ inHere)

  @0 head-proof : A.ctx ⊢ f ∶ El (SInf 0) (TPi QOmega "l" levelType A.cod)
  head-proof = TyTVar

  @0 hf : Certified head-proof
  hf = snd (I.variable-at (⟨ "f" ⟩ inHere) (A.ok (⟨ "f" ⟩ inHere)))

  @0 inverted : present (D.certified (head-proof , hf))
  inverted = tt

  @0 recovered : present (B.codomain head-proof)
  recovered = tt

  @0 exact : Certified A.raw
  exact = require-present (D.certify A.ok head-proof (TyLSuc TyLZero) hf
    (snd (I.successor (I.zero-level {Γ = A.ctx})))) tt

  -- The earlier audit supplied StructuralSubstitution.Supports manually.
  @0 automatic : L.Stable A.ctx (TApp f (TLSuc TLZero)) (sortType (STyp (TLSuc TLZero)))
  automatic = B.Persistent.typing (require-present (B.derive A.raw) tt)

  @0 result-family : present (B.body A.raw)
  result-family = tt

  -- A hypothetical g : (X : Set₁) → X. The assumption is local.
  -- No closed inhabitant of this function type is claimed.
  @0 ref : ∀ {@0 α} → Type (α ▸ "X")
  ref = El (sucSort levelSort) (TVar (⟨ "X" ⟩ inHere))

  @0 scheme : ∀ {@0 α} → Type α
  scheme = El (piSort {x = "X"} (sucSort (sucSort levelSort)) (sucSort levelSort))
    (TPi QOmega "X" (sortType (sucSort levelSort)) ref)

  @0 Γ : Context (mempty ▸ "g")
  Γ = CtxExtend CtxEmpty "g" scheme

  @0 one : ∀ {@0 α} {Δ : Context α} → Kind Δ (sucSort levelSort)
  one = next-kind {s = levelSort} level-kind

  @0 ok : I.ContextOK Γ
  ok (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) =
    P.form-pi {Γ = Γ} {x = "X"} QOmega {sortType (sucSort levelSort)} {ref}
      (sort-formed {s = sucSort levelSort} one)
      (T.readback {s = sucSort levelSort} {u = TVar (⟨ "X" ⟩ inHere)} tt
        (I.variable-at (⟨ "X" ⟩ inHere) (sort-formed {s = sucSort levelSort} one)))
      (fun-kind {s = sucSort (sucSort levelSort)} {k = sucSort levelSort}
        (next-kind {s = sucSort levelSort} one) one)
  ok (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩))

  @0 g : Γ ⊢ⁱ TVar (⟨ "g" ⟩ inHere) ∶
    El (piSort {x = "X"} (sucSort (sucSort levelSort)) (sucSort levelSort))
      (TPi QOmega "X" (sortType (sucSort levelSort)) ref)
  g = I.variable-at (⟨ "g" ⟩ inHere) (ok (⟨ "g" ⟩ inHere))

  @0 no-uniform : present (D.certified g) → ⊥
  no-uniform ()

  @0 canonical-result : I.Formed Γ (sortType levelSort)
  canonical-result = require-present (D.result ok g (I.set-at I.zero-level)) tt

  -- Both inputs have certified typing at Set₁. Only the canonical
  -- annotation matches the universe written after substitution.
  @0 cv : Γ ⊢ STyp (TLMax TLZero TLZero) ≅ˢ levelSort
  cv = CSortTyp (LLMaxL LLZero LLZero) LLZero

  @0 casted : Γ ⊢ⁱ TSort (STyp (TLMax TLZero TLZero)) ∶ sortType (sucSort levelSort)
  casted = I.cast (I.set-at (I.maximum-level I.zero-level I.zero-level))
    (CType (C.rise (C.rise cv)) (CTSort (C.rise cv)))
    (sort-formed {s = sucSort levelSort} one)

  @0 mismatch : present (D.result ok g casted) → ⊥
  mismatch ()

  -- The application can now supply a persistent argument in a larger
  -- derivation, with the same result family under the new let.
  @0 nested : A.ctx ⊢ TLet "Y" (TApp f (TLSuc TLZero))
    (TVar (⟨ "Y" ⟩ inHere)) ∶ sortType (STyp (TLSuc TLZero))
  nested = TyLet {a = sortType (STyp (TLSuc TLZero))}
    {b = sortType (STyp (TLSuc TLZero))} A.raw TyTVar

  @0 nested-family : present (B.body nested)
  nested-family = tt

  @0 strict : present (D.declared (CtxEmpty , "i" ∶ levelType)
    (sortType (SSSet (TLMax TLZero (TLSuc (TVar (⟨ "i" ⟩ inHere)))))))
  strict = tt

  @0 proposition : present (D.declared (CtxEmpty , "i" ∶ levelType)
    (sortType (SProp (TVar (⟨ "i" ⟩ inHere)))))
  proposition = tt

  @0 wrong-slot : present (D.declared (CtxEmpty , "i" ∶ sortType levelSort)
    (sortType (STyp (TVar (⟨ "i" ⟩ inHere))))) → ⊥
  wrong-slot ()

  @0 wrong-sort : present (D.declared CtxEmpty (El levelSort (TSort levelSort))) → ⊥
  wrong-sort ()
