{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.BranchAudit using (branch-globals; sig)
open import Agda.Core.Metatheory.AuditSupport using (fuel)
open import Agda.Core.Metatheory.LocalSubstitutionAudit using (dependent; A; annotated; code; computing)
open import Agda.Core.Metatheory.UniformReplayAudit using (x; nested; one-run; specialized; different; source; comparison; backwards)
open import Agda.Core.Metatheory.ReplayDischarge
open import Agda.Core.Metatheory.ReplayImages
import Agda.Core.Metatheory.DeclarationFamilies as D
import Agda.Core.Metatheory.IntrinsicLets as L

module Agda.Core.Metatheory.ReplayDischargeAudit where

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
  unfolding ScopeThings RScope extScope subExtScope subToSubst dependent A annotated code computing
    x source comparison backwards nested different search image

  @0 neutral : present (finish {u = x} (fuel 24) dependent A one-run) → ⊥
  neutral ()

  @0 too-small : present (finish {u = TLZero} (fuel 1) CtxEmpty code specialized) → ⊥
  too-small ()

  @0 enough : present (finish {u = TLZero} (fuel 2) CtxEmpty code specialized)
  enough = tt

  @0 automatic : L.Stable CtxEmpty TLZero (annotated code)
  automatic = D.Persistent.typing (require-present
    (replay-images (fuel 24) CtxEmpty computing nested) tt)

  @0 actual : CtxEmpty ⊢ⁱ TLZero ∶ annotated code
  actual = automatic L.empty

  @0 chain : present (replay-images (fuel 24) CtxEmpty computing different)
  chain = tt

  @0 alias : Context (mempty ▸ "l")
  alias = CtxLet CtxEmpty "l" TLZero levelType

  @0 exact : present (search (fuel 24) CtxEmpty alias (SNil ▹ "l" ↦ TLZero))
  exact = tt

  @0 mismatch : present (search (fuel 24) CtxEmpty alias (SNil ▹ "l" ↦ TLSuc TLZero)) → ⊥
  mismatch ()

  @0 ill-typed : present (search (fuel 24) CtxEmpty dependent
    ((SNil ▹ "A" ↦ code) ▹ "v" ↦ TLevel)) → ⊥
  ill-typed ()

  @0 plain : present (replay-images (fuel 24) CtxEmpty computing source)
  plain = tt

  -- The second image now depends on an ambient variable. Its type
  -- still uses the first image, and the result can be substituted again.
  @0 ambient : Context (mempty ▸ "l")
  ambient = CtxExtend CtxEmpty "l" levelType

  @0 l : Term (mempty ▸ "l")
  l = TVar (⟨ "l" ⟩ inHere)

  @0 open-code : Term (mempty ▸ "l")
  open-code = TAnn TLevel (sortType levelSort)

  @0 open-result : L.Stable ambient l (annotated open-code)
  open-result = D.Persistent.typing (require-present
    (replay-images (fuel 24) ambient ((SNil ▹ "A" ↦ open-code) ▹ "v" ↦ l) nested) tt)

  @0 again : CtxEmpty ⊢ⁱ TLZero ∶ annotated code
  again = open-result {σ = SNil ▹ "l" ↦ TLZero} {Δ = CtxEmpty}
    (L.extend {x = "l"} {SNil} {CtxEmpty} {CtxEmpty} {levelType} {TLZero} L.empty
      (D.Persistent.typing (require-present (D.structural (TyLZero {Γ = CtxEmpty})) tt) L.empty))
