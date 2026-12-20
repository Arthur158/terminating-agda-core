{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.WellFormed using (WfType)
open import Agda.Core.TCM.TCM
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.Converter
open import Agda.Core.Checkers.TypeCheck
open import Agda.Core.Metatheory.CheckerCompleteness
open import Agda.Core.Metatheory.DependentFragment renaming (level to level-syn)
open import Agda.Core.Metatheory.LevelComparison using (equal-sort)
open import Agda.Core.Metatheory.ConversionFragment using (same)
open import Agda.Core.Metatheory.CoreSubjectReduction using (ReducesTo-refl-Pi)
open import Agda.Core.Metatheory.AuditSupport using (fuel; ok)

module Agda.Core.Metatheory.DependentCompletenessAudit
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private
  @0 rs : Singleton sig
  rs = sing sig

  @0 level : ∀ {@0 α} {Γ : Context α} → Form Γ levelType
  level = via tt level-syn (same refl)

  @0 zero-ok : ∀ {@0 α} {Γ : Context α} → Check Γ TLZero levelType
  zero-ok = via tt lzero (same refl)

opaque
  unfolding ScopeThings RScope extScope subExtScope subToSubst

  -- let f = (λ k → Set k : (l : Level) → Set (lsuc l)) in f lzero
  -- The two binders deliberately have different names.
  @0 top : ∀ {@0 α x} → Term (α ▸ x)
  top {x = x} = TVar (⟨ x ⟩ inHere)

  @0 cod : ∀ {@0 α x} → Type (α ▸ x)
  cod = sortType (STyp (TLSuc top))

  @0 fn : ∀ {@0 α} → Type α
  fn = El (SInf 0) (TPi QOmega "l" levelType cod)

  @0 fun : Term mempty
  fun = TAnn (TLam "k" (TSort (STyp top))) fn

  @0 ctx : Context (mempty ▸ "f")
  ctx = CtxLet CtxEmpty "f" fun fn

  @0 output : ∀ {@0 α} → Type α
  output = sortType (STyp (TLSuc TLZero))

  @0 program : Term mempty
  program = TLet "f" fun (TApp top TLZero)

  @0 var-ok : ∀ {@0 α x} {Γ : Context α} → Check (Γ , x ∶ levelType) top levelType
  var-ok = via tt var (same refl)

  @0 cod-ok : ∀ {@0 α} {Γ : Context α} → Form (Γ , "l" ∶ levelType) cod
  cod-ok = via tt (universe (via tt (lsuc var-ok) (same refl))) (same refl)

  @0 fn-ok : ∀ {@0 α} {Γ : Context α} → Form Γ fn
  fn-ok = via tt (pi {q = QOmega} {x = "l"} {a = levelType} {b = cod}
    (via tt lzero (same refl)) (via tt (lsuc (via tt (lsuc var-ok) (same refl))) (same refl)) level cod-ok) (same refl)

  @0 lambda-ok : Check CtxEmpty (TLam "k" (TSort (STyp top))) fn
  lambda-ok = lam {x = "k"} {y = "l"} {q = QOmega} {a = levelType} {b = cod}
    ReducesTo-refl-Pi level
    (via tt (universe (via tt (lsuc var-ok) (same refl))) (same refl))
    (via tt (universe var-ok) (same refl)) (equal-sort refl)

  @0 fun-ok : Synth CtxEmpty fun fn
  fun-ok = ann zero-ok fn-ok lambda-ok

  @0 app-ok : Synth ctx (TApp top TLZero) output
  app-ok = app {s = SInf 0} {q = QOmega} {x = "l"} {a = levelType} {b = cod}
    var ReducesTo-refl-Pi fn-ok zero-ok

  @0 output-ok : ∀ {@0 α} {Γ : Context α} → Form Γ output
  output-ok = via tt (universe (via tt (lsuc zero-ok) (same refl))) (same refl)

  @0 synthesis-ok : Synth CtxEmpty program output
  synthesis-ok = let-infer {x = "f"} {a = fn} {b = output} fun-ok fn-ok app-ok output-ok

  @0 checking-ok : Check CtxEmpty program output
  checking-ok = let-at {x = "f"} {a = fn} fun-ok fn-ok (via tt app-ok (same refl)) (same refl)

  @0 inference : Σ[ n ∈ Fuel ] (∀ i → n ≤F i →
    Σ[ d ∈ (CtxEmpty ⊢ program ∶ output) ]
      runTCM (inferType CtxEmpty program) (MkTCEnv rs i) ≡ Right (output , d))
  inference = Solve.inference rs synthesis-ok output-ok (via tt (lsuc (via tt (lsuc zero-ok) (same refl))) (same refl))

  @0 checking : EventuallyOk rs (λ _ → checkType CtxEmpty program output)
  checking = Solve.checking rs checking-ok output-ok (via tt (lsuc (via tt (lsuc zero-ok) (same refl))) (same refl))

  @0 threshold : maxFuel (fst inference) (fst checking) ≡ fuel 11
  threshold = refl

  @0 exhausted : ok (runTCM (inferType CtxEmpty program) (MkTCEnv rs (fuel 1))) → ⊥
  exhausted ()

  @0 all-larger : ∀ i j → fuel 11 ≤F i → fuel 11 ≤F j →
    (Σ[ d ∈ (CtxEmpty ⊢ program ∶ output) ]
      runTCM (inferType CtxEmpty program) (MkTCEnv rs i) ≡ Right (output , d)) ×
    TCMOk (MkTCEnv rs j) (checkType CtxEmpty program output)
  all-larger i j l r =
    let n = fst inference
        m = fst checking
    in snd inference i (fLe-trans (fLe-maxL n m) l) ,
       snd checking j (fLe-trans (fLe-maxR n m) r)

  @0 only-result : ∀ {a} → Synth CtxEmpty program a → a ≡ output
  only-result p = unique p synthesis-ok

  @0 app-conversion : ∀ {b} → Check ctx (TApp top TLZero) b → ctx ⊢ output ≅ᵀ b
  app-conversion = compatible tt app-ok
