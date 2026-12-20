{-# OPTIONS --erasure #-}

-- General algebraic laws for `Agda.Core.Reflection.Batch` passes and pipelines.
-- All laws are stated pointwise or on transformed `RawSignature`s, requiring no
-- function extensionality, postulates, or unsafe pragmas.
open import Agda.Core.Prelude
open import Agda.Core.Raw
open import Agda.Core.Reflection.Checked using (rewriteBody)
open import Agda.Core.Reflection.Batch

module Agda.Core.Reflection.BatchLaws where

------------------------------------------------------------------------
-- Identity pass and body-level lemmas

idPass : Pass
idPass _ = id

rewriteBody-id : ∀ d → rewriteBody id d ≡ d
rewriteBody-id (MkRawDefEntry _ _ _ (RFunctionDef _)) = refl
rewriteBody-id (MkRawDefEntry _ _ _ RAxiomDef) = refl

rewriteBody-comp : ∀ f g d → rewriteBody (λ t → g (f t)) d ≡ rewriteBody g (rewriteBody f d)
rewriteBody-comp _ _ (MkRawDefEntry _ _ _ (RFunctionDef _)) = refl
rewriteBody-comp _ _ (MkRawDefEntry _ _ _ RAxiomDef) = refl

rewriteBody-ext : ∀ {f g} → (∀ t → f t ≡ g t) → ∀ d → rewriteBody f d ≡ rewriteBody g d
rewriteBody-ext eq (MkRawDefEntry n q a (RFunctionDef t)) =
  cong (λ u → MkRawDefEntry n q a (RFunctionDef u)) (eq t)
rewriteBody-ext _ (MkRawDefEntry _ _ _ RAxiomDef) = refl

------------------------------------------------------------------------
-- Extensionality, identity, fusion, and associativity for `runFrom` / `transform`

runFrom-ext : ∀ {f g} → (∀ i t → f i t ≡ g i t) → ∀ i ds → runFrom f i ds ≡ runFrom g i ds
runFrom-ext _ _ [] = refl
runFrom-ext eq i (d ∷ ds) =
  cong₂ _∷_ (rewriteBody-ext (eq i) d) (runFrom-ext eq (suc i) ds)

transform-ext : ∀ {f g} → (∀ i t → f i t ≡ g i t) → ∀ s → transform f s ≡ transform g s
transform-ext eq (MkRawSignature ds ts rs) =
  cong (λ ds' → MkRawSignature ds' ts rs) (runFrom-ext eq 0 ds)

runFrom-id : ∀ i ds → runFrom idPass i ds ≡ ds
runFrom-id _ [] = refl
runFrom-id i (d ∷ ds) = cong₂ _∷_ (rewriteBody-id d) (runFrom-id (suc i) ds)

transform-id : ∀ s → transform idPass s ≡ s
transform-id (MkRawSignature ds ts rs) =
  cong (λ ds' → MkRawSignature ds' ts rs) (runFrom-id 0 ds)

runFrom-thenPass : ∀ f g i ds → runFrom (thenPass f g) i ds ≡ runFrom g i (runFrom f i ds)
runFrom-thenPass _ _ _ [] = refl
runFrom-thenPass f g i (d ∷ ds) =
  cong₂ _∷_ (rewriteBody-comp (f i) (g i) d) (runFrom-thenPass f g (suc i) ds)

transform-thenPass : ∀ f g s → transform (thenPass f g) s ≡ transform g (transform f s)
transform-thenPass f g (MkRawSignature ds ts rs) =
  cong (λ ds' → MkRawSignature ds' ts rs) (runFrom-thenPass f g 0 ds)

thenPass-idL : ∀ f i t → thenPass idPass f i t ≡ f i t
thenPass-idL _ _ _ = refl

thenPass-idR : ∀ f i t → thenPass f idPass i t ≡ f i t
thenPass-idR _ _ _ = refl

thenPass-assoc : ∀ f g h i t → thenPass (thenPass f g) h i t ≡ thenPass f (thenPass g h) i t
thenPass-assoc _ _ _ _ _ = refl

transform-thenPass-idL : ∀ f s → transform (thenPass idPass f) s ≡ transform f s
transform-thenPass-idL f = transform-ext (thenPass-idL f)

transform-thenPass-idR : ∀ f s → transform (thenPass f idPass) s ≡ transform f s
transform-thenPass-idR f = transform-ext (thenPass-idR f)

transform-thenPass-assoc : ∀ f g h s →
  transform (thenPass (thenPass f g) h) s ≡ transform (thenPass f (thenPass g h)) s
transform-thenPass-assoc f g h = transform-ext (thenPass-assoc f g h)

------------------------------------------------------------------------
-- Same-slot composition and unequal-slot commutation for `atSlot`

atSlot-id : ∀ n i t → atSlot n id i t ≡ idPass i t
atSlot-id zero zero _ = refl
atSlot-id zero (suc _) _ = refl
atSlot-id (suc _) zero _ = refl
atSlot-id (suc n) (suc i) t = atSlot-id n i t

transform-atSlot-id : ∀ n s → transform (atSlot n id) s ≡ s
transform-atSlot-id n s = trans (transform-ext (atSlot-id n) s) (transform-id s)

atSlot-same : ∀ n f g i t →
  thenPass (atSlot n f) (atSlot n g) i t ≡ atSlot n (λ u → g (f u)) i t
atSlot-same zero _ _ zero _ = refl
atSlot-same zero _ _ (suc _) _ = refl
atSlot-same (suc _) _ _ zero _ = refl
atSlot-same (suc n) f g (suc i) t = atSlot-same n f g i t

transform-atSlot-same : ∀ n f g s →
  transform (thenPass (atSlot n f) (atSlot n g)) s ≡ transform (atSlot n (λ u → g (f u))) s
transform-atSlot-same n f g = transform-ext (atSlot-same n f g)

private
  suc-neq : ∀ {m n : Nat} → (suc m ≡ suc n → ⊥) → (m ≡ n → ⊥)
  suc-neq neq refl = neq refl

atSlot-commute : ∀ {m n} → (m ≡ n → ⊥) → ∀ f g i t →
  thenPass (atSlot m f) (atSlot n g) i t ≡ thenPass (atSlot n g) (atSlot m f) i t
atSlot-commute {zero} {zero} neq _ _ _ _ = ⊥-elim (neq refl)
  where
    ⊥-elim : ∀ {A : Set} → ⊥ → A
    ⊥-elim ()
atSlot-commute {zero} {suc _} _ _ _ zero _ = refl
atSlot-commute {zero} {suc _} _ _ _ (suc _) _ = refl
atSlot-commute {suc _} {zero} _ _ _ zero _ = refl
atSlot-commute {suc _} {zero} _ _ _ (suc _) _ = refl
atSlot-commute {suc _} {suc _} _ _ _ zero _ = refl
atSlot-commute {suc m} {suc n} neq f g (suc i) t =
  atSlot-commute (suc-neq neq) f g i t

transform-atSlot-commute : ∀ {m n} → (m ≡ n → ⊥) → ∀ f g s →
  transform (thenPass (atSlot m f) (atSlot n g)) s ≡ transform (thenPass (atSlot n g) (atSlot m f)) s
transform-atSlot-commute neq f g = transform-ext (atSlot-commute neq f g)

------------------------------------------------------------------------
-- Sequential execution and fusion of pipelines (`List Pass`)

Pipeline : Set
Pipeline = List Pass

runPipeline : Pipeline → RawSignature → RawSignature
runPipeline [] s = s
runPipeline (f ∷ fs) s = runPipeline fs (transform f s)

fuse : Pipeline → Pass
fuse [] = idPass
fuse (f ∷ fs) = thenPass f (fuse fs)

runPipeline-fuse : ∀ fs s → runPipeline fs s ≡ transform (fuse fs) s
runPipeline-fuse [] s = sym (transform-id s)
runPipeline-fuse (f ∷ fs) s =
  trans (runPipeline-fuse fs (transform f s))
        (sym (transform-thenPass f (fuse fs) s))

runPipeline-++ : ∀ fs gs s → runPipeline (fs ++ gs) s ≡ runPipeline gs (runPipeline fs s)
runPipeline-++ [] _ _ = refl
runPipeline-++ (f ∷ fs) gs s = runPipeline-++ fs gs (transform f s)

fuse-++ : ∀ fs gs i t → fuse (fs ++ gs) i t ≡ thenPass (fuse fs) (fuse gs) i t
fuse-++ [] _ _ _ = refl
fuse-++ (f ∷ fs) gs i t = fuse-++ fs gs i (f i t)

preserves-transform : ∀ f s → SameInterface (rawDefs s) (rawDefs (transform f s))
preserves-transform f (MkRawSignature ds _ _) = preserves f 0 ds

preserves-pipeline : ∀ fs s → SameInterface (rawDefs s) (rawDefs (runPipeline fs s))
preserves-pipeline fs s =
  transport (λ ds → SameInterface (rawDefs s) ds)
            (sym (cong rawDefs (runPipeline-fuse fs s)))
            (preserves-transform (fuse fs) s)
