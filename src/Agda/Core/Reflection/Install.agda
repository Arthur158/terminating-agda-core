{-# OPTIONS --erasure #-}

-- Install a checked revision under a fresh Agda name using unquoteDecl.
-- The native elaborator checks the generated clauses again.
import Agda.Builtin.Reflection as R
open import Agda.Builtin.String using (primStringFromList)
open import Agda.Core.Prelude
open import Agda.Core.Raw
open import Agda.Core.Reflection
open import Agda.Core.Reflection.Checked
open import Agda.Core.Reflection.Discover
import Agda.Core.Reflection.Patterns as Pat

module Agda.Core.Reflection.Install where

private
  abort : ∀ {A : Set} → String → R.TC A
  abort msg = R.typeError (R.strErr (primStringFromList msg) ∷ [])

  clauses : QuoteEnv → UnquoteEnv → List R.Clause → RawTerm → Either String (List R.Clause)
  clauses env inv cs t with Pat.hasSplit t
  ... | True = Pat.rebuild env inv cs t
  ... | False = do
    u ← unquoteRawTerm inv t
    Right (R.clause [] [] u ∷ [])

  emit : R.Name → R.Name → List R.Clause → R.TC ⊤
  emit original fresh cs = R.bindTC (R.getType original) λ ty →
    R.bindTC (R.declareDef (R.arg (R.arg-info R.visible (R.modality R.relevant R.quantity-ω)) fresh) ty) λ _ → R.defineFun fresh cs

  -- A reference to the final slot denotes the generated function itself.
  -- References to earlier slots denote the existing named dependencies.
  generate : Program → RawTerm → R.Name → R.TC ⊤
  generate p t fresh with reverse (ueDefs (backward p))
  ... | [] = abort "missing root name"
  ... | original ∷ rest =
    let inv = record (backward p) { ueDefs = reverse (fresh ∷ rest) }
    in R.bindTC (R.getDefinition original) λ where
      (R.function cs) → case clauses (forward p) inv cs t of λ where
        (Left msg) → abort msg
        (Right new) → emit original fresh new
      _ → abort "expected a function"

install : (p : Program) → ∀ {fl pass} → Revision (dependencies p) fl pass (entry p) →
  R.Name → R.TC ⊤
install p rev fresh = R.bindTC R.getContext λ where
  [] → case rawDefBody (result rev) of λ where
    RAxiomDef → abort (report axiom)
    (RFunctionDef t) → generate p t fresh
  _ → abort "install requires a closed declaration context"
