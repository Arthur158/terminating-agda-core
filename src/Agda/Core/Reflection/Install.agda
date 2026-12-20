{-# OPTIONS --erasure #-}

-- Install a checked revision under a fresh Agda name using unquoteDecl.
-- The native elaborator checks the generated clauses again.
import Agda.Builtin.Reflection as R
open import Agda.Builtin.Sigma using () renaming (Σ to BSigma; _,_ to _,-_)
open import Agda.Builtin.String using (primStringFromList) renaming (String to BString)
open import Agda.Core.Prelude
open import Agda.Core.Raw
open import Agda.Core.Reflection
open import Agda.Core.Reflection.Visibility
open import Agda.Core.Reflection.Checked
open import Agda.Core.Reflection.Discover
import Agda.Core.Reflection.Patterns as Pat

module Agda.Core.Reflection.Install where

private
  abort : ∀ {A : Set} → String → R.TC A
  abort msg = R.typeError (R.strErr (primStringFromList msg) ∷ [])

  -- Peel leading hidden binders into LHS clause patterns so Agda does not
  -- auto-insert implicit patterns before checking a top-level implicit lambda.
  hiddenTel : Nat → List (BSigma BString (λ _ → R.Arg R.Type))
  hiddenTel zero = []
  hiddenTel (suc n) = (primStringFromList "x" ,- hArg R.unknown) ∷ hiddenTel n

  hiddenPats : Nat → List (R.Arg R.Pattern)
  hiddenPats zero = []
  hiddenPats (suc n) =
    R.arg (R.arg-info R.hidden (R.modality R.relevant R.quantity-ω)) (R.var n) ∷ hiddenPats n

  peelHidden : Nat → List VisType → VisType → RawTerm → Nat × (List VisType × (VisType × RawTerm))
  peelHidden n ctx (vPi hid dom cod) (RLam body) = peelHidden (suc n) (dom ∷ ctx) cod body
  peelHidden n ctx vt t = n , (ctx , (vt , t))

  clauses : QuoteEnv → UnquoteEnv → VisEnv → VisType → List R.Clause → RawTerm → Either String (List R.Clause)
  clauses env inv vEnv fnVis cs t with Pat.hasSplit t
  ... | True = Pat.rebuildWithVis env inv vEnv fnVis cs t
  ... | False =
    let (n , (ctx , (vt , body))) = peelHidden 0 [] fnVis t
    in do
      u ← unquoteForInstall inv vEnv ctx vt body
      Right (R.clause (hiddenTel n) (hiddenPats n) u ∷ [])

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
    in R.bindTC (R.getType original) λ ty →
      case extractVisType ty of λ where
        (Left msg) → abort msg
        (Right fnVis) → R.bindTC (R.getDefinition original) λ where
          (R.function cs) → case clauses (forward p) inv (visibilities p) fnVis cs t of λ where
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

open import Agda.Core.Reflection.Batch

private
  declareGroup : List R.Name → List R.Name → List R.Name → R.TC ⊤
  declareGroup allNames [] [] = R.returnTC tt
  declareGroup allNames (old ∷ os) (new ∷ ns) =
    if any (R.primQNameEquality new) ns then abort "duplicate output name"
    else R.bindTC (R.getType old) λ ty →
      if any (λ ref → any (R.primQNameEquality ref) allNames) (collectTermRefs ty)
      then abort "group type depends on a function being replaced"
      else R.bindTC (R.declareDef
        (R.arg (R.arg-info R.visible (R.modality R.relevant R.quantity-ω)) new) ty)
        λ _ → declareGroup allNames os ns
  declareGroup _ _ _ = abort "expected one fresh name per function"

  defineGroup : QuoteEnv → UnquoteEnv → VisEnv → List R.Name → List R.Name → List RawDefEntry → R.TC ⊤
  defineGroup _ _ _ [] [] [] = R.returnTC tt
  defineGroup env inv vEnv (old ∷ os) (new ∷ ns) (d ∷ ds) =
    case rawDefBody d of λ where
      RAxiomDef → abort (report axiom)
      (RFunctionDef t) → R.bindTC (R.getType old) λ ty →
        case extractVisType ty of λ where
          (Left msg) → abort msg
          (Right fnVis) → R.bindTC (R.getDefinition old) λ where
            (R.function cs) → case clauses env inv vEnv fnVis cs t of λ where
              (Left msg) → abort msg
              (Right body) → R.bindTC (R.defineFun new body) λ _ → defineGroup env inv vEnv os ns ds
            _ → abort "expected a function"
  defineGroup _ _ _ _ _ _ = abort "inconsistent function slots"

-- Declare the whole block first. Redirect all calls, including back edges.
installAll : (p : Program) → ∀ {fl f} → Batch p fl f → List R.Name → R.TC ⊤
installAll p {f = f} _ fresh = R.bindTC R.getContext λ where
  [] → let old = ueDefs (backward p)
           inv = record (backward p) { ueDefs = fresh }
       in R.bindTC (declareGroup old old fresh) λ _ →
         defineGroup (forward p) inv (visibilities p) old fresh (rawDefs (transform f (whole p)))
  _ → abort "installAll requires a closed declaration context"
