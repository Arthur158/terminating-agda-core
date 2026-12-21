{-# OPTIONS --erasure #-}

-- Recheck a quoted function in its complete dependency environment.
-- A successful recheck establishes typing. Equivalence needs a separate proof.
import Agda.Builtin.Reflection as R
open import Agda.Builtin.String using (primStringFromList)
open import Agda.Core.Prelude
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Reflection using (checkCore; QuoteEnv; qeDefs; lookupQName; quoteDefinitionTC; UnquoteEnv; unquoteRawTerm)

module Agda.Core.Reflection.Checked where

-- Appending preserves the indices of existing definitions.
extendWith : RawSignature → RawDefEntry → RawSignature
extendWith (MkRawSignature ds types records) d =
  MkRawSignature (ds ++ (d ∷ [])) types records

rewriteBody : (RawTerm → RawTerm) → RawDefEntry → RawDefEntry
rewriteBody pass (MkRawDefEntry n q a (RFunctionDef t)) =
  MkRawDefEntry n q a (RFunctionDef (pass t))
rewriteBody pass (MkRawDefEntry n q a RAxiomDef) = MkRawDefEntry n q a RAxiomDef

record Accepted (rs : RawSignature) (fl : Fuel) : Set where
  constructor accepted
  field
    signature : Signature {{SC.buildGlobals rs}}
    derivation : SC.Scoped.WfFullSignature rs signature
    @0 success : checkCore rs fl ≡ Right (signature , derivation)

data Failure : Set where
  source target : String → Failure
  axiom : Failure

record Revision (base : RawSignature) (fl : Fuel) (pass : RawTerm → RawTerm)
                (entry : RawDefEntry) : Set where
  constructor revision
  field
    before : Accepted (extendWith base entry) fl
    after : Accepted (extendWith base (rewriteBody pass entry)) fl

result : ∀ {base fl pass entry} → Revision base fl pass entry → RawDefEntry
result {pass = pass} {entry} _ = rewriteBody pass entry

verifyFrom : (rs : RawSignature) (fl : Fuel)
           → (res : Either String (Σ[ s ∈ Signature {{SC.buildGlobals rs}} ] SC.Scoped.WfFullSignature rs s))
           → @0 (checkCore rs fl ≡ res)
           → Either String (Accepted rs fl)
verifyFrom _ _ (Left err) _ = Left err
verifyFrom _ _ (Right (sig , wf)) eq = Right (accepted sig wf eq)

verify : (rs : RawSignature) (fl : Fuel) → Either String (Accepted rs fl)
verify rs fl = verifyFrom rs fl (checkCore rs fl) refl

recheck : (base : RawSignature) (fl : Fuel) (pass : RawTerm → RawTerm) (entry : RawDefEntry) →
  Either Failure (Revision base fl pass entry)
recheck base fl pass (MkRawDefEntry _ _ _ RAxiomDef) = Left axiom
recheck base fl pass e@(MkRawDefEntry _ _ _ (RFunctionDef _)) with verify (extendWith base e) fl
... | Left err = Left (source err)
... | Right pre with verify (extendWith base (rewriteBody pass e)) fl
...   | Left err = Left (target err)
...   | Right post = Right (revision pre post)

report : Failure → String
report (source err) = "original signature rejected: " ++ err
report (target err) = "transformed signature rejected: " ++ err
report axiom = "expected a function body, found an axiom"

-- Keep kernel computation outside reflection's TC interpreter. The type
-- of the last argument reduces to the unit type only on success.
Succeeded : ∀ {A : Set} → Either Failure A → Set
Succeeded (Left _) = ⊥
Succeeded (Right _) = ⊤

require : ∀ {A : Set} (attempt : Either Failure A) → @0 Succeeded attempt → A
require (Left _) ()
require (Right x) _ = x

-- Quote dependencies in order. Only quotation runs in the macro, and
-- the final recheck validates the entire resulting signature.
record Library : Set where
  constructor library
  field
    names : QuoteEnv
    raw : RawSignature
open Library public

nextSlot : List RawDefEntry → Nat
nextSlot [] = zero
nextSlot (_ ∷ ds) = suc (nextSlot ds)

register : Library → R.Name → RawDefEntry → Library
register (library ns rs) nm e =
  library (record ns { qeDefs = (nm , nextSlot (rawDefs rs)) ∷ qeDefs ns }) (extendWith rs e)

macro
  quoteDependency : Library → R.Name → R.Term → R.TC ⊤
  quoteDependency lib nm hole =
    case lookupQName nm (qeDefs (names lib)) of λ where
      (Just _) → R.typeError (R.strErr (primStringFromList "definition already registered") ∷ [])
      Nothing → R.bindTC (quoteDefinitionTC (names lib) nm) λ where
        (Left err) → R.typeError (R.strErr (primStringFromList err) ∷ [])
        (Right entry) → R.bindTC (R.quoteTC (register lib nm entry)) (R.unify hole)

  -- Agda elaborates the returned term against the type of the hole.
  unquoteRevision : ∀ {base fl pass entry} → UnquoteEnv →
    Revision base fl pass entry → R.Term → R.TC ⊤
  unquoteRevision env rev hole =
    case rawDefBody (result rev) of λ where
      RAxiomDef → R.typeError (R.strErr (primStringFromList (report axiom)) ∷ [])
      (RFunctionDef body) → case unquoteRawTerm env body of λ where
        (Left err) → R.typeError (R.strErr (primStringFromList err) ∷ [])
        (Right term) → R.unify hole term
