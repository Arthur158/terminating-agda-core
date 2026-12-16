{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
open import Agda.Core.Checkers.Termination
open import Agda.Core.TCM.TCM
open import Agda.Core.Metatheory.CoreMetatheory using (InList; InHere; InThere)
open import Agda.Core.Metatheory.MatrixProduct
open import Agda.Core.Metatheory.MatrixPowers using (Sized)

module Agda.Core.Metatheory.GraphWidths
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  ar : Index
  r : SizeRow
  env : SizeEnv α
  e : CallEdge
  g : List CallEdge

data Locals (ar : Index) : ∀ {@0 α} → SizeEnv α → Set where
  start : Locals ar SEEmpty
  bind-row : ∀ {@0 α x} {r} {env : SizeEnv α} →
    Width ar r → Locals ar env → Locals ar (SEExtend {x = x} r env)

@0 unit : ∀ i ar → Width ar (unitRow i ar)
unit i Zero = nil
unit Zero (Suc n) = cons (unknown-width n)
unit (Suc i) (Suc n) = cons (unit i n)

@0 descend : Width ar r → Width ar (descRow r)
descend nil = nil
descend (cons p) = cons (descend p)

@0 applied : Width ar r → Width ar (appStrictRow r)
applied nil = nil
applied (cons p) = cons (applied p)

opaque
  unfolding ScopeThings RScope extScope extendSizeEnvR lookupSizeEnv
  @0 extend : ∀ {@0 β} (scope : Singleton β) → Width ar r → Locals ar env →
    Locals ar (extendSizeEnvR scope r env)
  extend (sing []) h ρ = ρ
  extend (sing (Erased _ ∷ xs)) h ρ = extend (sing xs) h (bind-row h ρ)

  @0 variable-width : Locals ar env → ∀ i → Width ar (lookupSizeEnv env i)
  variable-width start (⟨ _ ⟩ (_ ⟨ () ⟩))
  variable-width (bind-row h _) (⟨ _ ⟩ (Zero ⟨ _ ⟩)) = h
  variable-width (bind-row _ ρ) (⟨ y ⟩ (Suc k ⟨ IsSuc p ⟩)) =
    variable-width ρ (⟨ y ⟩ (k ⟨ p ⟩))

@0 base : Locals ar env → Width ar (nullaryRow ar env)
base {ar = ar} start = unknown-width ar
base (bind-row h ρ) = join-width (applied h) (base ρ)

@0 term : ∀ {ar} {env : SizeEnv α} → Locals ar env → ∀ ps t → Width ar (termSizeRow ar env ps t)
term ρ ps (TVar i) = variable-width ρ i
term ρ ps (TAnn t _) = term ρ ps t
term ρ ps (TApp t _) = applied (term ρ ps t)
term {ar = ar} ρ ps (TDataCon {d} c ts) with evalTermVars ps ts
... | Nothing = unknown-width ar
... | Just [] with findPatEq d c [] ps
...   | Nothing = base ρ
...   | Just i = join-width (base ρ) (variable-width ρ i)
term {ar = ar} ρ ps (TDataCon {d} c ts) | Just (x ∷ xs) with findPatEq d c (x ∷ xs) ps
...   | Nothing = unknown-width ar
...   | Just i = variable-width ρ i
term {ar = ar} ρ ps (TDef _) = unknown-width ar
term {ar = ar} ρ ps (TData _ _ _) = unknown-width ar
term {ar = ar} ρ ps (TRec _ _) = unknown-width ar
term {ar = ar} ρ ps (TRecCon _ _) = unknown-width ar
term {ar = ar} ρ ps (TLam _ _) = unknown-width ar
term {ar = ar} ρ ps (TProj _ _) = unknown-width ar
term {ar = ar} ρ ps (TCase _ _ _ _ _) = unknown-width ar
term {ar = ar} ρ ps (TPi _ _ _ _) = unknown-width ar
term {ar = ar} ρ ps (TSort _) = unknown-width ar
term {ar = ar} ρ ps TLevel = unknown-width ar
term {ar = ar} ρ ps TLZero = unknown-width ar
term {ar = ar} ρ ps (TLSuc _) = unknown-width ar
term {ar = ar} ρ ps (TLMax _ _) = unknown-width ar
term {ar = ar} ρ ps (TPrimTy _) = unknown-width ar
term {ar = ar} ρ ps (TLit _) = unknown-width ar
term {ar = ar} ρ ps (TLet _ _ _) = unknown-width ar

@0 arguments : Locals ar env → ∀ n ps args → Columns (Suc ar) (buildArgRows ar n env ps args)
arguments ρ Zero ps args = empty
arguments {ar = ar} ρ (Suc n) ps [] = row (cons (unknown-width ar)) (arguments ρ n ps [])
arguments ρ (Suc n) ps (a ∷ args) = row (cons (term ρ ps a)) (arguments ρ n ps args)

@0 matrix : Locals ar env → ∀ gd n ps args → Columns (Suc ar) (buildCallMat gd ar n env ps args)
matrix {ar = ar} ρ gd n ps args = row (cons (unknown-width ar)) (arguments ρ n ps args)

@0 insert : Columns (callSrcAr e) (callMat e) → Sized g → Sized (e ∷ g)
insert p h InHere = p
insert p h (InThere i) = h i

@0 add : ∀ e g → Columns (callSrcAr e) (callMat e) → Sized g → Sized (addUniqueEdge e g)
add e g p h with edgeInBool e g
... | True = h
... | False = insert p h

@0 merge : ∀ es g → Sized es → Sized g → Sized (mergeEdges es g)
merge [] g _ h = h
merge (e ∷ es) g p h = merge es (addUniqueEdge e g) (λ i → p (InThere i)) (add e g (p InHere) h)

@0 close-one : ∀ e es st → Columns (callSrcAr e) (callMat e) → Sized (fst st) →
  Sized (fst (closeWithOne e es st))
close-one e [] st p h = h
close-one e (f ∷ fs) (g , ch) p h with callDst e == callSrc f
... | False = close-one e fs (g , ch) p h
... | True with edgeInBool (compEdge f e) g
...   | True = close-one e fs (g , ch) p h
...   | False = close-one e fs ((compEdge f e ∷ g) , True) p
  (insert (product-columns (callMat f) p) h)

@0 round-width : ∀ es fs st → Sized es → Sized (fst st) → Sized (fst (closeStepGo es fs st))
round-width [] fs st p h = h
round-width (e ∷ es) fs st p h =
  round-width es fs (closeWithOne e fs st) (λ i → p (InThere i)) (close-one e fs st (p InHere) h)

@0 closure : ∀ (fl : Fuel) g ctx {out} → Sized g →
  runTCM (closeGraphF {{fl = fl}} g) ctx ≡ Right out → Sized out
closure None g ctx h ()
closure (More {{fl}}) g ctx h eq with closeStepGo g g (g , False) | round-width g g (g , False) h h
... | g′ , True | k = closure fl g′ ctx k eq
... | g′ , False | k with eq
...   | refl = k

-- An independent check for a stored graph. In particular this can be
-- run on the graph projected from a WfTermination certificate.
@0 width? : Index → SizeRow → Bool
width? Zero [] = True
width? (Suc n) (_ ∷ r) = width? n r
width? _ _ = False

@0 columns? : Index → CallMat → Bool
columns? n [] = True
columns? n (r ∷ m) = width? n r && columns? n m

@0 sized? : List CallEdge → Bool
sized? [] = True
sized? (e ∷ g) = columns? (callSrcAr e) (callMat e) && sized? g

@0 width-ok : ∀ n r → width? n r ≡ True → Width n r
width-ok Zero [] _ = nil
width-ok (Suc n) (_ ∷ r) p = cons (width-ok n r p)

@0 columns-ok : ∀ n m → columns? n m ≡ True → Columns n m
columns-ok n [] _ = empty
columns-ok n (r ∷ m) h with width? n r in p
... | False = case h of λ ()
... | True = row (width-ok n r p) (columns-ok n m h)

@0 sized-ok : ∀ g → sized? g ≡ True → Sized g
sized-ok [] _ ()
sized-ok (e ∷ g) h with columns? (callSrcAr e) (callMat e) in p
... | False = case h of λ ()
... | True = insert (columns-ok _ _ p) (sized-ok g h)
