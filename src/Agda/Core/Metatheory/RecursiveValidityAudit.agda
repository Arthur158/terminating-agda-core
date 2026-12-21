{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Rules.Conversion
open import Agda.Core.Metatheory.BranchAudit using (branch-globals; sig)
open import Agda.Core.Metatheory.ConversionValidityAudit using (witness; hidden-cast; invalid)
open import Agda.Core.Metatheory.RecursiveValidity
open import Agda.Core.Metatheory.AuditSupport using (fuel)
open import Agda.Core.TCM.TCM using (MkTCEnv)
import Agda.Core.Metatheory.CheckerCoverage as C

module Agda.Core.Metatheory.RecursiveValidityAudit where

private
  instance
    @0 ig : Globals
    ig = branch-globals

-- The final type stays Level regardless of how many casts intervene.
@0 buried : Nat → CtxEmpty ⊢ TLet "unused" TLZero TLZero ∶ levelType
buried zero = fst hidden-cast
buried (suc n) = TyConv (buried n) CTypeRefl

@0 find-bad : ∀ n → Select (buried n) witness
find-bad zero P h = fst (fst (snd h))
find-bad (suc n) P h = find-bad n P (snd h)

@0 impossible : ∀ n → Certified (buried n) → ⊥
impossible n = excludes (find-bad n) invalid

-- The good proof uses the same syntax. Its body lives under the let.
@0 body : CtxLet CtxEmpty "unused" TLZero levelType ⊢ TLZero ∶ levelType
body = TyLZero

@0 good : CtxEmpty ⊢ TLet "unused" TLZero TLZero ∶ levelType
good = TyLet TyLZero body

@0 assembled : Certified good
assembled = build-term good (((0 , TyLevel , tt) , tt) ,
  (((0 , TyLevel , tt) , tt) , tt) , (((0 , TyLevel , tt) , tt) , tt))

@0 under-binder : Select good body
under-binder P h = fst (snd (snd h))

@0 inside : ValidType (CtxLet CtxEmpty "unused" TLZero levelType) levelType
inside = at-premise under-binder assembled

-- Derive the local facts directly from successful public inference.
@0 run-proof : CtxEmpty ⊢ TLMax TLZero (TLSuc TLZero) ∶ levelType
run-proof = TyLMax (TyConv TyLZero CTypeRefl) (TyConv (TyLSuc (TyConv TyLZero CTypeRefl)) CTypeRefl)

@0 from-run : Every Local run-proof
from-run = inferred {Γ = CtxEmpty} {u = TLMax TLZero (TLSuc TLZero)}
  (C.lmax C.lzero (C.lsuc C.lzero)) (MkTCEnv (sing sig) (fuel 15))
  {r = levelType , run-proof} refl

import Agda.Core.Metatheory.BinderValidity as B

-- The family and its instance are recovered together under a let.
@0 let-types : ValidType CtxEmpty levelType ×
  (ValidType (CtxLet CtxEmpty "unused" TLZero levelType) levelType ×
   ValidType CtxEmpty levelType)
let-types = fst (B.hereditary good assembled)

@0 pi-proof : CtxEmpty ⊢ TPi QOmega "x" levelType levelType ∶
  sortType (funSort levelSort levelSort)
pi-proof = TyConv (TyConv (TyPi TyLZero TyLZero TyLevel TyLevel) CTypeRefl) CTypeRefl

open import Agda.Core.Metatheory.IntrinsicUniverses

@0 pi-local : Every Local pi-proof
pi-local =
  let w = sort-formed {Γ = CtxEmpty} {s = funSort levelSort levelSort}
            (fun-kind {s = levelSort} {k = levelSort} level-kind level-kind)
  in (w , tt) , (w , tt) , (w , tt) ,
    ((level-type , tt) , tt) , ((level-type , tt) , tt) ,
    (((sort-formed {s = levelSort} level-kind) , tt) , tt) ,
    (((sort-formed {s = levelSort} level-kind) , tt) , tt)

@0 pi-components : B.Components CtxEmpty "x" levelType levelType
pi-components = B.expose (pi-proof , build-term pi-proof pi-local)

-- Composition works for arbitrary local evidence under a changed context.
@0 wrapped : CtxEmpty ⊢ TLet "unused" TLZero TLZero ∶ levelType
wrapped = TyConv good CTypeRefl

@0 below-cast : Select wrapped good
below-cast P h = fst (snd h)

@0 composed : Select wrapped body
composed = compose-select below-cast under-binder

@0 local-body : Every Local body
local-body = subtree composed Local (necessary wrapped (build-term wrapped
  (((0 , TyLevel , tt) , tt) , necessary good assembled)))
