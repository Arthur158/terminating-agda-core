{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.TCM.Instances
open import Agda.Core.Metatheory.AuditSupport
open import Agda.Core.Metatheory.BranchAudit using (branch-globals; sig)
import Agda.Core.Metatheory.FormationObligations as F
import Agda.Core.Metatheory.IntrinsicChecker as I

import Agda.Core.Metatheory.IntrinsicApplication as A
import Agda.Core.Metatheory.ResultFormation as R

import Agda.Core.Metatheory.IntrinsicSubstitution as S
import Agda.Core.Metatheory.PolyRecognition as P
import Agda.Core.Metatheory.LevelFamilies as L
open import Agda.Core.Metatheory.TypeSchemes using (pi)

module Agda.Core.Metatheory.FamilyUsesAudit where

private
  instance
    @0 ig : Globals
    ig = branch-globals
  @0 ρ : TCEnv
  ρ = MkTCEnv (sing sig) (fuel 24)

  @0 present : ∀ {P : Set} → Maybe P → Set
  present (Just _) = ⊤
  present Nothing = ⊥

  @0 require-present : ∀ {P : Set} (r : Maybe P) → present r → P
  require-present (Just p) _ = p

opaque
  unfolding ScopeThings RScope extScope subExtScope subToSubst L.lower

  @0 ctx : Context (mempty ▸ "A" ▸ "B")
  ctx = (CtxEmpty , "A" ∶ sortType levelSort) , "B" ∶ sortType levelSort

  @0 a : Type (mempty ▸ "A" ▸ "B")
  a = El levelSort (TVar (⟨ "A" ⟩ inThere inHere))

  @0 b : Type (mempty ▸ "A" ▸ "B")
  b = El levelSort (TVar (⟨ "B" ⟩ inHere))

  @0 arrow : Type (mempty ▸ "A" ▸ "B")
  arrow = pi {x = "y"} QOmega a (weakenType (subBindDrop subRefl) a)

  -- B is deliberately misaligned. Only A is used, including under y.
  @0 inst : (mempty ▸ "A" ▸ "B") ⇒ mempty
  inst = (idSubst (singScope CtxEmpty) ▹ "A" ↦ TLevel) ▹ "B" ↦ TSort levelSort

  @0 selected : S.Formed CtxEmpty (substType inst arrow)
  selected = require-present (R.Selected.close inst CtxEmpty
    (snd (require-present (P.family ctx arrow) tt))) tt

  @0 pb : P.Family ctx b
  pb = require-present (P.family ctx b) tt

  @0 used : present (R.Selected.collect inst CtxEmpty
    (snd pb)) → ⊥
  used ()

  @0 under : Type (mempty ▸ "A" ▸ "B")
  under = pi {x = "y"} QOmega a (weakenType (subBindDrop subRefl) b)

  @0 pu : P.Family ctx under
  pu = require-present (P.family ctx under) tt

  @0 used-under : present (R.Selected.collect inst CtxEmpty
    (snd pu)) → ⊥
  used-under ()

  @0 unused : Term mempty
  unused = TSort (SProp TLZero)

  @0 domain : Type mempty
  domain = sortType (STyp (TLSuc TLZero))

  @0 unsupported : present (P.argument CtxEmpty unused domain) → ⊥
  unsupported ()

  @0 const-arrow : ∀ {@0 α} → Type α
  const-arrow = pi {x = "y"} QOmega levelType levelType

  @0 recognized : R.Result CtxEmpty domain unused (const-arrow {mempty ▸ "B"})
  recognized = require-present (R.recognize {Γ = CtxEmpty} {x = "B"}
    {a = domain} {v = unused} A.binding const-arrow) tt

  @0 example : CtxEmpty ⊢ TLet "B" unused (TLam "y" (TVar (⟨ "y" ⟩ inHere))) ∶ const-arrow
  example = TyLet {a = domain} {b = const-arrow} (TyProp TyLZero)
    (TyLam {a = levelType} {b = levelType} TyTVar)

  @0 checked : Certified example
  checked = extract (runTCM (F.validate 4 example) ρ) tt

  @0 direct-fails : ok (runTCM (I.formed 4 CtxEmpty const-arrow) ρ) → ⊥
  direct-fails ()

  -- The closed-over i and the fresh j are level uses, never type uses.
  @0 levels : Context (mempty ▸ "i" ▸ "B")
  levels = (CtxEmpty , "i" ∶ levelType) , "B" ∶ sortType levelSort

  @0 mixed : Type (mempty ▸ "i" ▸ "B")
  mixed = pi {x = "j"} QOmega levelType (sortType (STyp
    (TLMax (TVar (⟨ "i" ⟩ inThere (inThere inHere))) (TVar (⟨ "j" ⟩ inHere)))))

  @0 assign : (mempty ▸ "i" ▸ "B") ⇒ mempty
  assign = (idSubst (singScope CtxEmpty) ▹ "i" ↦ TLSuc TLZero) ▹ "B" ↦ TSort levelSort

  @0 mixed-ok : S.Formed CtxEmpty (substType assign mixed)
  mixed-ok = require-present (R.Selected.close assign CtxEmpty
    (snd (require-present (P.family levels mixed) tt))) tt

  -- No certificate, alignment or syntactic assumption on the second image.
  @0 any-second : (v : Term mempty) → S.Formed CtxEmpty
    (substType ((idSubst (singScope CtxEmpty) ▹ "A" ↦ TLevel) ▹ "B" ↦ v) arrow)
  any-second v = require-present (R.Selected.close
    ((idSubst (singScope CtxEmpty) ▹ "A" ↦ TLevel) ▹ "B" ↦ v) CtxEmpty
    (snd (require-present (P.family ctx arrow) tt))) tt

  @0 dep : ∀ {@0 α} → Type α
  dep = pi {x = "i"} QOmega levelType
    (sortType (STyp (TLSuc (TVar (⟨ "i" ⟩ inHere)))))

  @0 dependent : CtxEmpty ⊢ TLet "B" unused
    (TLam "i" (TSort (STyp (TVar (⟨ "i" ⟩ inHere))))) ∶ dep
  dependent = TyLet {a = domain} {b = dep} (TyProp TyLZero)
    (TyLam {a = levelType} {b = sortType (STyp (TLSuc (TVar (⟨ "i" ⟩ inHere))))}
      (TyType TyTVar))

  @0 checked-zero : Certified dependent
  checked-zero = extract (runTCM (F.validate 0 dependent) ρ) tt

  @0 direct-zero : ok (runTCM (I.formed 0 CtxEmpty dep) ρ) → ⊥
  direct-zero ()
