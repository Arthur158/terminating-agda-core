{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Metatheory.RawSignatureExtension using (Prefix; Slot; embed; New; module Extend)
open import Agda.Core.Metatheory.RawScopeCompleteness using (RawSignatureScoped; RawDefEntryScoped; AllL)
open import Agda.Core.Metatheory.StructuralSignature using (scopedSigOf)
import Agda.Core.Metatheory.GlobalBodies as Bodies
import Agda.Core.Metatheory.GlobalTyping as Typing
import Agda.Core.Metatheory.ScopedSignatureExtension as Map
import Agda.Core.Checkers.ScopeCheck as SC

import Agda.Core.Metatheory.RawTypingExtension as RawLift
import Agda.Core.Rules.WellFormed as WF

module Agda.Core.Metatheory.GlobalWellFormed
  {xs ys} (p : Prefix xs ys) (ds : List RawDataEntry) (rs : List RawRecEntry)
  (sc : RawSignatureScoped (MkRawSignature xs ds rs))
  (fresh : New (RawDefEntryScoped (MkRawSignature ys ds rs)) p) where

private
  src = SC.buildGlobals (MkRawSignature xs ds rs)
  dst = SC.buildGlobals (MkRawSignature ys ds rs)
  @0 target : RawSignatureScoped (MkRawSignature ys ds rs)
  target = Extend.signature p ds rs sc fresh
  module D = Bodies.Grow p ds rs sc fresh
  module E = Map p ds rs
  module L = Typing.Lift p ds rs (scopedSigOf sc) (scopedSigOf target)
  module R = RawLift p ds rs sc fresh
  module A = WF {{src}} {{scopedSigOf sc}}
  module B = WF {{dst}} {{scopedSigOf target}}

  @0 injective : {a b : SigDefinition {{dst}}} →
    defBody {{dst}} a ≡ defBody {{dst}} b → a ≡ b
  injective {FunctionDef _} {FunctionDef _} refl = refl
  injective {AxiomDef} {AxiomDef} refl = refl

  @0 definition : SigDefinition {{src}} → SigDefinition {{dst}}
  definition (FunctionDef u) = FunctionDef (E.term u)
  definition AxiomDef = AxiomDef

  opaque
    unfolding D.M.Bodies D.M.result-term
    @0 lookup-definition : D.M.Bodies → (f : Slot xs) (a : SigDefinition {{src}}) →
      getDefinition {{src}} (scopedSigOf sc) f ≡ a →
      getDefinition {{dst}} (scopedSigOf target) (embed p f) ≡ definition a
    lookup-definition h f a eq = injective (trans (sym (h f))
      (trans (cong (λ b → D.M.result-term (defBody {{src}} b)) eq) (body a)))
      where
      body : (b : SigDefinition {{src}}) →
        D.M.result-term (defBody {{src}} b) ≡ defBody {{dst}} (definition b)
      body (FunctionDef _) = refl
      body AxiomDef = refl

  opaque
    unfolding Map.term Map.context
    @0 formation : AllL (λ e → D.Supported (rawDefBody e)) xs →
      (a : Type {{src}} (Monoid.mempty iMonoidScope)) →
      (d : A.WfType CtxEmpty a) → R.Supported d → B.WfType CtxEmpty (E.ty a)
    formation hs (El s u) d i =
      subst0 (R.B.TyTerm CtxEmpty (E.term u)) (L.universe s) (R.reuse hs d i)

@0 Supported : ∀ {f} → A.WfDef f → Set
Supported (A.MkWfFunDef _ _ _ d t) = R.Supported d × R.Supported t
Supported (A.MkWfAxiomDef _ _ d) = R.Supported d

opaque
  unfolding Map.context
  @0 reuse : AllL (λ e → D.Supported (rawDefBody e)) xs →
    (f : Slot xs) → D.Declared f → (w : A.WfDef f) → Supported w →
    B.WfDef (embed p f)
  reuse hs f decl (A.MkWfFunDef .f u eq d t) (i , j) =
    B.wfFunDef' (embed p f) _ (sym (D.lookup-type f decl)) (E.term u)
      (lookup-definition (D.from-source hs) f (FunctionDef u) eq)
      (formation hs (getType {{src}} (scopedSigOf sc) f) d i) (R.reuse hs t j)
  reuse hs f decl (A.MkWfAxiomDef .f eq d) i =
    B.wfAxiomDef' (embed p f) _ (sym (D.lookup-type f decl))
      (lookup-definition (D.from-source hs) f AxiomDef eq)
      (formation hs (getType {{src}} (scopedSigOf sc) f) d i)
