{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Metatheory.RawSignatureExtension using (Prefix; New; module Extend)
open import Agda.Core.Metatheory.RawScopeCompleteness using (RawSignatureScoped; RawDefEntryScoped; AllL)
open import Agda.Core.Metatheory.StructuralSignature using (scopedSigOf)
import Agda.Core.Metatheory.GlobalBodies as Bodies
import Agda.Core.Metatheory.GlobalTyping as Typing
import Agda.Core.Metatheory.ScopedSignatureExtension as Map
import Agda.Core.Checkers.ScopeCheck as SC

module Agda.Core.Metatheory.RawTypingExtension
  {xs ys} (p : Prefix xs ys) (ds : List RawDataEntry) (rs : List RawRecEntry)
  (sc : RawSignatureScoped (MkRawSignature xs ds rs))
  (fresh : New (RawDefEntryScoped (MkRawSignature ys ds rs)) p) where

private
  src = SC.buildGlobals (MkRawSignature xs ds rs)
  @0 target : RawSignatureScoped (MkRawSignature ys ds rs)
  target = Extend.signature p ds rs sc fresh
  module D = Bodies.Grow p ds rs sc fresh
  module M = Map p ds rs
  module T = Typing.Lift p ds rs (scopedSigOf sc) (scopedSigOf target)
  module R = T.Over (λ _ f → D.Declared f) (λ f h → D.lookup-type f h)

open T using (module A; module B) public
open R using (Supported) public

-- Definition lookup and body equality follow from the source. Data and
-- record rules separately require agreement of the declaration fields used.
@0 reuse : AllL (λ e → D.Supported (rawDefBody e)) xs →
  ∀ {@0 α} {Γ : Context {{src}} α} {u a} (d : A.TyTerm Γ u a) →
  Supported d → B.TyTerm (M.context Γ) (M.term u) (M.ty a)
reuse bs = R.move-typing (D.from-source bs)

-- No raw syntax premises, including at references under binders.
module Automatic = T.Over (λ _ _ → ⊤) (λ f _ → D.lookup-type f (D.declared f))

@0 reuse-automatic : ∀ {@0 α} {Γ : Context {{src}} α} {u a} (d : A.TyTerm Γ u a) →
  Automatic.Supported d → B.TyTerm (M.context Γ) (M.term u) (M.ty a)
reuse-automatic = Automatic.move-typing D.stable
