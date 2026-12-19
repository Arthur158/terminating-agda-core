{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Checkers.Termination
open import Agda.Core.TCM.TCM
open import Agda.Core.TCM.Instances
import Agda.Core.Metatheory.ResultTermination as U

module Agda.Core.Metatheory.CheckedCalls (rs : RawSignature) where

private
  instance
    @0 ig : Globals
    ig = buildGlobals rs
  open module @0 G = Globals ig
  variable
    @0 α : Scope Name

module Head {{@0 sig : Signature}} where
  @0 observedDef : (h : NameIn defScope) → Singleton (getDefinition sig h)
  observedDef h = sing (getDefinition sig h)

  @0 success : ∀ {A B : Set} (d : Dec A) (yes : @0 {{A}} → TCM B) msg env {p} →
    runTCM (ifDec d yes (tcError msg)) env ≡ Right p → A
  success (True ⟨ ok ⟩) _ _ _ _ = ok
  success (False ⟨ _ ⟩) _ _ _ ()

  @0 membership : ∀ (fl ambient : Fuel) (g : List CallEdge) caller ar gd (env : SizeEnv α) ps
    (e : Term α) h es (spine : unAppSpine e ≡ (TDef h , es)) b →
    getDefinition sig h ≡ FunctionDef b →
    ∀ {p} → runTCM (checkDefHeadCallF {{fl = fl}} g caller ar gd env ps e h es spine)
      (MkTCEnv (sing sig) ambient) ≡ Right p →
    edgeInBool (MkCallEdge caller (Suc ar) (nameInNat h)
      (buildCallMat gd ar (funArity b) env ps es)) g ≡ True
  membership fl ambient g caller ar gd env ps e h es spine b def
    with observedDef h
  ... | AxiomDef ⟨ eq ⟩ with trans {z = AxiomDef} (sym def) eq
  ...   | ()
  membership fl ambient g caller ar gd env ps e h es spine b def
    | FunctionDef u ⟨ eq ⟩ with trans {z = FunctionDef u} (sym def) eq
  ... | refl = success ((hit == True) ⟨ isEquality hit True ⟩)
      (λ where {{ein}} → do
        ds ← checkListCallsF {{fl = fl}} g caller ar env ps es
        return (TCFunCall {gd = gd} {t = e} h u eq es spine ein ds))
      "call edge missing from termination call graph" (MkTCEnv (sing sig) ambient)
    where
      hit = edgeInBool (MkCallEdge caller (Suc ar) (nameInNat h)
        (buildCallMat gd ar (funArity u) env ps es)) g

-- Consume a successful ordinary head check without asking the client for
-- a second graph lookup. Argument realizability still includes saturation.
module FromCheck {{@0 sig : Signature}} (fl : Fuel) (s : SC.Scoped.WfFullSignature rs sig)
    (@0 ok : SC.Scoped.checkRawSignature rs fl ≡ Right (sig , s)) (f : NameIn defScope) where
  module @0 M = U rs
  module @0 C = M.Whole {{sig}} fl s ok
  module @0 I = C.In f
  open C.W.C using (graph)
  open C.B using (arity)

  @0 width : ∀ h b → getDefinition sig h ≡ FunctionDef b → arity h ≡ funArity b
  width h b def with getBody sig h | cong defBody def
  ... | Just .b | refl = refl

  @0 plan : ∀ local ambient (site : M.Site) {δ : C.D.Env α} env ps (e : Term α) h es
    (spine : unAppSpine e ≡ (TDef h , es)) b → getDefinition sig h ≡ FunctionDef b →
    ∀ {p} → runTCM (checkDefHeadCallF {{fl = local}} graph (nameInNat f) I.ar
      (M.guardOf site) env ps e h es spine) (MkTCEnv (sing sig) ambient) ≡ Right p →
    I.Args δ env ps h Zero (arity h) es → I.Plan δ env ps (C.family h) e
  plan local ambient site {δ} env ps e h es spine b def run args =
    I.invoke-edge {δ = δ} {env} {ps} {C.family h} {e} {h} {es} site spine refl args
      (transport (λ n → edgeInBool (MkCallEdge (nameInNat f) (Suc I.ar) (nameInNat h)
        (buildCallMat (M.guardOf site) I.ar n env ps es)) graph ≡ True)
        (sym (width h b def))
        (Head.membership local ambient graph (nameInNat f) I.ar (M.guardOf site)
          env ps e h es spine b def run))
