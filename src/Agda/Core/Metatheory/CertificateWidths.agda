{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Raw
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
open import Agda.Core.Checkers.Termination
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.TCM.TCM
open import Agda.Core.Metatheory.GraphWidths using (closure)
open import Agda.Core.Metatheory.MatrixPowers using (Sized)
open import Agda.Core.Metatheory.CollectionWidths using (Safe; run; unchanged; _followedBy_; definition)

module Agda.Core.Metatheory.CertificateWidths (rs : RawSignature) where

open SC.Scoped rs
private
  instance
    @0 ig : Globals
    ig = buildGlobals rs
  open module @0 G = Globals ig

module Table {{@0 sig : Signature}} where
  @0 graph : WfTermination sig → List CallEdge
  graph (MkWfTermination g _ _ _) = g

  @0 certificate : WfFullSignature sig → WfTermination sig
  certificate (MkWfFullSignature _ _ _ _ _ _ t) = t

  opaque
    unfolding ScopeThings ScopeCheckThings
    @0 collect : ∀ fl {@0 α} (sc : Singleton α) f → Safe (collectAllDefCalls sig fl sc f)
    collect fl ([] ⟨ refl ⟩) f = unchanged
    collect fl ((Erased x ∷ xs) ⟨ refl ⟩) f =
      definition fl (f (⟨ x ⟩ inHere)) followedBy
      collect fl (xs ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y)))

  @0 termination : ∀ fl {t} → checkWfTermination sig fl ≡ Right t → Sized (graph t)
  termination fl with collectAllDefCalls sig fl singDefScope id []
                      | run (collect fl singDefScope id) [] (λ ())
  ... | Left _ | _ = λ ()
  ... | Right direct | p with runTCM (closeGraphF {{fl = fl}} direct) (MkTCEnv (sing sig) fl) in cl
  ...   | Left _ = λ ()
  ...   | Right g with runTCM (checkClosedGraph g) (MkTCEnv (sing sig) fl)
  ...     | Left _ = λ ()
  ...     | Right (Erased _) with runTCM (checkTerminatingGraph g) (MkTCEnv (sing sig) fl)
  ...       | Left _ = λ ()
  ...       | Right (Erased _) with checkAllDefCalls sig fl g singDefScope id
  ...         | Left _ = λ ()
  ...         | Right tab = λ where refl → closure fl direct (MkTCEnv (sing sig) fl) p cl

-- Keep the output pair intact while inspecting the checks. The signature
-- obtained by scope checking determines the type of the remaining proofs.
@0 raw-termination : ∀ fl {out} → checkRawSignature fl ≡ Right out →
  checkWfTermination (fst out) fl ≡ Right (Table.certificate {{fst out}} (snd out))
raw-termination fl with scopeCheckSignature
... | Left _ = λ ()
... | Right sig with checkAllDatas sig fl singDataScope id
...   | Left _ = λ ()
...   | Right _ with computePosRanks sig fl
...     | Left _ = λ ()
...     | Right pr with checkAllDefRanks sig fl pr singDefScope id
...       | Left _ = λ ()
...       | Right _ with checkAllCons sig fl pr singDataScope id
...         | Left _ = λ ()
...         | Right _ with checkAllRecs sig fl pr singRecScope id
...           | Left _ = λ ()
...           | Right _ with checkAllDefs sig fl singDefScope id
...             | Left _ = λ ()
...             | Right _ with checkWfTermination sig fl in checked
...               | Left _ = λ ()
...               | Right _ = λ where refl → checked

@0 raw-widths : ∀ fl {out} → checkRawSignature fl ≡ Right out →
  Sized {{sig = fst out}} (Table.graph {{fst out}} (Table.certificate {{fst out}} (snd out)))
raw-widths fl {out} eq = Table.termination {{fst out}} fl (raw-termination fl eq)
