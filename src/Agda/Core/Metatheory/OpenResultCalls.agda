{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Raw
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination using (unAppSpine)
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.SpineReplay using
  (apps; rebuild; close-apps; local-let; annotation; beta)
open import Agda.Core.Metatheory.ErasureCorrectness using (EvCDataCon)
open import Agda.Core.Metatheory.ErasedCorrectness using (⊥-elim)
open import Agda.Core.Metatheory.CoreMetatheory using (maxNat)
import Agda.Core.Metatheory.FiniteCases as FC
import Agda.Core.Metatheory.ResultTermination as Result

module Agda.Core.Metatheory.OpenResultCalls (rs : RawSignature) where

private
  instance
    @0 ig : Globals
    ig = buildGlobals rs
  open module @0 G = Globals ig
  variable
    @0 α γ : Scope Name
    @0 β : RScope Name

module Whole {{@0 sig : Signature}} (fl : Fuel) (s : SC.Scoped.WfFullSignature rs sig)
    (@0 ok : SC.Scoped.checkRawSignature rs fl ≡ Right (sig , s)) where
  module @0 C = Result.Whole rs {{sig}} fl s ok
  module @0 D = C.D
  module @0 B = C.B

  -- Check the spine before substitution. Each slot has its own family.
  @0 Args : D.Env α → NameIn defScope → Index → Index → List (Term α) → Set
  Args δ f i k es = ∀ θ → D.Inputs δ θ → B.Inputs f i k (map (substTerm θ) es)

  @0 call : C.Total → ∀ {δ : D.Env α} f (es : List (Term α)) →
    Args δ f Zero (B.arity f) es → D.Expr δ (C.family f) (apps (TDef f) es)
  call total f es p θ ρ = transport (D.Value (C.family f))
    (close-apps θ (TDef f) es) (total f _ (p θ ρ))

  -- Fuel bounds syntax inspection only. Successful plans work for all
  -- finite closing environments without another fuel or graph check.
  module Search (@0 total : C.Total) where
    opaque
      unfolding RScope
      mutual
        @0 inspect : Fuel → (δ : D.Env α) (a : Maybe NameData) (e : Term α) →
          Maybe (D.Expr δ a e)
        inspect None _ _ _ = Nothing
        inspect (More {{k}}) δ a (TDataCon {d = d} c es) = do
          eq ← D.same (Just d) a
          p ← fields k δ (D.fields c) es
          Just (λ θ ρ → transport (λ b → D.Value b _) eq
            (fst (p θ ρ) , D.node EvCDataCon (snd (p θ ρ))))
        inspect (More {{k}}) δ a (TAnn e A) = do
          p ← inspect k δ a e
          Just (λ θ ρ → D.rewind annotation (p θ ρ))
        inspect (More {{k}}) δ a (TLet x e b) = do
          d ← C.hint δ e
          p ← inspect k δ (Just d) e
          q ← inspect k (D.add {x = x} (Just d) δ) a b
          Just (λ θ ρ → D.rewind (local-let θ e b)
            (q (θ ▹ x ↦ substTerm θ e) (D.extend {θ = θ} {x = x} ρ (p θ ρ))))
        inspect (More {{k}}) δ a (TApp (TLam x b) e) = do
          d ← C.hint δ e
          p ← inspect k δ (Just d) e
          q ← inspect k (D.add {x = x} (Just d) δ) a b
          Just (λ θ ρ → D.rewind (beta θ b (substTerm θ e))
            (q (θ ▹ x ↦ substTerm θ e) (D.extend {θ = θ} {x = x} ρ (p θ ρ))))
        inspect (More {{k}}) δ a (TCase {x = x} d r e bs m) = do
          eq ← D.same (D.tag m) a
          p ← inspect k δ (Just d) e
          qs ← arms k δ (D.tag m) bs
          Just (transport (λ b → D.Expr δ b (TCase {x = x} d r e bs m)) eq
            (D.match {x = x} {r = r} {δ = δ} e bs m p qs))
        inspect (More {{k}}) δ a t with unAppSpine t | rebuild t []
        ... | TDef f , es | eq = do
          hit ← D.same (C.family f) a
          p ← arguments k δ f Zero (B.arity f) es
          Just (transport (D.Expr δ a) eq
            (transport (λ b → D.Expr δ b (apps (TDef f) es)) hit (call total {δ = δ} f es p)))
        ... | _ | _ = D.inspect δ a t

        @0 arguments : Fuel → (δ : D.Env α) → ∀ f i n es → Maybe (Args δ f i n es)
        arguments k δ f i Zero [] = Just (λ θ ρ → B.nil)
        arguments k δ f i (Suc n) (e ∷ es) = do
          p ← inspect k δ (D.slot f i) e
          ps ← arguments k δ f (Suc i) n es
          Just (λ θ ρ → B.cons (p θ ρ) (ps θ ρ))
        arguments _ _ _ _ _ _ = Nothing

        @0 fields : Fuel → (δ : D.Env α) (tel : Telescope γ β) (es : TermS α β) →
          Maybe (D.Fields δ tel es)
        fields k δ EmptyTel TSNil = Just (λ θ ρ → zero , D.nil)
        fields k δ (ExtendTel q x A tel) (TSCons e es) = do
          p ← inspect k δ (D.tag A) e
          ps ← fields k δ tel es
          Just (λ θ ρ → maxNat (suc (fst (p θ ρ))) (fst (ps θ ρ)) ,
            D.cons (snd (p θ ρ)) (snd (ps θ ρ)))

        @0 arms : ∀ {d} {cs : RScope (NameDataCon d)} → Fuel → (δ : D.Env α) (a : Maybe NameData)
          (bs : Branches α d cs) → Maybe (D.Arms δ a bs)
        arms k δ a BsNil = Just (λ c i → ⊥-elim (FC.Family.absent _ i))
        arms k δ a (BsCons (BAbsurd _ _) _) = Nothing
        arms k δ a (BsCons (BBranch (sing h) r b) bs) = do
          p ← inspect k (D.push δ (D.fields h)) a b
          D.prepend-arm {δ = δ} {a = a} h r b bs p <$> arms k δ a bs
