{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Raw
open import Agda.Core.Metatheory.RawScopeCompleteness
open import Agda.Core.Metatheory.RawSignatureExtension
open import Agda.Core.Metatheory.RawDefinitionDependencies using
  (RawSigDefOrdered; rawCheckAcyclic; rdoCons; rdoNil)
import Agda.Core.Metatheory.RawTypingExtension as Transport

module Agda.Core.Metatheory.FreshDefinition where

-- Raw global references use numeric slots. A display name may be reused.
install : RawSignature → RawDefEntry → RawSignature
install (MkRawSignature xs ds rs) e = MkRawSignature (xs ++ (e ∷ [])) ds rs

nextSlot : RawSignature → Nat
nextSlot sig = lenL (rawDefs sig)

@0 prefix : ∀ xs e → Prefix xs (xs ++ (e ∷ []))
prefix [] e = start
prefix (_ ∷ xs) e = keep (prefix xs e)

@0 fresh : ∀ (xs : List RawDefEntry) e → lenL xs <ℕ lenL (xs ++ (e ∷ []))
fresh [] e = z<s
fresh (_ ∷ xs) e = s<s (fresh xs e)

@0 installed : ∀ xs e → nthL (xs ++ (e ∷ [])) (lenL xs) (fresh xs e) ≡ e
installed [] e = refl
installed (_ ∷ xs) e = installed xs e

@0 distinct : ∀ {i n} → i <ℕ n → i ≠ n
distinct z<s ()
distinct (s<s h) refl = distinct h refl

private
  @0 one : ∀ {P} xs e → P e → New P (prefix xs e)
  one [] e h = suffix (allCons h allNil)
  one (_ ∷ xs) e h = old (one xs e h)

  @0 order : ∀ {ord} xs e n → RawSigDefOrdered ord (lenL xs + n) (rawDefBody e) →
    NewOrder ord n (prefix xs e)
  order [] (MkRawDefEntry _ _ _ _) n h = rdoCons h rdoNil
  order {ord} (_ ∷ xs) e n h = order {ord} xs e (suc n)
    (subst0 (λ i → RawSigDefOrdered ord i (rawDefBody e)) (sym (addSucR (lenL xs) n)) h)

module @0 Insert (xs : List RawDefEntry) (ds : List RawDataEntry) (rs : List RawRecEntry)
  (e : RawDefEntry) where
  private
    src = MkRawSignature xs ds rs
    dst = install src e
    module E = Extend (prefix xs e) ds rs

  @0 preserves-order : ∀ {ord} → rawCheckAcyclic src ord ≡ True →
    RawSigDefOrdered ord (nextSlot src) (rawDefBody e) → rawCheckAcyclic dst ord ≡ True
  preserves-order {ord} ok h = acyclic {ord = ord} (prefix xs e) ds rs ok
    (order xs e 0 (subst0 (λ i → RawSigDefOrdered ord i (rawDefBody e)) (sym (addZeroR (lenL xs))) h))

  -- Check a nonrecursive addition against the old scope. No target
  -- scoping or typing evidence for the transported judgment is needed.
  @0 addition : RawDefEntryScoped src e → New (RawDefEntryScoped dst) (prefix xs e)
  addition (rawDefEntryScoped a b) = one xs e (rawDefEntryScoped (E.ty a) (E.body b))

  module Checked (sc : RawSignatureScoped src) (h : RawDefEntryScoped src e) where
    @0 scoped : RawSignatureScoped dst
    scoped = E.signature sc (addition h)

    open Transport (prefix xs e) ds rs sc (addition h) public

-- The plugin checks the new entry in the source scope, so a reference
-- to its own fresh slot fails. The result retains only the output at runtime.
record Installation (src : RawSignature) (e : RawDefEntry) : Set where
  constructor installedAtEnd
  field
    output : RawSignature
    @0 exact : output ≡ install src e
    @0 accepted : RawDefEntryScoped src e
open Installation public

tryInstall : (src : RawSignature) (e : RawDefEntry) → Maybe (Installation src e)
tryInstall src e with recogDefEntry src e
... | Nothing = Nothing
... | Just h = Just (installedAtEnd (install src e) refl h)

module @0 Success (xs : List RawDefEntry) (ds : List RawDataEntry) (rs : List RawRecEntry)
  (e : RawDefEntry) (sc : RawSignatureScoped (MkRawSignature xs ds rs))
  (result : Installation (MkRawSignature xs ds rs) e) where
  open Insert.Checked xs ds rs e sc (accepted result) public

  @0 output-scoped : RawSignatureScoped (output result)
  output-scoped = subst0 (λ v → RawSignatureScoped v) (sym (exact result)) scoped
