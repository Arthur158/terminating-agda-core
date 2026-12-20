{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Checkers.Converter using (synEqTerm)
open import Agda.Core.Metatheory.DependentTransport using (same-type)
open import Agda.Core.Metatheory.ErasureCorrectness using (EvalC)
import Agda.Core.Metatheory.CheckedReduction as SR
import Agda.Core.Metatheory.FoldUpdate as U
import Agda.Core.Metatheory.ListFoldPreservation as LF

module Agda.Core.Metatheory.FoldComposition (rs : RawSignature) where

private
  instance
    @0 ig : Globals
    ig = buildGlobals rs
  open module @0 G = Globals ig
  @0 ε : Scope Name
  ε = mempty

module Checked {{@0 sig : Signature}} (fl : Fuel) (s : SC.Scoped.WfFullSignature rs sig)
    (@0 ok : SC.Scoped.checkRawSignature rs fl ≡ Right (sig , s)) where

  module @0 C (f : NameIn defScope) = LF.Checked rs {{sig}} fl s ok f
    using (module Automatic; module Run; module Scheme; module Discover; module CellLayout; call)

  -- Compare open templates once. Concrete tails may be computations
  -- outside the syntactic equality checker's supported fragment.
  record Template (f : NameIn defScope) (p : C.Automatic.Result f) : Set where
    field
      code : Term U.γ
      law : ∀ m ms → U.apply code ms m ≡ C.Run.pair f (C.Automatic.scheme f p) m ms

  module Side (f : NameIn defScope) where
    module @0 P = C.Automatic.Parser f
    @0 code : P.Result → Term U.γ
    code r = TDataCon {d = P.Result.d r} (P.Result.cons r)
      (C.CellLayout.template (C.Discover.Found.k (P.Result.evidence r)))

    @0 template : (p : C.Automatic.Result f) → Template f p
    template (C.Automatic.typing-only H p) =
      let r = C.Automatic.Weak.Certificate.parsed p
          k = C.Discover.Found.k (P.Result.evidence r)
      in record { code = code r ; law = λ m ms →
        cong (TDataCon {d = P.Result.d r} (P.Result.cons r)) (C.CellLayout.instantiate k ms m) }
    template (C.Automatic.evaluated H p) =
      let r = C.Automatic.Strong.Certificate.parsed p
          k = C.Discover.Found.k (P.Result.evidence r)
      in record { code = code r ; law = λ m ms →
        cong (TDataCon {d = P.Result.d r} (P.Result.cons r)) (C.CellLayout.instantiate k ms m) }

  module Link (f g : NameIn defScope) (@0 p : C.Automatic.Result f) (@0 q : C.Automatic.Result g) where
    module @0 P = C.Run f (C.Automatic.scheme f p)
    module @0 Q = C.Run g (C.Automatic.scheme g q)
    module @0 A = C.Scheme f (C.Automatic.scheme f p)
    module @0 B = C.Scheme g (C.Automatic.scheme g q)

    record Alignment : Set where
      field
        list : A.L ≡ B.L
        empty : P.empty ≡ Q.empty
        pair : ∀ m ms → P.pair m ms ≡ Q.pair m ms

    record Compatible : Set where
      constructor compatible
      field
        alignment : Alignment
        head-map : ∀ m → A.E m → B.E m

    @0 evidence : (a : C.Automatic.Result f) (b : C.Automatic.Result g) →
      Maybe (∀ m → C.Scheme.E (C.Automatic.scheme f a) m → C.Scheme.E (C.Automatic.scheme g b) m)
    evidence (C.Automatic.typing-only H _) (C.Automatic.typing-only K _) = do
      Erased refl ← same-type H K
      Just (λ _ h → h)
    evidence (C.Automatic.typing-only _ _) (C.Automatic.evaluated _ _) = Nothing
    evidence (C.Automatic.evaluated H _) (C.Automatic.typing-only K _) = do
      Erased refl ← same-type H K
      Just (λ _ h → SR.Preserved.original h)
    evidence (C.Automatic.evaluated H _) (C.Automatic.evaluated K _) = do
      Erased refl ← same-type H K
      Just (λ _ h → h)

    @0 align : Maybe Alignment
    align = do
      Erased l ← same-type A.L B.L
      Erased e ← synEqTerm P.empty Q.empty
      let x = Side.template f p
          y = Side.template g q
      Erased c ← synEqTerm (Template.code x) (Template.code y)
      Just record
        { list = l ; empty = e
        ; pair = λ m ms → trans (sym (Template.law x m ms))
          (trans (cong (λ u → U.apply u ms m) c) (Template.law y m ms)) }

    @0 check : Maybe Compatible
    check = do
      h ← evidence p q
      a ← align
      Just (compatible a h)

    module Replay (@0 a : Alignment) where
      open module @0 D = Alignment a
      @0 source : ∀ {xs} → CtxEmpty ⊢ xs ∶ A.L → CtxEmpty ⊢ xs ∶ B.L
      source {xs} = transport (λ L → CtxEmpty ⊢ xs ∶ L) list

      -- A producer may carry less evidence than a consumer needs.
      -- Check the actual heads, preserving the original terms and length.
      @0 enrich : (∀ m → A.E m → Maybe (B.E m)) → ∀ {xs k} → P.Items xs k → Maybe (Q.Items xs k)
      enrich ask {xs} (P.stop t ev) = Just (Q.stop (source t) (transport (EvalC xs) empty ev))
      enrich ask {xs} (P.cell {m = m} {ms} t ev h tail) = do
        h' ← ask m h
        rest ← enrich ask tail
        Just (Q.cell {m = m} {ms} (source t) (transport (EvalC xs) (pair m ms) ev) h' rest)

    module Use (@0 link : Compatible) where
      open module @0 K = Compatible link
      open module @0 D = Alignment alignment
      open module @0 R = Replay alignment using (source)

      @0 transfer : ∀ {xs k} → P.Items xs k → Q.Items xs k
      transfer {xs} (P.stop t ev) = Q.stop (source t) (transport (EvalC xs) empty ev)
      transfer {xs} (P.cell {m = m} {ms} t ev h tail) =
        Q.cell {m = m} {ms} (source t) (transport (EvalC xs) (pair m ms) ev)
          (head-map m h) (transfer tail)

      @0 same-heads : ∀ {xs k} (ts : P.Items xs k) → Q.heads (transfer ts) ≡ P.heads ts
      same-heads (P.stop _ _) = refl
      same-heads (P.cell {m = m} _ _ _ tail) = cong (m ∷_) (same-heads tail)

      @0 consume : ∀ {n xs k} → SR.Preserved n B.A → P.Finite xs k →
        SR.Preserved (C.call g n xs) B.A
      consume seed ts = Q.preserve seed (transfer (P.Finite.items ts))

      module Produce (@0 law : P.Push) where
        module @0 O = P.Output law
        @0 compose : ∀ {n acc xs j k} → SR.Preserved n B.A → P.Finite acc j → P.Items xs k →
          SR.Preserved (C.call g n (C.call f acc xs)) B.A
        compose seed acc ts = consume seed (O.produce acc ts)

        module Search (@0 initial : SR.Preserved P.empty A.A)
            (@0 element : (m : Term ε) → Maybe (A.E m)) where
          module @0 S = O.Search initial element
          @0 certify : ∀ {n} → SR.Preserved n B.A → (xs : Term ε) →
            Maybe (SR.Preserved (C.call g n xs) B.A)
          certify seed xs = do
            k , ts ← S.recover xs
            Just (consume seed ts)
