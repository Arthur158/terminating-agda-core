{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Checkers.Converter using (synEqTerm)
open import Agda.Core.Metatheory.ErasureCorrectness using (EvCDataCon)
import Agda.Core.Metatheory.CheckedReduction as SR
import Agda.Core.Metatheory.FoldUpdate as U
open import Agda.Core.Metatheory.DependentTransport using (same-type)
import Agda.Core.Metatheory.FoldComposition as FC

module Agda.Core.Metatheory.FoldPipeline (rs : RawSignature) where

private
  instance
    @0 ig : Globals
    ig = buildGlobals rs
  open module @0 G = Globals ig
  @0 ε : Scope Name
  ε = mempty

module Checked {{@0 sig : Signature}} (fl : Fuel) (s : SC.Scoped.WfFullSignature rs sig)
    (@0 ok : SC.Scoped.checkRawSignature rs fl ≡ Right (sig , s)) where
  module @0 F = FC.Checked rs {{sig}} fl s ok
  module @0 C = F.C

  module Base (f : NameIn defScope) (@0 p : C.Automatic.Result f)
      (@0 law : C.Run.Push f (C.Automatic.scheme f p)) where
    module @0 P = C.Run f (C.Automatic.scheme f p)
    module @0 A = C.Scheme f (C.Automatic.scheme f p)
    module @0 O = P.Output law

    -- Compute the ordered head terms separately from the evidence that
    -- the original expression evaluates to that spine.
    record Result (xs : Term ε) : Set where
      constructor result
      field
        size : Nat
        terms : List (Term ε)
        finite : P.Finite xs size
        exact : P.heads (P.Finite.items finite) ≡ terms

    @0 move : ∀ {xs ys} → xs ≡ ys → Result xs → Result ys
    move {xs} {ys} eq (result k vs fin h) = result k vs (transport (λ t → P.Finite t k) eq fin) (keep eq fin h)
      where
      @0 keep : ∀ {x y j} (e : x ≡ y) (a : P.Finite x j) → P.heads (P.Finite.items a) ≡ vs →
        P.heads (P.Finite.items (transport (λ t → P.Finite t j) e a)) ≡ vs
      keep refl a e = e

    @0 prepend : ∀ {m ms} → A.E m → Result ms → Result (P.pair m ms)
    prepend {m} {ms} h (result k vs fin eq) =
      move (P.Push.adds-cell law ms m)
        (result (suc k) (m ∷ vs) (O.extend fin h) (cong (m ∷_) eq))

    record Entry (g : NameIn defScope) : Set where
      constructor entry
      field
        apply : ∀ {n xs} → Result n → Result xs → Result (C.call g n xs)

    @0 local : Entry f
    local = entry go
      where
      @0 go : ∀ {n xs} → Result n → Result xs → Result (C.call f n xs)
      go (result j ys acc ea) (result k vs ts et) =
        result (P.size k j) (P.reverse-onto vs ys) (O.produce acc (P.Finite.items ts))
          (trans (O.produce-heads acc (P.Finite.items ts)) (cong₂ P.reverse-onto et ea))

    module Other (g : NameIn defScope) (@0 q : C.Automatic.Result g) where
      module @0 To = F.Link f g p q
      module @0 From = F.Link g f q p
      module @0 Q = To.Q

      module Build (@0 out : Q.Push) (@0 forward : To.Compatible) (@0 back : From.Compatible) where
        module @0 T = To.Use forward
        module @0 B = From.Use back
        module @0 R = Q.Output out

        @0 types : To.A.A ≡ To.B.A
        types = trans (P.Push.same-list law)
          (trans (To.Alignment.list (To.Compatible.alignment forward)) (sym (Q.Push.same-list out)))

        @0 go : ∀ {n xs} → Result n → Result xs → Result (C.call g n xs)
        go {n} {xs} (result j ys (P.finite a as) ea) (result k vs (P.finite b bs) eb) =
          let acc = Q.finite (transport (SR.Preserved n) types a) (T.transfer as)
              ts = T.transfer bs
              r = R.produce acc ts
              t = Q.Finite.items r
              kept = transport (SR.Preserved (C.call g n xs)) (sym types) (Q.Finite.kept r)
              eq = cong₂ Q.reverse-onto (trans (T.same-heads bs) eb) (trans (T.same-heads as) ea)
          in result (Q.size k j) (Q.reverse-onto vs ys) (P.finite kept (B.transfer t))
               (trans (B.same-heads t) (trans (R.produce-heads acc ts) eq))

      -- A distinct producer may transform the head before prepending it.
      -- Use its own graph proof for the call and the base representation
      -- for each new list cell. No normal form of the input is needed.
      module Map (@0 forward : To.Compatible) (@0 types : To.A.A ≡ To.B.A)
          (@0 update : Term ε → Term ε)
          (@0 sound : ∀ {m} → A.E m → A.E (update m))
          (@0 step : ∀ n m → To.B.change n m ≡ P.pair (update m) n) where
        module @0 T = To.Use forward

        @0 accumulate : ∀ {n xs k} → Result n → (ts : P.Items xs k) →
          Result (Q.fold (T.transfer ts) n)
        accumulate acc (P.stop _ _) = acc
        accumulate {n} acc (P.cell {m = m} _ _ h tail) =
          accumulate (move (sym (step n m)) (prepend (sound h) acc)) tail

        @0 finish : ∀ {n xs k} (acc : Result n) (ts : P.Items xs k) →
          Result (Q.fold (T.transfer ts) n) → Result (C.call g n xs)
        finish {n} {xs} acc ts (result j vs (P.finite _ spine) eq) =
          let seed = transport (SR.Preserved n) types (P.Finite.kept (Result.finite acc))
              kept = transport (SR.Preserved (C.call g n xs)) (sym types)
                (Q.preserve seed (T.transfer ts))
              sim = Q.simulate (T.transfer ts) n
          in result j vs (P.finite kept (P.replay (O.source kept) sim spine))
               (trans (P.replay-heads (O.source kept) sim spine) eq)

        @0 mapped : Entry g
        mapped = entry (λ acc input →
          let ts = P.Finite.items (Result.finite input)
          in finish acc ts (accumulate acc ts))

      -- The candidate first field is only a hint. Rebuild the entire
      -- constructor with the old accumulator in the tail position. Both
      -- variables in the candidate are replaced with the input head,
      -- so any dependence on the accumulator fails the exact comparison.
      @0 candidate-fields : ∀ {@0 r} → TermS U.γ r → Maybe (Term U.γ)
      candidate-fields (TSCons u (TSCons _ TSNil)) = Just u
      candidate-fields _ = Nothing

      @0 candidate : Term U.γ → Maybe (Term U.γ)
      candidate (TDataCon _ us) = candidate-fields us
      candidate _ = Nothing

      @0 update : Term U.γ → Term ε → Term ε
      update u m = U.apply u m m

      @0 preserves : (r : C.Automatic.Result f) (u : Term U.γ) →
        Maybe (∀ m → C.Scheme.E (C.Automatic.scheme f r) m →
                     C.Scheme.E (C.Automatic.scheme f r) (update u m))
      preserves (C.Automatic.typing-only H _) u = do
        valid ← U.Check.check H H u (substType SNil H)
        Just (λ m h → transport (λ a → CtxEmpty ⊢ update u m ∶ a)
          (U.closed (U.env m m) H) (valid h h))
      preserves (C.Automatic.evaluated H _) u = do
        h ← U.Check.Evidence.compile H H (λ m → SR.Preserved m H)
          SR.Preserved.original (Just (λ x → x)) u
        Just (λ m v → h v v)

      @0 operation : (r : C.Automatic.Result g) → Term U.γ
      operation (C.Automatic.typing-only H a) =
        C.Automatic.Parser.Result.operation g (C.Automatic.Weak.Certificate.parsed a)
      operation (C.Automatic.evaluated H a) =
        C.Automatic.Parser.Result.operation g (C.Automatic.Strong.Certificate.parsed a)

      @0 meaning : (r : C.Automatic.Result g) → ∀ n m →
        C.Scheme.change (C.Automatic.scheme g r) n m ≡ U.apply (operation r) n m
      meaning (C.Automatic.typing-only H a) n m = refl
      meaning (C.Automatic.evaluated H a) n m = refl

      opaque
        unfolding ScopeThings RScope
        @0 verify : (u : Term U.γ) → Maybe (∀ n m → To.B.change n m ≡ P.pair (update u m) n)
        verify u = do
          let t = F.Side.template f p
              c = F.Template.code t
              h = U.apply u U.item U.item
          Erased eq ← synEqTerm (operation q) (U.apply c U.seed h)
          Just (λ n m → trans (meaning q n m)
            (trans (cong (λ op → U.apply op n m) eq)
            (trans (U.stable c (U.env n m) U.seed h)
            (trans (cong (U.apply c n) (U.stable u (U.env n m) U.item U.item))
              (F.Template.law t (update u m) n)))))

      @0 mapped : Maybe (Entry g)
      mapped = do
        forward ← To.check
        Erased types ← same-type To.A.A To.B.A
        u ← candidate (operation q)
        step ← verify u
        h ← preserves p u
        Just (Map.mapped forward types (update u) (λ {m} → h m) step)

      @0 register : Maybe (Entry g)
      register = do
        out ← C.Automatic.output g q
        forward ← To.check
        back ← From.check
        Just (entry (Build.go out forward back))

    @0 discover : (g : NameIn defScope) → Maybe (Entry g)
    discover g = do
      q ← C.Automatic.infer g
      Other.mapped g q

    @0 only : (g : NameIn defScope) → Maybe (Entry g)
    only g = ifDec (decNamesIn g f) (λ where {{refl}} → Just local) Nothing

    module Scan (@0 lookup : (g : NameIn defScope) → Maybe (Entry g))
        (@0 initial : SR.Preserved P.empty A.A)
        (@0 element : (m : Term ε) → Maybe (A.E m)) where
      mutual
        @0 recover : (xs : Term ε) → Maybe (Result xs)
        recover (TApp (TApp (TDef g) n) xs) = do
          op ← lookup g
          acc ← recover n
          input ← recover xs
          Just (Entry.apply op acc input)
        recover t@(TDataCon _ us) = fields t us
        recover _ = Nothing

        @0 fields : ∀ {@0 r} (t : Term ε) → TermS ε r → Maybe (Result t)
        fields t TSNil = do
          Erased eq ← synEqTerm t P.empty
          Just (move (sym eq) (result zero [] (P.finite initial
            (P.stop (O.source initial) EvCDataCon)) refl))
        fields t (TSCons m (TSCons ms TSNil)) = do
          Erased eq ← synEqTerm t (P.pair m ms)
          h ← element m
          tail ← recover ms
          Just (move (sym eq) (prepend h tail))
        fields _ _ = Nothing
