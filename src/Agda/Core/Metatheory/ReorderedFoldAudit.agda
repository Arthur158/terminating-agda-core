{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Haskell.Prim.Maybe using (maybe)
open import Agda.Core.Raw
open import Agda.Core.Name
open import Agda.Core.Checkers.Converter using (synEqTerm)
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.AuditSupport using (fuel; extract)
open import Agda.Core.Rules.Typing
open import Agda.Core.Metatheory.ErasureCorrectness using (EvCDataCon; EvalC; EvalC-det)
open import Agda.Core.Metatheory.SpineReplay using (Same; compose; equal; backward)
import Agda.Core.Metatheory.CheckedReduction as SR
import Agda.Core.Metatheory.FoldUpdate as U
import Agda.Core.Metatheory.ListFoldPreservation as LF

module Agda.Core.Metatheory.ReorderedFoldAudit where

-- revAcc acc (b ∷ bs) = revAcc (b ∷ acc) bs
-- revAcc acc [] = acc
private
  set0 = RSTyp RLZero
  bits = REl set0 (RData 0 [] [])
  bit = REl set0 (RData 1 [] [])
  ty = REl set0 (RPi QOmega bits (REl set0 (RPi QOmega bits bits)))
  step = RApp (RApp (RDef 0) (RDataCon 0 0 (RVar 1 ∷ RVar 3 ∷ []))) (RVar 0)
  body = RCase 0 (RVar 0) (RBBranch 0 step ∷ RBBranch 1 (RVar 1) ∷ []) bits

raw : RawSignature
raw = MkRawSignature
    (MkRawDefEntry "revAcc" QOmega ty (RFunctionDef (RLam (RLam body))) ∷ [])
    (MkRawDataEntry "Bits" set0 [] []
       (MkRawConEntry "push" ((QOmega , bit) ∷ (QOmega , bits) ∷ []) [] ∷
        MkRawConEntry "end" [] [] ∷ []) ∷
     MkRawDataEntry "Bit" set0 [] []
       (MkRawConEntry "on" [] [] ∷ MkRawConEntry "off" [] [] ∷ []) ∷ []) []

private
  open SC.Scoped raw
  instance
    @0 ig : Globals
    ig = buildGlobals raw
  open module @0 G = Globals ig

opaque
  unfolding ScopeThings RScope ScopeCheckThings SC.listToRScope
  instance
    @0 sig : Signature
    sig = extract scopeCheckSignature tt

  @0 checked : WfFullSignature sig
  checked = snd (extract (checkRawSignature (fuel 24)) tt)

  @0 accepted : checkRawSignature (fuel 24) ≡ Right (sig , checked)
  accepted = refl

  @0 f : NameIn defScope
  f = ⟨ "revAcc" ⟩ (Zero ⟨ IsZero refl ⟩)
  @0 L B : NameData
  L = ⟨ "Bits" ⟩ (Zero ⟨ IsZero refl ⟩)
  B = ⟨ "Bit" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)
  @0 push end : NameDataCon L
  push = ⟨ "push" ⟩ (Zero ⟨ IsZeroR refl ⟩)
  end = ⟨ "end" ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)

module @0 C = LF.Checked raw {{sig}} (fuel 24) checked accepted f
  using (Scheme; module Scheme; module Automatic; module Run; call; module Synthesis; module Discover; read-cell; read-empty; cell-layout; empty-layout)
private
  @0 ε : Scope Name
  ε = mempty

opaque
  unfolding ScopeThings RScope ScopeCheckThings SC.listToRScope sig checked f L B push end
    extScope subExtScope G.AllNameCon extendSizeEnvR lookupSizeEnv rScopeVars

  @0 list digit : Type ε
  list = El levelSort (TData L TSNil TSNil)
  digit = El levelSort (TData B TSNil TSNil)

  @0 pair : ∀ {@0 α} → Term α → Term α → Term α
  pair m ms = TDataCon {d = L} push (TSCons m (TSCons ms TSNil))

module @0 Synth = C.Synthesis digit (λ m → CtxEmpty ⊢ m ∶ digit) (λ p → p) Nothing
module @0 Swapped = C.Discover list list L push end (Term U.γ) U.apply
module @0 WrongType = C.Discover digit list L end push (Term U.γ) U.apply

opaque
  unfolding ScopeThings RScope ScopeCheckThings SC.listToRScope sig checked f L B push end
    extScope subExtScope G.AllNameCon extendSizeEnvR lookupSizeEnv rScopeVars
    list digit
    U.Check.var U.Check.no-pars U.Check.check U.Check.fields
    U.Check.Evidence.compile pair
    C.read-cell C.read-empty C.cell-layout C.empty-layout

  @0 inferred : C.Automatic.Result
  inferred = extract (maybe (Left "reverse not synthesized") Right C.Automatic.infer) tt

  @0 shape : C.Scheme
  shape = C.Automatic.scheme inferred

  @0 demand : ∀ m → C.Scheme.E shape m ≡ (CtxEmpty ⊢ m ∶ digit)
  demand m = refl

  @0 advance : ∀ {n m} → SR.Preserved n list → CtxEmpty ⊢ m ∶ digit →
    SR.Preserved (pair m n) list
  advance = C.Scheme.advance shape

  -- Check both fields independently and recurse underneath push.
  @0 wrong-first : Synth.Update.compile list (pair U.seed U.seed) ≡ Nothing
  wrong-first = refl

  @0 wrong-second : Synth.Update.compile list (pair U.item U.item) ≡ Nothing
  wrong-second = refl

  @0 wrong-inner : Synth.Update.compile list (pair U.item (pair U.seed U.seed)) ≡ Nothing
  wrong-inner = refl

  @0 duplicate : ∀ {n m} → SR.Preserved n list → CtxEmpty ⊢ m ∶ digit →
    SR.Preserved (pair m (pair m n)) list
  duplicate = extract (maybe (Left "nested push") Right
    (Synth.Update.compile list (pair U.item (pair U.item U.seed)))) tt

  @0 exports : Σ[ d ∈ NameData ] (NameDataCon d × NameDataCon d)
  exports = C.Scheme.d shape , C.Scheme.nil shape , C.Scheme.cons shape

  @0 orientation : exports ≡ (L , end , push)
  orientation = refl

  @0 swapped : Swapped.search U.read ≡ Nothing
  swapped = refl

  @0 wrong-type : WrongType.search U.read ≡ Nothing
  wrong-type = refl

-- Keep the same scheme expression on both sides. Expanding the opaque
-- shape alias here forces a large comparison of the checked signature.
@0 detected : Maybe (C.Run.Push (C.Automatic.scheme inferred))
detected = C.Automatic.output inferred

opaque
  unfolding ScopeThings RScope ScopeCheckThings SC.listToRScope sig f L B push end
    extScope subExtScope G.AllNameCon shape pair list digit inferred
    U.Check.var U.Check.no-pars U.Check.check U.Check.fields
    U.Check.Evidence.compile C.cell-layout C.empty-layout C.read-cell C.read-empty
  @0 law : C.Run.Push (C.Automatic.scheme inferred)
  law = extract (maybe (Left "not a push fold") Right detected) tt

module @0 R = C.Run (C.Automatic.scheme inferred) using (Items; stop; cell; preserve; simulate; fold;
  Finite; module Finite; finite; Push; module Output; empty; heads)

module @0 O = R.Output law

-- Independent specification. Reverse by snoc, with no accumulator.
join : List Bool → List Bool → List Bool
join [] ys = ys
join (b ∷ bs) ys = b ∷ join bs ys

rev : List Bool → List Bool
rev [] = []
rev (b ∷ bs) = join (rev bs) (b ∷ [])

snoc : ∀ bs b ys → join bs (b ∷ ys) ≡ join (join bs (b ∷ [])) ys
snoc [] b ys = refl
snoc (a ∷ bs) b ys = cong (a ∷_) (snoc bs b ys)

len : List Bool → Nat
len [] = zero
len (_ ∷ bs) = suc (len bs)

opaque
  unfolding ScopeThings RScope ScopeCheckThings SC.listToRScope sig f L B push end
    extScope subExtScope G.AllNameCon shape pair list digit inferred
    U.Check.var U.Check.no-pars U.Check.check U.Check.fields
    U.Check.Evidence.compile C.cell-layout C.empty-layout
    C.read-cell C.read-empty

  @0 on off : NameDataCon B
  on = ⟨ "on" ⟩ (Zero ⟨ IsZeroR refl ⟩)
  off = ⟨ "off" ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)

  @0 encode-bit : Bool → Term ε
  encode-bit True = TDataCon {d = B} on TSNil
  encode-bit False = TDataCon {d = B} off TSNil

  @0 bit-ok : ∀ b → CtxEmpty ⊢ encode-bit b ∶ digit
  bit-ok True = TyDataCon {d = B} {c = on} {pars = TSNil} TyNil
  bit-ok False = TyDataCon {d = B} {c = off} {pars = TSNil} TyNil

  @0 encode : List Bool → Term ε
  encode [] = TDataCon {d = L} end TSNil
  encode (b ∷ bs) = pair (encode-bit b) (encode bs)

  @0 literal : ∀ bs → SR.Preserved (encode bs) list
  literal [] =
    let t = TyDataCon {d = L} {c = end} {pars = TSNil} TyNil
    in SR.certified (TyData {d = L} TyNil TyNil) t _ EvCDataCon t
  literal (b ∷ bs) = advance (literal bs) (bit-ok b)

  @0 spine : ∀ bs → R.Items (encode bs) (len bs)
  spine [] = R.stop (SR.Preserved.original (literal [])) EvCDataCon
  spine (b ∷ bs) = R.cell {m = encode-bit b} (SR.Preserved.original (literal (b ∷ bs)))
    EvCDataCon (bit-ok b) (spine bs)

  @0 model : ∀ bs ys → R.fold (spine bs) (encode ys) ≡ encode (join (rev bs) ys)
  model [] ys = refl
  model (b ∷ bs) ys = trans (model bs (b ∷ ys)) (cong encode (snoc (rev bs) b ys))

  @0 kept : ∀ bs ys → SR.Preserved (C.call (encode ys) (encode bs)) list
  kept bs ys = R.preserve (literal ys) (spine bs)

  @0 self : ∀ zs → EvalC (encode zs) (encode zs)
  self [] = EvCDataCon
  self (_ ∷ _) = EvCDataCon

  @0 exact : ∀ bs ys → EvalC (C.call (encode ys) (encode bs)) (encode (join (rev bs) ys))
  exact bs ys = backward (compose (R.simulate (spine bs) (encode ys)) (equal (model bs ys)))
    (self (join (rev bs) ys))

  @0 correct : ∀ bs ys → SR.Preserved.valueC (kept bs ys) ≡ encode (join (rev bs) ys)
  correct bs ys = EvalC-det (SR.Preserved.runs (kept bs ys)) (exact bs ys)

-- The outer call receives an application as its argument.
right-id : ∀ bs → join bs [] ≡ bs
right-id [] = refl
right-id (b ∷ bs) = cong (b ∷_) (right-id bs)

rev-snoc : ∀ bs b → rev (join bs (b ∷ [])) ≡ b ∷ rev bs
rev-snoc [] b = refl
rev-snoc (a ∷ bs) b = cong (λ zs → join zs (a ∷ [])) (rev-snoc bs b)

involution : ∀ bs → rev (rev bs) ≡ bs
involution [] = refl
involution (b ∷ bs) = trans (rev-snoc (rev bs) b) (cong (b ∷_) (involution bs))

@0 reverse-call : Term ε → Term ε
reverse-call = C.call (encode [])

opaque
  unfolding ScopeThings RScope ScopeCheckThings SC.listToRScope sig f L B push end
    extScope subExtScope G.AllNameCon shape pair list digit inferred
    U.Check.var U.Check.no-pars U.Check.check U.Check.fields
    U.Check.Evidence.compile C.cell-layout C.empty-layout
    C.read-cell C.read-empty encode spine encode-bit on off

  @0 replay : ∀ bs {t} → CtxEmpty ⊢ t ∶ list → EvalC t (encode bs) →
    R.Items t (len bs)
  replay [] p e = R.stop p e
  replay (b ∷ bs) p e = R.cell {m = encode-bit b} p e (bit-ok b) (spine bs)

  @0 replay-fold : ∀ bs {t} (p : CtxEmpty ⊢ t ∶ list) (e : EvalC t (encode bs)) →
    R.fold (replay bs p e) (encode []) ≡ encode (rev bs)
  replay-fold [] p e = refl
  replay-fold (b ∷ bs) p e =
    trans (model bs (b ∷ [])) (cong encode (trans (snoc (rev bs) b []) (right-id (rev (b ∷ bs)))))

  @0 inner : ∀ bs → EvalC (reverse-call (encode bs)) (encode (rev bs))
  inner bs = transport (λ zs → EvalC (reverse-call (encode bs)) (encode zs))
    (right-id (rev bs)) (exact bs [])

  @0 twice : ∀ bs → SR.Preserved (reverse-call (reverse-call (encode bs))) list
  twice bs = R.Finite.kept (O.iterations (R.finite (literal []) (spine [])) 2
    (R.finite (literal bs) (spine bs)))

  @0 round-trip : ∀ bs → SR.Preserved.valueC (twice bs) ≡ encode bs
  round-trip bs =
    let p = SR.Preserved.original (kept bs [])
        e = inner bs
        sim = R.simulate (replay (rev bs) p e) (encode [])
        eq = trans (replay-fold (rev bs) p e) (cong encode (involution bs))
    in EvalC-det (SR.Preserved.runs (twice bs))
         (backward (compose sim (equal eq)) (self bs))

  @0 initial : SR.Preserved R.empty (C.Scheme.A (C.Automatic.scheme inferred))
  initial = literal []

  @0 element : (m : Term ε) → Maybe (C.Scheme.E (C.Automatic.scheme inferred) m)
  element m with synEqTerm m (encode-bit True)
  ... | Just (Erased refl) = Just (bit-ok True)
  ... | Nothing = do
    Erased refl ← synEqTerm m (encode-bit False)
    Just (bit-ok False)

module @0 Scan = O.Search initial element

opaque
  unfolding ScopeThings RScope ScopeCheckThings SC.listToRScope sig f L B push end
    extScope subExtScope G.AllNameCon shape pair list digit inferred
    U.Check.var U.Check.no-pars U.Check.check U.Check.fields
    U.Check.Evidence.compile C.cell-layout C.empty-layout
    C.read-cell C.read-empty encode encode-bit on off element law

  -- Both the seed and the list compute. The inner tail is also a call.
  @0 nested : Term ε
  nested = C.call (reverse-call (encode (True ∷ False ∷ [])))
    (reverse-call (pair (encode-bit False) (reverse-call (encode (True ∷ [])))))

  @0 recovered : Scan.Result nested
  recovered = extract (maybe (Left "computed list not recognized") Right (Scan.recover nested)) tt

  @0 four : fst recovered ≡ 4
  four = refl

  @0 bad-head : Scan.recover (reverse-call (pair (encode []) (encode []))) ≡ Nothing
  bad-head = refl

  @0 bad-seed : Scan.recover (C.call (encode-bit False) (encode [])) ≡ Nothing
  bad-seed = refl

  @0 order : R.heads (R.Finite.items (snd recovered)) ≡
    (encode-bit False ∷ encode-bit True ∷ encode-bit False ∷ encode-bit True ∷ [])
  order = refl
