{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.RawScopeCompleteness using (RawSignatureScoped)
open import Agda.Core.Metatheory.StructuralSignature using (scopedSigOf; scopedEqOf)
open import Agda.Core.Metatheory.RawSignatureExtension using (Prefix; Slot; New; embed; embed-lookup; module Extend)
import Agda.Core.Metatheory.RawScopedDependencyBridge as RSDB

module Agda.Core.Metatheory.GlobalBodies where

private
  @0 bind-right-inv : ∀ {A B C : Set} (m : Either A B) {f : B → Either A C} {c : C} →
    (m >>= f) ≡ Right c → Σ[ b ∈ B ] ((m ≡ Right b) × (f b ≡ Right c))
  bind-right-inv (Left _)  ()
  bind-right-inv (Right b) eq = b , (refl , eq)

  @0 right-inj : ∀ {A B : Set} {x y : B} → Right {a = A} x ≡ Right y → x ≡ y
  right-inj refl = refl

  opaque
    unfolding SC.Scoped.ScopeCheckThings
    @0 entry : ∀ (rs : RawSignature) (sc : RawSignatureScoped rs) (f : Slot (rawDefs rs)) →
      SC.Scoped.scopeCheckDefBody rs (rawDefBody (SC.lookupList (rawDefs rs) f)) ≡
      Right (getDefinition {{SC.buildGlobals rs}} (scopedSigOf sc) f)
    entry rs sc f =
      let eq = RSDB.ScopedBridge.scopeCheckSignature-defEntry rs (scopedSigOf sc) (scopedEqOf sc) f
          e = SC.lookupList (rawDefs rs) f
          _ , _ , rest = bind-right-inv (SC.Scoped.scopeCheckType rs (sing (Monoid.mempty iMonoidScope)) (rawDefType e)) eq
          _ , body , pair = bind-right-inv (SC.Scoped.scopeCheckDefBody rs (rawDefBody e)) rest
      in trans body (cong Right (cong snd (right-inj pair)))

    @0 entry-type : ∀ (rs : RawSignature) (sc : RawSignatureScoped rs) (f : Slot (rawDefs rs)) →
      SC.Scoped.scopeCheckType rs (sing (Monoid.mempty iMonoidScope)) (rawDefType (SC.lookupList (rawDefs rs) f)) ≡
      Right (fst (sigDefs {{SC.buildGlobals rs}} (scopedSigOf sc) f))
    entry-type rs sc f =
      let eq = RSDB.ScopedBridge.scopeCheckSignature-defEntry rs (scopedSigOf sc) (scopedEqOf sc) f
          e = SC.lookupList (rawDefs rs) f
          _ , form , rest = bind-right-inv (SC.Scoped.scopeCheckType rs (sing (Monoid.mempty iMonoidScope)) (rawDefType e)) eq
          _ , _ , pair = bind-right-inv (SC.Scoped.scopeCheckDefBody rs (rawDefBody e)) rest
      in trans form (cong Right (cong fst (right-inj pair)))

import Agda.Core.Metatheory.GlobalSubstitution as SubMap
import Agda.Core.Rules.Typing as Typing
import Agda.Core.Rules.Intrinsic as Intrinsic
import Agda.Core.Metatheory.IntrinsicSubstitution
import Agda.Core.Metatheory.IntrinsicUniverses as U
import Agda.Core.Metatheory.CheckerCoverage as Coverage
import Agda.Core.Metatheory.LevelDeclarationExtension as Level
import Agda.Core.Metatheory.GlobalMachine as Global
import Agda.Core.Metatheory.GlobalScopeTransport as Syntax
import Agda.Core.Metatheory.AllRawSyntax as All
import Agda.Core.Metatheory.ScopedSignatureExtension as Map
open import Agda.Core.Metatheory.RawScopeCompleteness using (RawDefEntryScoped; AllL; allCons; allNil)

module Grow {xs ys} (p : Prefix xs ys) (ds : List RawDataEntry) (rs : List RawRecEntry)
  (sc : RawSignatureScoped (MkRawSignature xs ds rs))
  (fresh : New (RawDefEntryScoped (MkRawSignature ys ds rs)) p) where
  private
    src = MkRawSignature xs ds rs
    dst = MkRawSignature ys ds rs
    @0 target : RawSignatureScoped dst
    target = Extend.signature p ds rs sc fresh
  module M = Global.Machine p ds rs (scopedSigOf sc) (scopedSigOf target)

  @0 Stable : RawSigDef → Set
  Stable b = ∀ {u v} → SC.Scoped.scopeCheckDefBody src b ≡ Right u →
    SC.Scoped.scopeCheckDefBody dst b ≡ Right v →
    M.result-term (defBody {{SC.buildGlobals src}} u) ≡ defBody {{SC.buildGlobals dst}} v

  opaque
    unfolding M.Bodies
    @0 derive : ((f : Slot xs) → Stable (rawDefBody (SC.lookupList xs f))) → M.Bodies
    derive h f = h f (entry src sc f)
      (trans (cong (λ e → SC.Scoped.scopeCheckDefBody dst (rawDefBody e)) (sym (embed-lookup p f)))
             (entry dst target (embed p f)))

  opaque
    unfolding M.result-term Map.term SC.Scoped.ScopeCheckThings
    @0 axiom : Stable RAxiomDef
    axiom refl refl = refl

    @0 level-zero : Stable (RFunctionDef RLZero)
    level-zero refl refl = refl

    @0 level-code : Stable (RFunctionDef RLevel)
    level-code refl refl = refl

    @0 literal : (l : Literal) → Stable (RFunctionDef (RLit l))
    literal l refl refl = refl

    @0 primitive-type : (t : PrimType) → Stable (RFunctionDef (RPrimTy t))
    primitive-type t refl refl = refl

    @0 function : ∀ {u} → Syntax.Simple u → Stable (RFunctionDef u)
    function {u} h eq eq′ with SC.Scoped.scopeCheckTerm src (sing (Monoid.mempty iMonoidScope)) u in run
    ... | Left _ = case eq of λ ()
    ... | Right v with eq
    ...   | refl = sym (cong (defBody {{SC.buildGlobals dst}}) (right-inj (trans (sym eq′)
      (cong (Functor.fmap iFunctorEither (FunctionDef {{SC.buildGlobals dst}}))
        (Syntax.Grow.tm p ds rs (sing (Monoid.mempty iMonoidScope)) h run)))))

  @0 Supported : RawSigDef → Set
  Supported RAxiomDef = ⊤
  Supported (RFunctionDef u) = Syntax.Simple u

  opaque
    unfolding ScopeThings SC.listToScope SC.lookupList
    private
      @0 at-slot : ∀ {zs} → AllL (λ e → Supported (rawDefBody e)) zs →
        (f : Slot zs) → Supported (rawDefBody (SC.lookupList zs f))
      at-slot (allCons h _) (⟨ _ ⟩ (Zero ⟨ IsZero _ ⟩)) = h
      at-slot (allCons _ hs) (⟨ y ⟩ (Suc i ⟨ IsSuc q ⟩)) = at-slot hs (⟨ y ⟩ (i ⟨ q ⟩))

      @0 from-syntax : (b : RawSigDef) → Supported b → Stable b
      from-syntax RAxiomDef _ = axiom
      from-syntax (RFunctionDef u) h = function h

    @0 from-source : AllL (λ e → Supported (rawDefBody e)) xs → M.Bodies
    from-source hs = derive λ f → from-syntax (rawDefBody (SC.lookupList xs f)) (at-slot hs f)

  private
    module E = Map p ds rs
    module S = SubMap p ds rs
    module T = Typing {{SC.buildGlobals dst}} {{scopedSigOf target}}

  @0 Declared : Slot xs → Set
  Declared f = Syntax.SimpleType (rawDefType (SC.lookupList xs f))

  @0 declared : (f : Slot xs) → Declared f
  declared f = All.type′ (rawDefType (SC.lookupList xs f))

  @0 bodies : (zs : List RawDefEntry) → AllL (λ e → Supported (rawDefBody e)) zs
  bodies [] = allNil
  bodies (MkRawDefEntry _ _ _ RAxiomDef ∷ zs) = allCons tt (bodies zs)
  bodies (MkRawDefEntry _ _ _ (RFunctionDef u) ∷ zs) = allCons (All.term u) (bodies zs)

  @0 stable : M.Bodies
  stable = from-source (bodies xs)

  @0 closed-type : (f : Slot xs) → Declared f →
    E.ty (fst (sigDefs {{SC.buildGlobals src}} (scopedSigOf sc) f)) ≡
      fst (sigDefs {{SC.buildGlobals dst}} (scopedSigOf target) (embed p f))
  closed-type f h =
    let r = sing (Monoid.mempty iMonoidScope)
        oldEq = Syntax.Grow.ty p ds rs r h (entry-type src sc f)
        new = trans (cong (λ e → SC.Scoped.scopeCheckType dst r (rawDefType e)) (sym (embed-lookup p f)))
                    (entry-type dst target (embed p f))
    in right-inj (trans (sym oldEq) new)

  opaque
    unfolding SubMap.images
    @0 lookup-type : ∀ {@0 α : Scope Name} (f : Slot xs) → Declared f →
      E.ty (getType {{SC.buildGlobals src}} {α = α} (scopedSigOf sc) f) ≡
      getType {{SC.buildGlobals dst}} (scopedSigOf target) (embed p f)
    lookup-type {α} f h =
      trans (S.commute-ty {β = α} SNil (fst (sigDefs {{SC.buildGlobals src}} (scopedSigOf sc) f)))
        (cong (substType {{SC.buildGlobals dst}} SNil) (closed-type f h))

  @0 reference : ∀ {@0 α : Scope Name} (Γ : Context {{SC.buildGlobals dst}} α)
    (f : Slot xs) → Declared f →
    T.TyTerm Γ (TDef (embed p f)) (E.ty (getType {{SC.buildGlobals src}} (scopedSigOf sc) f))
  reference Γ f h = subst0 (T.TyTerm Γ (TDef (embed p f))) (sym (lookup-type f h)) T.TyDef

  -- The level expression refers only to old declarations of raw Level.
  -- No target typing or formation premise enters the grammar.
  data LevelExpr {@0 α : Scope Name} : Term {{SC.buildGlobals src}} α → Set where
    zeroL : LevelExpr TLZero
    defL : (f : Slot xs) → Level.Declares {xs} f → LevelExpr (TDef f)
    sucL : ∀ {l} → LevelExpr l → LevelExpr (TLSuc l)
    maxL : ∀ {l k} → LevelExpr l → LevelExpr k → LevelExpr (TLMax l k)

  module Valid where
    private
      instance
        @0 ig : Globals
        ig = SC.buildGlobals dst
        @0 sg : Signature
        sg = scopedSigOf target
      open Intrinsic
      open U
      open Typing
      open Coverage using (attach)
      variable
        @0 α : Scope Name

    opaque
      unfolding Map.term
      @0 level-kind′ : (Γ : Context α) {l : Term {{SC.buildGlobals src}} α} →
        LevelExpr l → Kind Γ (STyp (E.term l))
      level-kind′ Γ zeroL = level-kind
      level-kind′ Γ (defL f h) =
        let d , n , cert = Level.Grow.reuse p ds rs sc fresh Γ f h
        in n , d , cert
      level-kind′ Γ (sucL {l} h) = next-kind {Γ = Γ} {s = STyp (E.term l)} (level-kind′ Γ h)
      level-kind′ Γ (maxL {l} {k} h j) = fun-kind {Γ = Γ} {s = STyp (E.term l)} {k = STyp (E.term k)} (level-kind′ Γ h) (level-kind′ Γ j)

      @0 universe-reference : (Γ : Context α) (f : Slot xs) → Declared f →
        {l : Term {{SC.buildGlobals src}} α} → LevelExpr l →
        getType {{SC.buildGlobals src}} (scopedSigOf sc) f ≡ sortType {{SC.buildGlobals src}} (STyp l) →
        Γ ⊢ⁱ TDef (embed p f) ∶ sortType (STyp (E.term l))
      universe-reference Γ f h {l} lv eq =
        let a = sortType (STyp (E.term l))
            move : getType sg (embed p f) ≡ a
            move = trans (sym (lookup-type f h)) (cong E.ty eq)
            wf = subst0 (λ b → Agda.Core.Metatheory.IntrinsicSubstitution.Formed Γ b) (sym move)
                   (sort-formed (level-kind′ Γ lv))
        in subst0 (λ b → Γ ⊢ⁱ TDef (embed p f) ∶ b) move (TyDef , attach TyDef wf 0 tt)
