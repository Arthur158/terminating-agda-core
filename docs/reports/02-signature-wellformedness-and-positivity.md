# Report 02: Whole-Signature Well-Formedness, Universe Soundness, and Strict Positivity

## 1. Motivation & Comparison with MetaRocq

In MetaRocq (`PCUICTyping.wf_global_env` / `SafeChecker.typecheck_program`), a kernel must validate **every** declaration in the global environment, not merely function bodies. Previously, `agda-core` (`app/Main.hs`) only invoked `checkType CtxEmpty funBody defType` on function definitions and silently skipped:
1. Well-formedness of function and postulate **types** (`defType`).
2. Well-formedness of **datatype** parameter and index telescopes (`dataParTel`, `dataIxTel`).
3. Well-formedness of **data constructor** field telescopes (`conIndTel`), return index typing (`conIx`), **predicative universe bounds** (preventing Girard's paradox via `data Box : Set where mk : Set → Box`), and **strict positivity** (preventing Russell's paradox via `data Bad : Set where mk : (Bad → ⊥) → Bad`).
4. Well-formedness of **record** parameter and field telescopes and **predicative universe bounds** on record fields.

Iteration 3 closes this entire gap by formalizing all of these invariants directly in the Agda Core Trusted Theory Base (TTB), implementing derivation-producing checkers compiled via `agda2hs`, and wiring `Main.hs` to check every declaration in every module.

---

## 2. Formal Rules Added to the Trusted Theory Base

### 2.1 Strict Positivity Modulo Reduction (`src/Agda/Core/Rules/Positivity.agda`)

A naive syntactic positivity check is unsound in the presence of type-level definitions: an attacker can define `Neg A = A → ⊥` and declare `data Bad : Set where mk : Neg Bad → Bad`. Therefore, our positivity rules operate **modulo WHNF reduction** (`ReducesTo Γ u u'`):

- **`NoOcc d Γ u`** (non-occurrence of datatype `d` in `u` modulo reduction):
  - `NoOccRed : ReducesTo Γ u u' → NoOcc d Γ u' → NoOcc d Γ u` — unfolds `TDef`, `TLet`, `TAnn`, β-redexes, projections, and case splits before checking occurrence.
  - `NoOccDef : getBody sig f ≡ Nothing → NoOcc d Γ (TDef f)` — only opaque postulates (`AxiomDef`) may remain unreduced; transparent definitions must be unfolded.
  - `NoOccData : (d ≡ d' → ⊥) → NoOccTermS d Γ ps → NoOccTermS d Γ is → NoOcc d Γ (TData d' ps is)`.
  - `NoOccDataCon`, `NoOccRec`, `NoOccRecCon`, `NoOccApp`, `NoOccProj`, `NoOccPi`, `NoOccLam`, `NoOccCase`, `NoOccSort`, `NoOccVar`, `NoOccAnn`.
- **`SPType d Γ u`** (strict positivity of a constructor field type in `d`):
  - `SPNoOcc : NoOcc d Γ u → SPType d Γ u` — arbitrary types not mentioning `d`.
  - `SPRed : ReducesTo Γ u u' → SPType d Γ u' → SPType d Γ u` — unfolds aliases before checking positivity.
  - `SPData : NoOccTermS d Γ ps → NoOccTermS d Γ is → SPType d Γ (TData d ps is)` — direct recursive occurrence with `d`-free parameters and indices.
  - `SPPi : NoOcc d Γ (unType a) → SPType d (Γ , x ∶ a) (unType b) → SPType d Γ (TPi x a b)` — permits branching/W-type recursion (`(Nat → Tree) → Tree`) while forbidding any occurrence of `d` in contravariant domains (`(Bad → ⊥) → Bad`).
- **`SPTelescope d Γ Δ`**: lifts `SPType` across all fields of a constructor telescope `conIndTel`.

### 2.2 Whole-Signature Well-Formedness (`src/Agda/Core/Rules/WellFormed.agda`)

- **`SortLeq`** (`k ≤ˢ l`):
  ```agda
  data SortLeq {@0 α} : @0 Sort α → @0 Sort α → Set where
    SLeq : {m n : Nat} → @0 (m <= n) ≡ True → SortLeq (STyp m) (STyp n)
  ```
  Isolated as its own judgment so universe polymorphism (Iteration 6) can generalize it to level-expression inequalities without changing any downstream well-formedness rules.
- **`WfType Γ a`** := `Γ ⊢ unType a ∶ sortType (typeSort a)`.
- **`WfContext Γ`**: validates `CtxEmpty`, `CtxExtend`, and `CtxLet` (requiring both type well-formedness and `Γ ⊢ u ∶ a` for let-bindings).
- **`WfTelescope Γ Δ`** and **`WfTelescopeBounded Γ k Δ`**:
  - `WfTelescope` checks each entry `x ∶ a` has `WfType Γ a` and recurses in `Γ , x ∶ a`.
  - `WfTelescopeBounded` additionally enforces **`typeSort a ≤ˢ k`** at every entry (weakening `k` as binders are pushed), guaranteeing predicativity for both datatype constructors and record fields while allowing parameters (checked with unbounded `WfTelescope`) to live in arbitrarily higher universes (e.g., `A : Set₁` in `data _≡₁_ {A : Set₁} (x : A) : A → Set₂`).
- **`WfDatatype d`**: checks `WfTelescope CtxEmpty (dataParTel dt)` and `WfTelescope Γpars (dataIxTel dt)`.
- **`WfDataConstructor c`**: under `Γpars = addContextTel CtxEmpty (dataParTel dt)` and `Γcon = addContextTel Γpars (conIndTel con)`:
  1. `WfTelescopeBounded Γpars (dataSort dt) (conIndTel con)` (field well-formedness + universe soundness),
  2. `SPTelescope d Γpars (conIndTel con)` (strict positivity modulo reduction),
  3. `Γcon ⊢ˢ conIx con ∶ weakenTel (subExtScope rFields subRefl) (dataIxTel dt)` (return indices well-typed).
- **`WfRecord rn`**: checks `WfTelescope CtxEmpty (recParTel rt)` and `WfTelescopeBounded Γpars (recSort rt) (recConArgTel rt)`.
- **`WfDef f`**:
  - `MkWfFunDef`: checks `WfType CtxEmpty ty` **and** `CtxEmpty ⊢ body ∶ ty`.
  - `MkWfAxiomDef`: checks `WfType CtxEmpty ty`.

---

## 3. Checkers & Pipeline Integration

- **`src/Agda/Core/Checkers/Positivity.agda`**: derivation-producing `checkNoOcc`, `checkSPType`, `checkSPTelescope` (with `Fuel`).
- **`src/Agda/Core/Checkers/WellFormed.agda`**: derivation-producing `checkSortLeq`, `checkWfType`, `checkWfContext`, `checkWfTelescope`, `checkWfTelescopeBounded`, `checkWfDatatype`, `checkWfDataConstructor`, `checkWfRecord`, `checkWfDef`.
- **`app/Main.hs`**: tagged every compiled declaration with `DeclTarget` (`DeclDef`, `DeclData`, `DeclDataCon`, `DeclRec`, `DeclAux`) and updated `agdaCorePostModule` to run the corresponding Agda-verified checker on **every** datatype, constructor, record, function, and axiom in the module.

---

## 4. Verification Results

1. **Formal Agda Proof Suite (`src/Agda/Core/TestWellFormed.agda`)**:
   - `proofNode`: branching W-like constructor `node : (Bool → Tree) → Tree` → **`Right _`** (accepted).
   - `proofBadPos`: direct negative occurrence `mkBad : (BadPos → Bool) → BadPos` → **`Left "negative or disallowed occurrence..."`** (rejected).
   - `proofBadAli`: hidden negative occurrence through transparent alias `Neg A = A → Bool; mkAli : Neg BadAli → BadAli` → **`Left "negative or disallowed occurrence..."`** (rejected).
   - `proofBadUni`: predicativity violation `mkBox : Set → BadUni` (`STyp 1 ≤ STyp 0`) → **`Left "universe level too large..."`** (rejected).
   - `proofGoodRec` / `proofBadRec`: `GoodRec` accepted (`Right _`), `BadRec` with `Set` field in `Set₀` rejected (`Left "universe level too large..."`).
   - `proofNeg`: function `Neg` passes full `checkWfDef` (both type and body).
2. **End-to-End Haskell Backend**:
   - All 28 library modules generated via `agda2hs` and compiled with `cabal build`.
   - Every datatype, constructor (including `Vector`, `Σ`, `Either`, `_≡_`, `_≡₁_`, `List`), record (`Pair`, `Pair₁`, `Σ`, `EmptyRecord`, `ContainerRecord`, `DeciderContainer`), function type, and function body across all 12 active `test/*.agda` modules passes 100%.
