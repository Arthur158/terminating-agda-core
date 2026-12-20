Something is slowly growing here. It is still fragile so better not disturb it, but you may take a look if you'd like.

<img src="logo.svg" alt="logo" width="650"/>


**What is this?** Agda Core is, as its name suggests, intended to be a core language for Agda.

**Why make a core language for Agda?** Because people whose opinion I value were asking for it. Also, implementing a new language from scratch is fun, so there's that.

**How is it implemented?** Agda Core is implemented in Agda, naturally. It consists of a well-scoped syntax, an environment-based evaluator, a formal definition of the typing and conversion rules, and a derivation-producing type checker.

**What can I use it for?** First of all, you can appreciate the beauty of the typing rules. Secondly, we plan to link Agda Core to the main Agda system as a backend, so you can double-check its results. Finally, this project is also intended to serve as a demonstration of how to implement a correct-by-construction type checker for dependent types.


## Papers

- [Agda Core — A mechanized kernel and compiler](papers/Agda-Core-Monograph.pdf) (58 pages)
- [Beyond Natural Ranks — Constructive size-change termination in Agda Core](papers/Beyond-Natural-Ranks.pdf) (23 pages)

[Sources, Agda supplement and build instructions](papers/)

## Current Status

Agda Core is an independently verifiable dependently typed kernel, optimizing compiler (`Core → λ□ → Haskell`), mechanized metatheory, and Agda-native reflection framework (**MetaAgda**):

- **Three-Tier Verification Kernel**: Intrinsically scoped Agda kernel (`agda2hs`-extracted, 43 Haskell library modules including verified `RuntimeIR.hs` & `CoreHaskell.hs`) + independent Haskell derivation verifier (`app/Agda/Core/Verify.hs`) + zero-trust native Agda certificate emission (`--emit-agda-cert`).
- **Full Language Coverage**: Type-directed conversion with η-equality for functions and records, indexed datatypes & proof-relevant unification, universe polymorphism (`Level` + Max-Plus `Sort` algebra), rank-indexed mutual & nested strictly-positive datatypes (`SPDataNested`/`SPRecNested`), Size-Change Principle termination & guarded corecursion, `Prop` proof irrelevance, Two-Level Type Theory (`SSet`), `@0` QTT runtime erasure, and native `Nat`/`Char`/`String`/`Float` literal case trees.
- **Optimizing compiler (`--emit-haskell`)**. The executable erases checked definitions, optimizes the erased program and lowers it to Core-Haskell. Five concrete programs have unconditional evaluation proofs through this path.
- **Proof status**. In Agda, [compileFull](src/Agda/Core/Metatheory/TotalCompiler.agda) preserves Core observations through Core-Haskell for every accepted signature. It retains all arguments and fields. The optimizing CLI still needs separate erasure evidence. [Proof status and audit](docs/metatheory-status.md) explain the checked subject reduction path and the repair of the Boolean index cast and the remaining open problems.
- **Documentation**:
  - [Metatheory & Assumption Status](docs/metatheory-status.md)
  - [Checking transformed definitions with MetaAgda](docs/checked-reflection.md)
  - [External Corpus Compatibility Matrix, Differential Testing & Benchmarks](docs/compatibility-matrix.md)
  - [Technical Reports (01–20)](docs/reports/README.md)

## Quick Build & Test (Nix Flake)

```bash
nix develop --command bash -c '
  unset GHCRTS
  make clean-lib && make lib
  cabal build --constraint="Agda -debug" all
  cabal test --constraint="Agda -debug"
'
```

## Manual Build instructions

### 1. Determine your `$AGDA_DIR` directory

Run the following command and note the output location:

```bash
AGDA_DIR=$(agda --print-agda-app-dir)
```


### 2. Install and register required libraries
#### Install agda2hs

agda2hs is available on Hackage:
```bash
cabal install agda2hs
agda2hs locate >> "$AGDA_DIR/libraries"
```

This registers the agda2hs library with Agda.

#### Install scope

Choose any directory where you want to clone repositories, then run:

```bash
git clone https://github.com/jespercockx/scope.git
cd scope
realpath scope.agda-lib >> "$AGDA_DIR/libraries"
```

This registers the scope library with Agda.

### 3. Build agda-core

Clone this repository (if you haven’t already), then in the repository root run:

```bash
make
cabal build
```

### 4. Typecheck Agda files using agda-core

Invoke the custom Agda backend like this:
```bash
cabal run exe:agda-core -- FILE.agda
```
Replace `FILE.agda` with the file you want to typecheck.
