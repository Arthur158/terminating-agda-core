# Papers

Both manuscripts describe the revisions cited in the texts. See the [proof status](../docs/metatheory-status.md) for subsequent results.

## [Agda Core — A mechanized kernel and compiler](Agda-Core-Monograph.pdf)

The 58-page monograph introduces the core calculus and follows programs through typing, termination checking, reflection and compilation. [LaTeX sources](monograph/)

## [Beyond Natural Ranks](Beyond-Natural-Ranks.pdf)

This 23-page paper develops constructive size-change termination for infinitely branching examples. The [Agda supplement](termination/BranchingGraph.agda) connects the branching example to the graph argument. [LaTeX source](termination/paper.tex)

## Reproducing the manuscripts

Run the following from the repository root with XeLaTeX, Libertinus Serif, Sans and Math, and DejaVu Sans Mono installed. Each build writes a PDF next to its source.

```sh
(cd papers/monograph && xelatex book.tex && xelatex book.tex)
(cd papers/termination && xelatex paper.tex && xelatex paper.tex)
```

With the [project dependencies](../README.md#manual-build-instructions) installed, check the supplement from the same directory.

```sh
scripts/agda-limited -i src -i papers/termination papers/termination/BranchingGraph.agda
```
