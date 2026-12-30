# Any Sufficiently Complete Harness Is Necessarily Isomorphic to a Software Lisp Machine

**Ryan Kung** · lispmachinelab · [ryan@lispm.ai](mailto:ryan@lispm.ai)

[Read the preprint](paper/main.pdf) · [LaTeX](paper/main.tex) · [Main theorem](HarnessLisp/UniversalIso.lean#L94) · [Lean checks](ConjugacyCheck.lean) · [Proof guide](CONJUGACY.md)

A harness returns a program. Its caller stores it, reads it back, and runs it on itself. What must a translation preserve for all three uses to agree?

This repository proves a classification theorem in Lean 4. Under a precise completeness condition on a single deterministic, stateful runtime, **one bijection translates programs, arguments and returned values together**. A second bijection translates snapshots and preserves the initial state.

$$
R_H(s,p,x,y,t) \iff R_K(g(s),f(p),f(x),f(y),g(t)).
$$

Here $p$ runs on $x$ in snapshot $s$, returns $y$, and leaves snapshot $t$. A missing result represents failure or divergence. The equivalence holds for every call, including when the output becomes the next program. No quotient or distinguished instruction names are needed.

## The theorem

The [reference machine](HarnessLisp/RichTree.lean) $T$ has tree-encoded programs, dynamic application, branching and a mutable image. It can execute [compiled lexical closures](HarnessLisp/RichLambda.lean). The main result is an equivalence.

```lean
theorem characterization : Complete M ↔ Nonempty (Iso M T) :=
  ⟨necessity, fun ⟨f⟩ => invariant f reference⟩
```

The proof [first checks the representative](HarnessLisp/UniversalIso.lean#L67) and [classifies any pair of complete machines](HarnessLisp/Conjugacy.lean). In witnessing coordinates, both directions of the value permutation are total data computations and the state coordinates stay fixed. There can be many isomorphisms. In fact [an automorphism can move every value while fixing every snapshot](HarnessLisp/UniversalSymmetry.lean#L17).

### What “sufficiently complete” means

A [harness](HarnessLisp/Unmarked.lean) has two sorts, values and snapshots. Choose a bijection from each onto all finite binary trees, sending the initial snapshot to the empty tree. The [definition](HarnessLisp/UniversalHarness.lean) asks for some such numberings satisfying three conditions.

1. **Effective evaluation.** A single first-order recursive tree circuit describes the entire call relation.
2. **Coverage.** For every circuit and fixed parameter, a program realizes its exact partial transformation of argument and state. It must work on every snapshot and agree on the absence of results.
3. **Internal specialization.** A program run from the initial state can bind a parameter to any program. The resulting code must work on every snapshot.

An [equivalent formulation](HarnessLisp/UniformHarness.lean) uses a total generator of specialized code and designates no program inside the harness. Both definitions use the [same mathematical benchmark](HarnessLisp/Flow.lean). Neither imports the reference instruction table or its evaluator. The theorem assumes that suitable numberings exist and supplies no procedure for discovering them in an arbitrary runtime.

### Two ways to test the boundary

* [The synchronous product](HarnessLisp/Product.lean) of two reference machines can reflect, extend its image, compose programs and isolate any state–argument pair by a success test. It cannot implement a test that fails on exactly one argument at a fixed state. Its success sets are rectangles. The obstruction survives every renumbering.
* [Coverage allows overwriting any modeled snapshot](HarnessLisp/State.lean). A protected bit that can take both values and is invariant under all calls would violate coverage. Host permissions, isolation, filesystem design and implementation cost are outside the classification.

The preprint relates this result to the classical isomorphism theorems for acceptable numberings and stateless universal functions. The extra requirement here is to leave each serialized snapshot fixed while moving every value position together.

## Reproduce the proofs

Install [Elan](https://github.com/leanprover/elan) with its executables on your path, Make, and Python 3.9 or later. The repository pins Lean 4.24.0 and imports only its standard library. The first invocation may download the toolchain.

```sh
make check
```

This builds the library, runs the [executable example](Demo.lean), checks [the theorem signatures](ConjugacyCheck.lean), and compares the axiom reports for 150 public theorems against the allowlist `propext`, `Classical.choice`, `Quot.sound`. The script also checks the imports of the two definitions. See `verification.log` for individual reports.

To inspect the statements directly without the Python audit, run

```sh
lake build
lake env lean ConjugacyCheck.lean
```

Run `make demo` for just the small example. It stores the right projection, fetches it, and invokes it on a pair. The bounded interpreter can establish a successful run. A timeout alone cannot establish divergence.

## Follow the construction

| Paper | Formalization |
| --- | --- |
| §§2–3 · Interface and reference | [Isomorphism](HarnessLisp/Isomorphism.lean), [tree evaluator](HarnessLisp/RichTree.lean), [runner](HarnessLisp/RichRunner.lean) |
| §4 · Exact translations | [Compilation](HarnessLisp/FlowCompile.lean), [evaluation](HarnessLisp/FlowEval.lean), [commit](HarnessLisp/DataField.lean) |
| §5 · Uniform specialization | [Internal binder](HarnessLisp/DataInternal.lean), [equivalence](HarnessLisp/UniversalIso.lean#L44) |
| §6 · Recoverable parameters | [Fresh representatives](HarnessLisp/DataFresh.lean), [padding](HarnessLisp/DataPad.lean) |
| §7 · Matching | [Alternating paths](HarnessLisp/DataRoute.lean), [totality](HarnessLisp/DataTotal.lean) |
| §8 · Simultaneous conjugacy | [Interpreters](HarnessLisp/DataWrap.lean), [matching calls](HarnessLisp/DataIso.lean), [transport](HarnessLisp/DataModel.lean) |
| §9 · Scope | [Product obstruction](HarnessLisp/Product.lean), [state invariants](HarnessLisp/State.lean), [redundant encodings](HarnessLisp/UniversalRedundancy.lean) |

## Build and cite the paper

The [preprint](paper/main.pdf) uses George Kour's [arxiv.sty](https://github.com/kourgeorge/arxiv-style) community template. The [local copy](paper/arxiv.sty) includes its MIT license.

To rebuild the PDF, use a TeX Live installation with pdfLaTeX, BibTeX and latexmk. On Ubuntu the packages used in [CI](.github/workflows/check.yml) are `latexmk texlive-latex-extra texlive-fonts-recommended texlive-pictures tex-gyre lmodern`.

```sh
make paper
```

Run `make arxiv` to build `harness-conjugacy-arxiv.zip` for source submission. It contains the TeX sources, the style file and the compiled bibliography (`main.bbl`). To preview the submission, unpack it into an empty directory and run pdfLaTeX on `main.tex` until references stabilize.

`make all` runs both checks and typesetting. See [CITATION.cff](CITATION.cff) for citation metadata.

```bibtex
@unpublished{kung2026harness,
  author = {Kung, Ryan},
  institution = {lispmachinelab},
  title  = {Any Sufficiently Complete {Harness} Is Necessarily
            Isomorphic to a Software {Lisp} Machine},
  year   = {2026},
  note   = {lispmachinelab preprint with Lean 4 formalization}
}
```

[MIT license](LICENSE) · Copyright 2026 Ryan Kung
