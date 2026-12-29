# Critical points of the octahedral Riesz potential

For six equal sources at the signed coordinate vectors in three dimensions, every real exponent **p > 1** gives exactly **21** finite critical points away from the sources.

| Representative | Orbit size | Position |
| --- | ---: | --- |
| (0, 0, 0) | 1 | Center |
| (a, a, 0) | 12 | 0 < a < 1/2 |
| (d, d, d) | 8 | 0 < d < 1/3 |

The group consists of all signed coordinate permutations. The two positive coordinates are characterized by unique scalar roots in the [paper](paper/octahedron.pdf). The [LaTeX source](paper/octahedron.tex) is self-contained.

## Formal theorem

[Octa.classification](lean/Octahedron.lean) proves the set equality, both radial uniqueness statements, both noncentral orbit sizes and the total cardinality. [Model.lean](lean/Model.lean) defines the original potential as a sum of inverse powers of Euclidean distances, excludes the six sources and requires a zero Fréchet derivative. The proof uses a polynomial identity and real-variable calculus. The supplementary discussion of line bounds in the paper is independent of the formal proof.

## Reproduction

Use Lean 4.19.0 with Lake and the pinned mathlib revision in `lean/lake-manifest.json`. With elan available, run from the repository root

```sh
cd lean
lake exe cache get
lake build
lake env lean Octahedron.lean
```

The final command prints the axiom dependencies. See [the audit](AUDIT.md) for the clean check and the module order. To build the paper, run the following from the repository root

```sh
cd paper
pdflatex -halt-on-error octahedron.tex
pdflatex -halt-on-error octahedron.tex
```
