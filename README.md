# Riesz equilibria of the regular cross-polytope

Place one unit source at each of the 2d signed coordinate vectors of Euclidean d-space. For every integer **d ≥ 2** and real **p > d − 2**, the sum of inverse p-th powers of the distances has exactly **3ᵈ − 2d** finite critical points away from the sources. Every one is nondegenerate.

| Support size | Critical points | Morse index |
| --- | --- | --- |
| 0 | The origin | 0 |
| 1 | None | — |
| k from 2 to d | One per signed support, 2ᵏ times the binomial coefficient (d choose k) | d − k + 1 |

A signed support is a choice of k coordinates and their signs. The common absolute value of the nonzero coordinates lies strictly between 0 and 1/k. For p > 0 a full-support critical point exists **if and only if** p > d − 2. The other support sizes below the threshold are outside the scope of this classification.

## Paper and proof

- [Revised paper](paper/cross-polytope.pdf) and [LaTeX source](paper/cross-polytope.tex)
- [Main theorem and threshold](lean/CrossPolytope.lean) in Lean 4
- [Potential and source exclusion](lean/CrossModel.lean), [signed supports](lean/CrossWords.lean), [counting](lean/CrossCount.lean) and [definition of the Morse index](lean/CrossSignature.lean)
- [Verification record](AUDIT.md)

The new argument establishes a strictly negative radial derivative at each positive root. This gives the radial sign in the Hessian calculation. The proof is independent of the line restriction theorems discussed in the paper.

For d = 3 there are one minimum, twelve points of index two and eight of index one. The [earlier paper](paper/octahedron.pdf) and [original theorem](lean/Octahedron.lean) are retained for comparison. The general proof reuses the scalar calculus of the first version.

## Reproduce

Use elan with the supplied toolchain and dependency lock. From the repository root run

```sh
cd lean
lake exe cache get
lake build
lake env lean CrossPolytope.lean
lake env lean Octahedron.lean
```

The last two commands print the axiom dependencies of the general results and the original theorem. To typeset the revised paper from the repository root run

```sh
cd paper
pdflatex -halt-on-error cross-polytope.tex
pdflatex -halt-on-error cross-polytope.tex
```
