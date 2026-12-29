# Verification record

## Scope

`Cross.classification` in [CrossPolytope.lean](lean/CrossPolytope.lean) has two hypotheses, namely `2 ≤ d` for a natural number and `(d : ℝ) - 2 < p` for a real number. It proves the set description in both directions, uniqueness on each ray, the signed permutation orbits, the orbit and total counts, nondegeneracy and the Morse indices.

The following links identify how the analytic statement is encoded.

- [CrossModel](lean/CrossModel.lean) defines `Point d`'s distance by the square root of the sum of squared coordinate differences. The potential is summed over all signed coordinate vectors. Both vertices on each axis are excluded. The critical set requires a zero Fréchet derivative of this potential.
- [CrossField](lean/CrossField.lean) and `Cross.gradient` identify the derivative by the Euclidean dot product. The topology of the finite product gives the usual notion of differentiability. [CrossHessian](lean/CrossHessian.lean) defines the Hessian as the Fréchet derivative of the gradient.
- [CrossClass](lean/CrossClass.lean) bounds the common coordinate amplitude for each admissible support size. [CrossCount](lean/CrossCount.lean) uses finite sets, summing over subsets of a given size and removing exactly the words of weight one.
- [CrossSignature](lean/CrossSignature.lean) defines `Morse p x m` by differentiability of the gradient, injectivity of the Hessian and the maximum dimension of a subspace on which the Hessian is negative definite. Both attainment and the upper bound are proved. The computation in [CrossMorse](lean/CrossMorse.lean) uses invariant subspaces.
- `Cross.sharp` treats existence of a full-support point for positive powers. It does not classify the remaining supports below the threshold.

## Toolchain and clean build

Lean 4.19.0 (6caaee842e94) and mathlib v4.19.0 (`c44e0c8ee63ca166450922a373c7409c5d26b00b`) were used. The pinned revisions of all transitive dependencies agree with the dependency checkouts.

All 29 source modules were copied to a fresh directory containing no project object files. The additional Lean search path contained this directory and precompiled dependency libraries only. The compiler was invoked directly in the order below. The Lake configuration was parsed separately. The README gives commands for a fresh checkout.

```sh
for m in Calculus Polynomial Ratio Shape Radial Secant Field Layers Counting Orbits Model Octahedron \
         CrossShape CrossRadial CrossSlope CrossThreshold CrossField CrossModel CrossLayers CrossClass CrossWords \
         CrossCount CrossOrbit CrossHessian CrossSpaces CrossEigen CrossSignature CrossMorse CrossPolytope
do
  lean -j2 -o "$m.olean" "$m.lean" || exit 1
done
```

The source modules of the first version are unchanged. Both the original three-dimensional theorem and the new derivation for dimension three were checked. The project uses no new axioms, proof placeholders or native decision procedure.

## Compiler output

```text
'Octa.classification' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cross.classification' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cross.sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cross.hessian_at_threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cross.zero_power' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cross.gradient' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cross.octahedron' depends on axioms: [propext, Classical.choice, Quot.sound]
```
