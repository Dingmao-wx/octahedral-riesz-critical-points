# Verification record

The main result is `Octa.classification`. Its only input assumptions are a real number `p` and a proof of `1 < p`. The underlying point type is `Fin 3 → ℝ`. Each distance in `Octa.riesz` is the square root of the sum of the three squared coordinate differences. The finite-dimensional product norm on the function type induces the usual notion of Fréchet differentiability.

## Toolchain

- Lean 4.19.0, commit 6caaee842e94
- mathlib v4.19.0, revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`
- The manifest pins the transitive packages. Their revisions were checked against the dependency checkouts.

## Clean check

The project sources were copied into a fresh directory without project object files. The Lean compiler was run directly in the following order with two threads, using only that directory and the precompiled dependency libraries on the additional Lean search path. This is a source rebuild of the project with existing mathlib binaries. The Lake configuration was parsed separately. The procedure in the README is for a new checkout.

```sh
for m in Calculus Polynomial Ratio Shape Radial Secant Field Layers Counting Orbits Model Octahedron
do
  lean -j2 -o "$m.olean" "$m.lean" || exit 1
done
```

The final file contains `#print axioms Octa.classification`. The compiler reported

```text
'Octa.classification' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The project has no admitted proof, new axiom or native decision procedure. The two finite counts use kernel reduction over the 27 signed coordinate patterns.
