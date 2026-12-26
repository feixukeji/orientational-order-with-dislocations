# Lean 4 proof of Theorem 1

This directory contains a complete formal proof of Theorem 1 of the paper, *Long-range orientational order in a two-dimensional crystal with dislocations* ([main.pdf](../main.pdf)), in Lean 4.34.1 with Mathlib. The theorem has no hypotheses beyond those in the paper. Theorems 4–7 of the paper are not formalized.

## Where to start

- [`Orientation/Statement.lean`](Orientation/Statement.lean) defines the model and states the theorem as the proposition `Theorem1`. It uses only notions from Mathlib, so this file is enough to check what is proved.
- [`Orientation/Main.lean`](Orientation/Main.lean) proves `theorem main : Theorem1`.
- [`Audit.lean`](Audit.lean) prints the axioms of the main results and of the intermediate ones. Its output is in [`axioms.txt`](axioms.txt). All of them depend only on `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`, no added axiom and no `native_decide`.

## The statement

Vertices are pairs of integers. `lat` gives their positions in the plane, and lengths use the Euclidean scalar product `dot`, `sq`. A configuration `State` consists of the displacement at each vertex in lattice coordinates and the slip on each edge.

| Paper | Lean |
| --- | --- |
| Distortion B, extension PB, Burgers vector q, dual difference C\*h | `B`, `P`, `q`, `dual` |
| Core energy w, infinite values allowed | `Core`, `admissibleCore` |
| Energy (1.1), partition function, free energy per site | `energy`, `Z`, `freeEnergy` |
| Gibbs expectation in a finite region | `gibbs` |
| (1.2), local rotation and sixfold cosines | `EdgeBound`, `OrientationBound` |
| (1.3), structure factor | `ChargeBound`, `SpectrumBound` |
| (1.4), response at zero strain | `Response` |
| (1.5), positional correlations | `PositionBound`, with `clearance` for the distance condition |
| Gibbs states in infinite volume | `DLR` |
| Translation-invariant state, its bounds, and its rotations | `InfiniteState`, `InfiniteSpectrum`, `shift`, `rotate` |

All slips are summed and each displacement is integrated over one cell. This is the second description of the Gibbs measure after (1.1). `Normalized` states that the partition function is positive and that all moments of the slips are finite, for every strain. The constants `C₀`, `C`, `c` and the prefactor `K` are chosen before `w₀`, `w`, `β` and the region.

## Main steps

| Paper | Lean | File |
| --- | --- | --- |
| Proposition 2 | `joint_characteristic` | `Joint/Results` |
| Lemma 3 | `gram_bound`, with the tests of `Joint.simultaneous` | `Gram`, `Joint/Tests` |
| Separation and counting, Section 3 | `separation`, `good_count` | `Joint/Separation`, `Joint/Selection` |
| Lattice Korn estimate and decomposition, Section 6.1 | `korn`, `split_test` | `Korn`, `Split` |
| All finite-volume bounds | `finite_volume` | `Joint/Results` |
| Second derivative of the free energy (7.2) | `hessian` | `Response` |
| Positional lower and upper bounds, Section 8 | `position_lower`, `position_upper` | `Position`, `PositionUpper` |
| Infinite-volume state, Section 6.2 | `infinite_of_finite` | `Infinite` |
| Theorem 1 | `main` | `Main` |

Some definitions such as `Concentration` or `FiniteBounds` name a proposition that is used as a hypothesis in an intermediate theorem. They are proved in `Joint/Results.lean`, and `main` does not depend on any of them as an assumption. Section 14 of the paper describes where the formal proof differs from the written one.

## Build

With [elan](https://github.com/leanprover/elan) installed and network access for the Mathlib cache:

```sh
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
```

With the prebuilt Mathlib cache the 106 modules compile in about seven minutes with three single-threaded Lean processes.

## License

[Apache License 2.0](../LICENSE).
