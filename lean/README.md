# Lean 4 proofs of Theorems 1 and 4–7

This directory contains formal proofs of all five theorems in [*Long-range orientational order in a two-dimensional crystal with dislocations*](../main.pdf). The project uses Lean 4.34.1 and the Mathlib revision recorded in [`lakefile.toml`](lakefile.toml).

## Where to start

- [`Orientation/Statement.lean`](Orientation/Statement.lean) defines the triangular model and `Theorem1`.
- [`Orientation/StatementExtensions.lean`](Orientation/StatementExtensions.lean) defines the conclusions and states `Theorem4` through `Theorem7`. Its model files are [`General/Model.lean`](Orientation/General/Model.lean) and [`General/Energy.lean`](Orientation/General/Energy.lean).
- [Coverage by theorem and assertion](COVERAGE.md) gives the hypotheses, the normalizations and links to the proofs.
- [`Audit.lean`](Audit.lean) checks the types of the five results and runs the [declaration audit](CheckAxioms.lean). The complete output is in [`axioms.txt`](axioms.txt).

| Paper | Declaration in `Orientation` | Proof |
| --- | --- | --- |
| Theorem 1 | `main : Theorem1` | [Main](Orientation/Main.lean) |
| Theorem 4 | `theorem4 : Theorem4` | [Square/Main](Orientation/Square/Main.lean) |
| Theorem 5 | `theorem5 : Theorem5` | [General/Main](Orientation/General/Main.lean) |
| Theorem 6 | `theorem6 : Theorem6` | [Free/Main](Orientation/Free/Main.lean) |
| Theorem 7 | `theorem7 : Theorem7` | [Periodic/Main](Orientation/Periodic/Main.lean) |

## Theorem 1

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

### Main steps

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

## Theorems 4–7

The common definitions are in `Orientation.Ext`. `Domain` specifies the boundary condition. `Law` gives the elastic energy. Bond indices use the actual tail and a direction. `circuit` uses the two triangles of the first subdivision and, on squares, the two triangles of the other subdivision. Each diagonal has its own slip.

`LowTemperature` chooses the constants and the position prefactor before the core lower bound, core energy, inverse temperature and volume. `Finite` combines normalization, distortion, orientation, charge, spectrum and position. `Response` gives the zero-strain second derivative estimate. `FixedExterior` also constructs one state satisfying all infinite-volume conclusions. The square spectrum uses one matrix for the four triangular charges and the square circulation, with two polarizations per charge.

For Theorems 6 and 7, `Grid` records the box size and boundary condition. The common comparison in [`General/Box/Integral.lean`](Orientation/General/Box/Integral.lean) is on the actual Gibbs measure. [`General/Box/Uniform.lean`](Orientation/General/Box/Uniform.lean) chooses constants for both boundaries. The position prefactors in these two theorems are independent of the clearance parameter.

Both boxes pin the origin. Write $\theta=\langle B,R\rangle/\lVert R\rVert^2$, where $R_e=Ja_e$. The Lean statements use the cell integrals described in Sections 11 and 12. `window` selects $0\le\theta<1$ for free boundaries and one primitive skew period for periodic boundaries. `distortion` subtracts $\theta R$. For the free box, `jacobian` includes the norm of the gradient of $\theta$ in the unpinned physical coordinates. For the torus, `position` uses the separation on the cover in the rotation correction. [`Periodic.path_phase`](Orientation/Periodic/Position.lean) identifies this expression with the path character.

## Build

With [elan](https://github.com/leanprover/elan) installed and network access for the Mathlib cache:

```sh
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
```

The audit reads the compiled modules through `import Orientation`. It checks every declaration, including private definitions and generated lemmas. It fails if a declaration depends on any axiom outside `propext`, `Classical.choice` and `Quot.sound`. There are no additional hypotheses on the five top-level declarations.

After the selected `#print axioms` results, the output has one tab-separated line per module and declaration, followed by a summary. Lean can generate the same equation lemma in several modules. Each occurrence is listed. The module count includes the import-only modules; `CheckAxioms` and `Audit` are separate from the mathematical library.

The [recorded audit](axioms.txt) lists 6,842 entries with 6,713 distinct declaration names in 318 modules. All five theorem proofs use exactly the three axioms listed above.

### Measured build time

On x86-64 Linux with Lean 4.34.1 and a prebuilt Mathlib cache, a clean build took **689 seconds**. Starting with an empty project output directory, Make ran up to four single-threaded Lean processes (`lean -j1 -DautoImplicit=false`) in dependency order. This included all 318 `Orientation` modules and `CheckAxioms`. Running `Audit.lean` took another **7 seconds**. Both steps finished without warnings or errors. The timings exclude downloading dependencies and waiting for the four cores.

## License

[Apache License 2.0](../LICENSE).
