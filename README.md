# Long-range orientational order in a two-dimensional crystal with dislocations

Xulei Sun, Yale University

[Paper](main.pdf) · [LaTeX source](main.tex) · [Dislocation diagram](dislocations.tex) · [Stress diagram](stresses.tex) · [Lean proofs](lean/README.md) · [Coverage](lean/COVERAGE.md)

## Results

Theorem 1 concerns the triangular Ariza–Ortiz crystal at low positive temperature. Slips take values in the full lattice. The core energy is even, vanishes at zero and has a positive quadratic lower bound.

- The mean square local rotation is at most $C/\beta$ uniformly in the region. A translation-invariant Gibbs state breaks linearized rotation symmetry.
- Both polarizations of the Burgers vector structure factor are bounded by $Ce^{-c\beta}|k|^2$ at fixed core stiffness. The elastic response differs exponentially little from the bare response. The affine derivative is taken at zero strain before the volume limit. Equation (7.4) explains the order of limits.
- Reciprocal lattice position characters have two-sided power bounds in the bulk. In finite regions the lower bound also holds at the fixed boundary.

Theorem 1 is on page 2. Sections 2–8 give its proof. Proposition 2 is the joint characteristic function bound and Lemma 3 is the simultaneous Gram matrix estimate.

| Theorem | Model and boundary conditions | Lean proof |
| --- | --- | --- |
| 1 | Triangular spring crystal with fixed exterior | [`main`](lean/Orientation/Main.lean) |
| 4 | Square crystal with independent slips on the two diagonals | [`theorem4`](lean/Orientation/Square/Main.lean) |
| 5 | Finite-range quadratic energies on either lattice, under the symbol hypotheses of Section 10 | [`theorem5`](lean/Orientation/General/Main.lean) |
| 6 | Free boxes on either lattice, with the overall rotation removed | [`theorem6`](lean/Orientation/Free/Main.lean) |
| 7 | Periodic boxes on either lattice, counting each zero-energy winding orbit once | [`theorem7`](lean/Orientation/Periodic/Main.lean) |

The fixed-exterior theorems include the infinite-volume Gibbs state. On free boxes the position bounds hold up to the boundary and the structure factor estimate includes a surface term of order $1/n$. On the torus the position character uses a specified shortest lift. The structure factor estimate holds at the allowed wave vectors, and the response estimate includes the winding fluctuations.

## Build the paper

Run these commands from the repository root with TeX Live 2024. Both figure sources use TikZ and are included by the main file.

```sh
pdflatex -interaction=nonstopmode -halt-on-error main.tex &&
pdflatex -interaction=nonstopmode -halt-on-error main.tex &&
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

## Lean proofs

Lean 4.34.1 with Mathlib checks all five theorems. Start with the statements for [Theorem 1](lean/Orientation/Statement.lean) and [Theorems 4–7](lean/Orientation/StatementExtensions.lean). The [coverage table](lean/COVERAGE.md) lists the individual conclusions, hypotheses and proof files. The [audit](lean/axioms.txt) covers every declaration in the `Orientation` library. The only axioms used are `propext`, `Classical.choice` and `Quot.sound`.

```sh
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
```

This needs the Lean toolchain manager (elan) and network access for the Mathlib cache. With Mathlib already built, the [four-core clean build](lean/README.md#measured-build-time) took 689 seconds and the declaration audit took 7 seconds.

## Reproduce the numerical checks

[Program](verification/check_crystal.py) · [Reference output](verification/reference.txt)

The deterministic checks in Section 13 are independent of the proofs. They use Python and NumPy. The program sets the BLAS and OpenMP thread counts to one. In a Python environment with NumPy installed, run from the repository root

```sh
python -I verification/check_crystal.py > results.txt
diff -u verification/reference.txt results.txt
```

The reference environment used CPython 3.11.11 and NumPy 2.3.5 on x86-64 Linux. A full single-core run took 4.39 seconds of wall time. All 62 lines matched the reference file byte for byte.

The script checks the one-site Fourier weight, discrete Airy self-energy, the interaction of two test stresses, and the angular far field of two and three charges. A slope requires two radii, so the first row of the slope table displays `nan`. Periodic elastic minimization uses a prescribed slip representative.

The small-box check enumerates neutral configurations with total squared charge at most six. The largest sum retains 4,151,083 configurations. The reported truncation bounds cover the charge partition sum and the mean square rotation. The covariance and dilation diagnostics use the truncated law. Floating-point libraries can change the last digits, especially for residuals close to zero.

## Changes since version 2

- Added Lean proofs of Theorems 4–7 and updated Section 14.
- Section 10 now writes out the interaction with exterior bonds in the conditional energy. Sections 11 and 12 specify the integration domains for the rotation and winding quotients. Section 11 also counts the boundary terms in the structure factor estimate.
- The theorem statements are unchanged.

## Changes in version 2

- Added the Lean proof of Theorem 1 (`lean/`) and Section 14 of the paper, which describes it.
- Section 1.3 discusses a preprint by X. Bai on the elastic response of a related lattice model.
- Theorems and written proofs are unchanged.

## License

Copyright 2026 Xulei Sun.

- The paper and both figure sources are licensed under [CC BY 4.0](LICENSE-paper.md).
- The Lean project, the numerical program, its reference output and all other materials are licensed under the [Apache License 2.0](LICENSE).
