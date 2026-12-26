# Long-range orientational order in a two-dimensional crystal with dislocations

Xulei Sun, Yale University

[Paper](main.pdf) · [LaTeX source](main.tex) · [Dislocation diagram](dislocations.tex) · [Stress diagram](stresses.tex) · [Lean proof](lean/README.md)

## Results

Theorem 1 concerns the triangular Ariza–Ortiz crystal at low positive temperature. Slips take values in the full lattice. The core energy is even, vanishes at zero and has a positive quadratic lower bound.

- The mean square local rotation is at most $C/\beta$ uniformly in the region. A translation-invariant Gibbs state breaks linearized rotation symmetry.
- Both polarizations of the Burgers vector structure factor are bounded by $Ce^{-c\beta}|k|^2$ at fixed core stiffness. The elastic response differs exponentially little from the bare response. The affine derivative is taken at zero strain before the volume limit. Equation (7.4) explains the order of limits.
- Reciprocal lattice position characters have two-sided power bounds in the bulk. In finite regions the lower bound also holds at the fixed boundary.

Theorem 1 is on page 2. Sections 2–8 give its proof. Proposition 2 is the joint characteristic function bound and Lemma 3 is the simultaneous Gram matrix estimate. Theorems 4–7 treat square crystals with two independent diagonal slips, finite-range quadratic energies, free boundaries and periodic windings, respectively. Theorem 1 is also proved in Lean 4.

## Build the paper

Run these commands from the repository root with TeX Live 2024. Both figure sources use TikZ and are included by the main file.

```sh
pdflatex -interaction=nonstopmode -halt-on-error main.tex &&
pdflatex -interaction=nonstopmode -halt-on-error main.tex &&
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

## Lean proof of Theorem 1

[`lean/`](lean/README.md) contains a complete proof of Theorem 1 in Lean 4 with Mathlib, including the infinite-volume state. [`lean/Orientation/Statement.lean`](lean/Orientation/Statement.lean) contains the model and the statement. The theorem depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`. Theorems 4–7 have written proofs only.

```sh
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
```

This needs the Lean toolchain manager (elan) and network access for the Mathlib cache.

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

## Changes in version 2

- Added the Lean proof of Theorem 1 (`lean/`) and Section 14 of the paper, which describes it.
- Section 1.3 discusses a preprint by X. Bai on the elastic response of a related lattice model.
- Theorems and written proofs are unchanged.

## License

Copyright 2026 Xulei Sun.

- The paper and both figure sources are licensed under [CC BY 4.0](LICENSE-paper.md).
- The Lean project, the numerical program, its reference output and all other materials are licensed under the [Apache License 2.0](LICENSE).
