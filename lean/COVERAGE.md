# Paper and Lean declarations

The entries below refer to the numbered results in the [paper](../main.pdf). All five declarations have the types shown here. The [audit](Audit.lean) checks those types and the axioms used by all declarations in the imported library.

| Paper | Type in the namespace `Orientation` | Scope | Proof |
| --- | --- | --- | --- |
| Theorem 1 | `main : Theorem1` | Triangular lattice, nonempty finite sets with fixed exterior, infinite state | [Main](Orientation/Main.lean) |
| Theorem 4 | `theorem4 : Theorem4` | Square lattice, four positive spring coefficients, rectangular boxes with fixed exterior, infinite state | [Square/Main](Orientation/Square/Main.lean) |
| Theorem 5 | `theorem5 : Theorem5` | Both lattices, fixed exterior as in Theorems 1 and 4, stable finite-range kernel, infinite state | [General/Main](Orientation/General/Main.lean) |
| Theorem 6 | `theorem6 : Theorem6` | Both spring models, free boxes of $n^2$ cells, $n\ge 2$ | [Free/Main](Orientation/Free/Main.lean) |
| Theorem 7 | `theorem7 : Theorem7` | Both spring models, periodic boxes of $n^2$ cells, $n\ge 4$ | [Periodic/Main](Orientation/Periodic/Main.lean) |

Theorem 1 uses [Statement](Orientation/Statement.lean). Theorems 4–7 use [StatementExtensions](Orientation/StatementExtensions.lean), [Model](Orientation/General/Model.lean) and [Energy](Orientation/General/Energy.lean). Below, names for the extensions are relative to `Orientation.Ext`.

## Hypotheses and conventions

- `coreOK` allows $+\infty$, requires $w(0)=0$ and $w(-m)=w(m)\ge w_0 |m|^2$ in physical coordinates, with $w_0>0$. `LowTemperature` fixes $C_0,C,c>0$ and a positive position prefactor before $w_0,w,\beta$ and the region. With $\lambda=\min(1,w_0)$ the threshold is $\beta\ge C_0\lambda^{-1}\log(2/\lambda)$ and $\varepsilon=C\exp(-c\lambda\beta)$.
- `springOK` requires the four positive coefficients on the square lattice. `springs` uses unit coefficients on the triangular lattice. Theorem 5 assumes `stable`: self-adjointness, a nonnegative symbol, the skew nullspace on affine fields at zero frequency, and strict positivity on compatible nonzero modes. `Kernel.support` is finite.
- `Normalized` includes positivity and all polynomial slip moments at every strain. `size` counts vertices of the fixed set or cells of the free or periodic box. `Z` includes the displacement Jacobian. `sample` cancels this common factor.
- `EdgeBound` tests arbitrary finite bond arrays. `OrientationBound` includes the rotation second moment and both cosine bounds, with symmetry 6 or 4. The free average uses the available unit bonds. `PositionBound` quantifies over every nonzero reciprocal vector and every separation $r\ge1$. For fixed exterior only the upper bound needs clearance. The two box prefactors are independent of clearance.
- `ChargeBound` tests triangle charges on the triangular lattice and square boundary charges on the square lattice. `MatrixBound` tests both polarizations and all complex linear combinations. `spectra` uses slots $\{0,1\}$ on triangles; on squares it uses $\{4\}$, $\{0,1\}$, $\{2,3\}$ and $\{0,1,2,3\}$. `offset` gives each triangle its own barycenter. Slot 4 is the square circulation.
- `Response` bounds the difference between the bare modulus and the second derivative at zero by $C\beta\varepsilon |F_{\rm sym}|^2$ in every strain direction. It occurs in Theorems 1, 4, 5 and 7. `InfiniteState` occurs in Theorems 1, 4 and 5. It includes translation invariance, the DLR equations, the infinite-volume estimates and a nontrivial orbit of Gibbs states under rotation.

## Theorem 1

| Assertion | Declarations and proof files |
| --- | --- |
| Comparison and simultaneous stress bound | [`joint_characteristic`](Orientation/Joint/Results.lean), [`Joint.simultaneous`](Orientation/Joint/Tests.lean), [`gram_bound`](Orientation/Gram.lean) |
| All finite-volume bounds, including strain and position | [`finite_volume`](Orientation/Joint/Results.lean), [`hessian`](Orientation/Response.lean), [`position_lower`](Orientation/Position.lean), [`position_upper`](Orientation/PositionUpper.lean) |
| Translation-invariant state, DLR, broken rotations and spectrum | [`infinite_of_finite`](Orientation/Infinite.lean), [`Infinite.assemble`](Orientation/Infinite/State.lean) |

The formal comparison uses the full sampled extension. The paper uses the extension at the energy minimum in Proposition 2.

## Theorem 4 · Section 9

| Assertion | Declarations and proof files |
| --- | --- |
| Independent diagonal slips, all four core factors and positive residual springs | [`Square.density_split`](Orientation/Square/Factor.lean), [`Square.joint_characteristic`](Orientation/General/SquareIntegral.lean) |
| Normalization, distortion, rotation, square charge and response | [`Square.normalized`](Orientation/General/SquareNormalization.lean), [`Square.Characteristic.edge`, `.rotation`, `.charge`, `.response`](Orientation/General/SquareBounds.lean) |
| Four structure factors and both position bounds | [`Square.spectrum_bound`](Orientation/Square/Spectrum.lean), [`Square.position_lower`](Orientation/General/SquareLower.lean), [`Square.position_upper`](Orientation/Square/PositionUpper.lean) |
| Common constants; the finite-volume proof works on any nonempty finite set | [`Square.finite_volume`](Orientation/Square/Finite.lean) |
| Weak limit, DLR equations and rotations | [`Square.Limit.weak_exists`](Orientation/Square/Limit/Tight.lean), [`Square.Gibbs.dlr_of_weak`](Orientation/Square/Gibbs/Draw.lean), [`Square.Gibbs.dlr_rotate`](Orientation/Square/Gibbs/Rotate.lean) |
| All infinite-volume estimates in the same state; one spectral matrix for all four sums | [`Square.Limit.state`](Orientation/Square/Limit/State.lean), [`Square.Fourier.spectrum`](Orientation/Square/Fourier/Net.lean) |

## Theorem 5 · Section 10

| Assertion | Declarations and proof files |
| --- | --- |
| Uniform symbol estimate, including frequencies near zero, and inequality (10.1) | [`Range.symbol_stability`](Orientation/General/Symbol/Stability.lean), [`Range.stability`](Orientation/General/ChargeResponse.lean) |
| Fixed and conditional normalization | [`Range.normalized`, `Range.local_normalized`](Orientation/General/Quadratic.lean) |
| Distortion and position lower bound; bulk upper bound | [`Range.distortion_bounds`](Orientation/General/Distortion/Results.lean), [`Range.position_upper`](Orientation/General/Upper.lean) |
| Charge, spectra and zero-strain response with bare modulus `modulus g K F` | [`Range.charge_response`](Orientation/General/ChargeResponse.lean), [`Range.stress_bound`](Orientation/General/ZeroMode.lean) |
| Joint constants including orientation and both position bounds | [`Range.finite`](Orientation/General/Finite.lean) |
| Cross-boundary interaction and cancellation under rotation | [`Range.Gibbs.local_variation`](Orientation/General/Gibbs/Variation.lean), [`Range.Gibbs.rotation_variation`](Orientation/General/Gibbs/Rotation.lean) |
| Infinite-volume bounds, common spectrum, DLR and broken rotations | [`Range.Limit.spectrum`](Orientation/General/Limit/Bounds.lean), [`Range.Limit.infinite`](Orientation/General/Limit/State.lean) |

## Shared estimates for Theorems 6 and 7

| Assertion | Declarations and proof files |
| --- | --- |
| Separation, isolation and number of tests | [`Grid.separation`](Orientation/General/Box/Separation.lean), [`Grid.Chosen.clear`](Orientation/General/Box/Selection.lean), [`Grid.count_tests`](Orientation/General/Box/Counting.lean) |
| Disjointness on the quotient, pairing and elastic lower bound | [`Grid.Shape.unique`](Orientation/General/Box/Disjoint.lean), [`Grid.simultaneous`](Orientation/General/Box/Pairing.lean), [`Grid.residual_nonneg`](Orientation/General/Box/Gram.lean) |
| Joint comparison on the sampled configurations | [`Grid.kernel_compare`](Orientation/General/Box/Kernel.lean), [`Grid.characteristic`](Orientation/General/Box/Integral.lean) |
| Reciprocal phases on closed slips; distortion, orientation and position lower bound | [`Grid.split_closed_test`](Orientation/General/Box/Dual/Decomposition.lean), [`Grid.dual_modular_bound`](Orientation/General/Box/Dual/Bounds.lean), [`Mechanical.bounds`](Orientation/General/Box/Mechanical/Results.lean) |
| Net charge, local triangle tests and all structure factors | [`Grid.Characteristic.charge_bound`](Orientation/General/Box/Net.lean), [`Grid.Characteristic.local_bound`](Orientation/General/Box/Local.lean), [`Grid.spectrum_bound`](Orientation/General/Box/Waves/Results.lean) |
| Common threshold, constants and rate | [`Grid.uniform`](Orientation/General/Box/Uniform.lean) |

## Theorem 6 · Section 11

| Assertion | Declarations and proof files |
| --- | --- |
| Pinned origin, unit rotation window, zero-spin projection and normalization | [`Free.slice_unique`, `Free.normal_pair`](Orientation/Free/Geometry/Section.lean), [`Free.fundamental`](Orientation/Free/Geometry/Gauge.lean), [`Free.normalized`](Orientation/Free/Geometry/Normalization.lean) |
| Korn and logarithmic Green bounds uniform in the box, including its boundary | [`Free.korn`, `Free.finite_green`](Orientation/Free/Uniform/Korn.lean) |
| Zero extension and surface term: $4n$ perimeter indices, $S_n(k)\preceq C\varepsilon(\lvert k\rvert^2+1/n)I$ for every $k$ | [`Free.card_rim`, `Free.cost_bound`](Orientation/Free/Boundary.lean), [`Free.wave_cost`](Orientation/Free/Waves.lean), [`Grid.squarePart_decomp`](Orientation/General/Box/Waves/Slots.lean) |
| Position upper bound up to the boundary | [`Free.position_upper_of_le`](Orientation/Free/Geometry/PositionUpper.lean) |

## Theorem 7 · Section 12

| Assertion | Declarations and proof files |
| --- | --- |
| Period classification and primitive skew step ($\sqrt{3}/n$ or $1/n$) | [`Periodic.same_winding`](Orientation/Periodic/Cover.lean), [`Periodic.primitive_step`](Orientation/Periodic/Primitive.lean) |
| One representative per orbit, projected distortion and normalization | [`Periodic.window_unique`](Orientation/Periodic/Quotient.lean), [`Periodic.orbit_iff`, `Periodic.fundamental`](Orientation/Periodic/Gauge.lean), [`Periodic.normalized`](Orientation/Periodic/Normalization.lean) |
| Korn and Green estimates; character for each specified shortest lift | [`Periodic.korn`](Orientation/Periodic/Korn.lean), [`Periodic.closed_green`](Orientation/Periodic/Green.lean), [`Periodic.path_phase`, `Periodic.character_invariant`](Orientation/Periodic/Position.lean), [`Periodic.position_upper_of_le`](Orientation/Periodic/Response/PositionUpper.lean) |
| Neutrality and periodic tests; $nk$ reciprocal, no surface term | [`Grid.total_zero`](Orientation/General/Box/Physical.lean), [`Grid.periodic_wave_cost`](Orientation/General/Box/Waves/Primary.lean) |
| Affine response, $N=n^2$ | [`Periodic.winding_mgf`](Orientation/Periodic/Response/Tilt.lean), [`Periodic.finite_tilt_bound`](Orientation/Periodic/Response/Tails.lean), [`Periodic.response_of_basis`](Orientation/Periodic/Response/Bound.lean), [`Grid.dual_response`](Orientation/General/Box/Dual/Bounds.lean) |

The winding translations are integrated against the original Gibbs law. Three independent reciprocal stresses control the constant extension modulo its winding lattice. The exponential moment identity for integral shifts controls the remaining tail.
