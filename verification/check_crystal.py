# Copyright 2026 Xulei Sun
# SPDX-License-Identifier: Apache-2.0
"""Numerical checks for the triangular crystal with lattice-valued slips.

Run with Python and NumPy. All sums and test configurations are deterministic.
Lattice indices are integer pairs. Physical vectors use Cartesian components."""

import itertools as it
import math
import os

for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[key] = "1"
import numpy as np

S = np.sqrt(3.0)
basis = np.array([[1.0, 0.0], [0.5, S / 2]])
axes = np.array([[1, 0], [0, 1], [-1, 1]])
unit = axes @ basis
normal = np.stack([-unit[:, 1], unit[:, 0]], axis=1)


def lattice_norm(a):
    """Squared length in the triangular basis."""
    m, n = a
    return m * m + m * n + n * n


def positivity():
    """Compare FFT samples with a lower bound valid at every phase."""
    print("One-site weight on [0,2pi)^2: 192 x 192 grid, |m|,|n| <= 5")
    for beta in (4.0, 6.0, 8.0, 12.0):
        grid = np.zeros((192, 192))
        for a in it.product(range(-5, 6), repeat=2):
            grid[a] = np.exp(-beta * lattice_norm(a))
        phi = np.fft.fft2(grid)
        assert np.max(np.abs(phi.imag)) < 2.0e-14
        r = math.exp(-beta / 2)
        tail = 4 * r**36 / (1 - r**13) * (1 + r) / (1 - r)
        bound = 2 - grid.sum() - tail
        print(
            f"beta={beta:2.0f}  grid_min={phi.real.min():.12g}  lower_bound={bound:.12g}  tail <= {tail:.2e}"
        )
        assert phi.real.min() >= bound - 1.0e-13 > 0


def airy(radius):
    """Return the squared stress norm and the optimized unit-charge bound.

    Center the smoothed potential -y log(R/r) at the up-triangle center p.
    Sum squared jumps in the normal derivative of its affine interpolant.
    That field pairs with the central unit charge with magnitude log(R).
    """
    p = basis.sum(axis=0) / 3

    def smooth(t):
        z = np.clip(t, 0.0, 1.0)
        return z**4 * (35 + z * (-84 + z * (70 - 20 * z)))

    def chi(x):
        r = np.hypot(x[..., 0], x[..., 1])
        inner = smooth((r - 1) / 2) * np.log(np.maximum(1.0, r))
        outer = smooth(2 - 2 * r / radius)
        return -x[..., 1] * (math.log(radius) - inner) * outer

    m = math.ceil(2 * (radius + 4) / S)
    ix = np.arange(-m, m + 1)
    total = 0.0
    for first in range(0, len(ix), 64):
        i, j = np.meshgrid(ix[first : first + 64], ix, indexing="ij")
        x = np.stack([i + 0.5 * j, S * 0.5 * j], axis=-1) - p
        x = x[np.linalg.norm(x, axis=-1) < radius + 3]
        for a, b in zip(unit, normal):
            mid = x + 0.5 * a
            jump = (2 / S) * (
                chi(mid + 0.5 * S * b) + chi(mid - 0.5 * S * b) - chi(x) - chi(x + a)
            )
            total += jump @ jump
    grad = np.linalg.solve(basis, chi(basis - p) - chi(-p))
    assert np.allclose(grad, [0.0, -math.log(radius)])
    return total, 0.5 * grad[1] ** 2 / total


class Fourier:
    """Solve periodic elastic equilibrium mode by mode with zero mean displacement."""

    def __init__(self, n):
        self.n = n
        z = np.exp(2j * np.pi * np.fft.fftfreq(n))
        self.z1, self.z2 = np.meshgrid(z, z, indexing="ij")
        self.t = [self.z1 - 1, self.z2 - 1, self.z2 / self.z1 - 1]
        aa, bb, cc = [abs(t) ** 2 for t in self.t]
        xx = aa + 0.25 * (bb + cc)
        yy = 0.75 * (bb + cc)
        xy = 0.25 * S * (bb - cc)
        det = xx * yy - xy * xy
        det[0, 0] = 1.0
        assert det.min() > 0
        self.inv = (yy / det, -xy / det, xx / det)

    def solve(self, sig, angle=False):
        # sig[j] stores the two Fourier components of slip on edge type j.
        ps = [a[0] * w[0] + a[1] * w[1] for a, w in zip(unit, sig)]
        rhs = [
            sum(a[i] * t.conj() * s for a, t, s in zip(unit, self.t, ps)) for i in range(2)
        ]
        xx, xy, yy = self.inv
        ux, uy = xx * rhs[0] + xy * rhs[1], xy * rhs[0] + yy * rhs[1]
        e, omega = 0.0, 0.0
        for t, a, b, w in zip(self.t, unit, normal, sig):
            bx, by = t * ux - w[0], t * uy - w[1]
            e += np.sum(np.abs(a[0] * bx + a[1] * by) ** 2)
            if angle:
                omega += (2 + t.conj()) * (b[0] * bx + b[1] * by) / 6
        e *= 0.5 / self.n**2
        if angle:
            val = np.fft.ifft2(omega)
            assert np.max(np.abs(val.imag)) < 1.0e-10
            return e, val.real
        return e

    def dipole(self, sep):
        # Slips b1 on edges 2 and 3 along the line 1,...,sep leave two opposite charges.
        line = np.zeros(self.n)
        line[1 : sep + 1] = 1.0
        f = np.fft.fft(line)[:, None]
        assert np.max(np.abs((self.z1 - 1) * f - (1 - self.z1.conj() ** sep))) < 1.0e-10
        return self.solve([(0.0, 0.0), (f, 0.0), (f, 0.0)])

    def far_field(self):
        # First use one bond, then two sides of the same up-triangle.
        # The second set of charges is b1-b2, -b1, b2.
        i, j = np.meshgrid(
            np.fft.fftfreq(self.n) * self.n, np.fft.fftfreq(self.n) * self.n, indexing="ij"
        )
        r = np.sqrt(i * i + j * j + i * j)
        for name, s2 in [("Two charges", (0.0, 0.0)), ("Three charges", tuple(basis[1]))]:
            e, w = self.solve([(1.0, 0.0), s2, (0.0, 0.0)], True)
            print(f"{name} minimum_energy={e:.10g}  R, RMS(omega), R^2 RMS")
            values = []
            for R in (6, 12, 24, 48, 96):
                val = np.sqrt(np.mean(w[(r >= R) & (r < 2 * R)] ** 2))
                print(f"{R:3} {val:.7e}  {R**2 * val:.7g}")
                values.append(val)
            exponent = -np.polyfit(np.log([6, 12, 24, 48, 96]), np.log(values), 1)[0]
            print(f"decay_exponent={exponent:.6f}")
            assert abs(exponent - 2) < 0.12


def energy_test():
    """Compare local tests with the periodic minimum for a prescribed slip."""
    print("Airy test: R, stress_norm^2, optimized_bound, optimized_slope, fixed_slope")
    prev = fixed_prev = None
    bounds = {}
    for r in (8, 16, 32, 64, 128, 256, 512):
        norm, lower = airy(r)
        slope = (lower - prev) / np.log(2) if prev is not None else np.nan
        c = 1 / (2 * np.pi * S)
        fixed = c * math.log(r) - 0.5 * c * c * norm
        inc = (fixed - fixed_prev) / math.log(2) if fixed_prev is not None else np.nan
        print(f"{r:4} {norm:12.6f} {lower:11.8f} {slope:11.8f} {inc:11.8f}")
        assert fixed <= lower + 1.0e-12
        fixed_prev = fixed
        prev = lower
        bounds[r] = lower
    print(f"single_charge_coefficient={1 / (4 * np.pi * S):.8f}")
    assert abs(inc - 1 / (4 * np.pi * S)) < 0.0002
    fourier = Fourier(1024)
    print("Periodic lattice of side 1024: separation, elastic_energy, two_test_bound")
    for sep in (32, 64, 128, 256, 512):
        energy = fourier.dipole(sep)
        trial = 2 * bounds[sep // 4]
        print(f"{sep:4} {energy:11.8f} {trial:11.8f}")
        assert energy > trial
    fourier.far_field()


def two_trial_test():
    """Check the pairings, disjoint stresses and Gram bound for two dipoles."""
    n = 256
    f = Fourier(n)
    r = np.fft.fftfreq(n) * n
    i, j = np.meshgrid(r, r, indexing="ij")
    x = np.stack([i + 0.5 * j, S * 0.5 * j], axis=-1) - basis.sum(axis=0) / 3
    z = np.array([48.0, 0.0])

    def cutoff(x, lo, hi):
        t = np.clip((np.linalg.norm(x, axis=-1) - lo) / (hi - lo), 0.0, 1.0)
        return 1 - t**3 * (10 - 15 * t + 6 * t * t)

    def big(x):
        return -x[..., 1] * cutoff(x, 15.0, 82.0)

    def flat(x):
        # At z the large potential vanishes and has gradient (0, -cutoff(z)).
        old = big(x)
        return old + cutoff(x - z, 18.0, 28.0) * (-x[..., 1] * cutoff(z, 15.0, 82.0) - old)

    def small(x):
        return -x[..., 1] * cutoff(x - z, 3.0, 8.0)

    def stress(chi):
        out = []
        for a, b in zip(unit, normal):
            mid = x + 0.5 * a
            out.append(
                (2 / S)
                * (chi(x) + chi(x + a) - chi(mid + 0.5 * S * b) - chi(mid - 0.5 * S * b))
            )
        balance = sum(
            (np.roll(k, tuple(e), axis=(0, 1)) - k)[..., None] * a
            for e, k, a in zip(axes, out, unit)
        )
        assert np.max(abs(balance)) < 2.0e-12
        return np.array(out)

    def string(start, end):
        s = np.zeros((3, n, n))
        s[1:, start + 1 : end + 1, 0] = 1.0
        return s

    def energy(s):
        return f.solve([(np.fft.fft2(k), 0.0) for k in s])

    sa, sb = string(0, 95), string(48, 61)
    before, ta, tb = [stress(g) for g in (big, flat, small)]

    def pair(t, s):
        return np.sum(t * s * unit[:, 0, None, None])

    pairs = np.array([[pair(t, s) for s in (sa, sb)] for t in (ta, tb)])
    overlap = np.max(np.abs(ta * tb))
    ea, eb = energy(sa), energy(sb)
    ab = energy(sa + sb) - ea - eb
    gram = np.array([[2 * ea, ab], [ab, 2 * eb]])
    bound = np.diag([1 / np.sum(t * t) for t in (ta, tb)])
    eig = np.linalg.eigvalsh(gram - bound)[0]
    error = np.max(np.abs(pairs - np.eye(2)))
    print(
        "Two tests: original_cross_pairing={:.8g}  modified_pairing_error={:.2e}".format(
            pair(before, sb), error
        )
    )
    print(f"max_stress_product={overlap:.2e}  min_eigenvalue_of_Gram_minus_bound={eig:.8f}")
    assert abs(pair(before, sb)) > 0.1 and error < 1.0e-12 and overlap < 1.0e-12 and eig > 0


def incidence(vertices):
    """List active edges and assemble the gradient and circulation matrices."""
    edges = set()
    for a in vertices:
        for b in axes:
            edges.add((a, tuple(a + b)))
            edges.add((tuple(a - b), a))
    edges = sorted(edges)
    pos = {e: j for j, e in enumerate(edges)}
    d = np.zeros((len(edges), len(vertices)))
    for j, (x, y) in enumerate(edges):
        for i, v in enumerate(vertices):
            d[j, i] = int(y == v) - int(x == v)
    faces = []
    for i, j in it.product(range(-1, 3), repeat=2):
        a, b, c, f = (i, j), (i + 1, j), (i, j + 1), (i + 1, j + 1)
        for face in [(a, b, c), (b, f, c)]:
            if set(vertices).intersection(face):
                faces.append(face)
    curl = np.zeros((len(faces), len(edges)))
    for i, face in enumerate(faces):
        for x, y in zip(face, face[1:] + face[:1]):
            if (x, y) in pos:
                curl[i, pos[(x, y)]] = 1.0
            if (y, x) in pos:
                curl[i, pos[(y, x)]] = -1.0
    assert not np.any(curl @ d)
    assert np.all(np.sum(abs(curl), axis=0) == 2)
    return edges, d, curl


def linear_maps(vertices):
    """Compute the maps from lattice charges to extension and rotation."""
    edges, d, curl = incidence(vertices)
    nb, nf = len(edges), len(curl)
    a = np.array([np.subtract(y, x) for x, y in edges]) @ basis
    P = np.zeros((nb, 2 * nb))
    P[np.arange(nb), 2 * np.arange(nb)] = a[:, 0]
    P[np.arange(nb), 2 * np.arange(nb) + 1] = a[:, 1]
    D = np.kron(d, np.eye(2))
    # The exterior is connected, so the least-norm real lift differs from an integer lift by a gradient.
    lift = np.kron(np.linalg.pinv(curl), basis.T)
    L = P @ D
    mat = L.T @ L
    rel = D @ np.linalg.solve(mat, L.T @ P) - np.eye(2 * nb)
    B = rel @ lift
    assert np.max(abs(L.T @ P @ B)) < 1.0e-12
    assert np.allclose(
        np.kron(curl, np.eye(2)) @ B, -np.kron(np.eye(nf) - 1.0 / nf, basis.T)
    )
    # Average at the origin. Reversing an edge produces two cancelling signs.
    obs = (np.stack([-a[:, 1], a[:, 0]], axis=1) * abs(d[:, :1]) / 6).ravel()
    ph = obs @ D
    g = ph @ np.linalg.solve(mat, ph)
    # Normalize the charge covariance by the inverse square root of the active dual graph Laplacian.
    val, vec = np.linalg.eigh(curl @ curl.T)
    assert val[0] < 1.0e-10 and val[1] > 1.0e-6
    Qmap = np.kron(vec[:, 1:] / np.sqrt(val[1:]), basis)
    return nf, np.linalg.det(mat), g, P @ B, obs @ B, Qmap


def neutral(k, cap):
    """Enumerate ordered charges at k occupied faces. Neutrality fixes the last."""
    nonzero = [
        (m, n, lattice_norm((m, n)))
        for m, n in it.product(range(-3, 4), repeat=2)
        if 0 < lattice_norm((m, n)) <= cap
    ]

    def visit(left, i, j, w, head):
        if left == 1:
            z = lattice_norm((i, j))
            if z and z + w <= cap:
                yield head + [(-i, -j)]
            return
        for m, n, z in nonzero:
            if z + w + left - 1 <= cap:
                yield from visit(left - 1, i + m, j + n, w + z, head + [(m, n)])

    return np.asarray(list(visit(k, 0, 0, 0, [])), dtype=np.int16)


def small_boxes():
    """Sum over all supports in batches and add the vacuum separately."""
    beta_list = (6.0, 9.0, 12.0)
    cap = 6
    orders = {k: neutral(k, cap) for k in range(2, cap + 1)}
    print(
        "Small boxes, w=|q|^2, W <= 6. Zq excludes the Gaussian integral. Vph is the phonon variance."
    )
    print("beta  Zq-1  Z  Vph  E[omega^2]  defect_part  Zq_tail_bound  moment_error_bound")
    for n in (1, 2, 3):
        N, det, g, A, ell, Qmap = linear_maps([(0, 0), (1, 0), (0, 1)][:n])
        out = np.zeros((len(beta_list), 2))
        cov = np.zeros((len(beta_list), 2 * N, 2 * N))
        count = 1
        for k, templates in orders.items():
            sites = np.array(list(it.combinations(range(N), k)))
            W = (
                templates[:, :, 0] ** 2
                + templates[:, :, 1] ** 2
                + templates[:, :, 0] * templates[:, :, 1]
            ).sum(axis=1)
            length = max(1, 24576 // len(templates))
            count += len(templates) * len(sites)
            for start in range(0, len(sites), length):
                u = sites[start : start + length]
                x = np.zeros((len(u), len(templates), N, 2))
                x[
                    np.arange(len(u))[:, None, None],
                    np.arange(len(templates))[None, :, None],
                    u[:, None, :],
                ] = templates
                x = x.reshape(-1, 2 * N)
                s = x @ A.T
                h = 0.5 * np.einsum("ij,ij->i", s, s) + np.tile(W, len(u))
                w2 = (x @ ell) ** 2
                for i, beta in enumerate(beta_list):
                    weights = np.exp(-beta * h)
                    out[i] += [weights.sum(), weights @ w2]
                    cov[i] += (x.T * weights) @ x
        print(f"sites={n} faces={N} configurations={count} det={det:.10g}")
        # For W >= 7 bound the moment by a multiple of W and use a geometric tail outside the coordinate box.
        a = 2.5
        r = np.exp(-a / 2)
        single = sum(
            np.exp(-a * lattice_norm(e)) for e in it.product(range(-5, 6), repeat=2)
        )
        single += 4 * r**36 * (1 + r) / ((1 - r**13) * (1 - r))
        for beta, (delta, second) in zip(beta_list, out):
            zq = 1.0 + delta
            ph = g / beta
            z = zq * (2 * np.pi / beta) ** n / np.sqrt(det)
            defect = second / zq
            tail = single**N * np.exp(-(beta - a) * (cap + 1))
            err = tail * (2 * (ell @ ell) * (cap + 1) + defect)
            print(
                f"{beta:2.0f} {delta:.10e} {z:.11e} {ph:.10e} {ph + defect:.10e}"
                f" {defect:.10e} {tail:.2e} {err:.2e}"
            )
            assert 0 < ph + defect < 0.2 / beta
        print(
            "beta  max_normalized_charge_covariance  relative_dilation_loss  (truncated measure)"
        )
        for beta, V, (delta, _) in zip(beta_list, cov, out):
            V = V / (1 + delta)
            factor = np.linalg.eigvalsh(Qmap.T @ V @ Qmap)[-1]
            # Dilation gives unit bare extension on every active edge.
            force = A.sum(axis=0)
            resp = beta * (force @ V @ force) / len(A)
            print(f"{beta:2.0f} {factor:.9e} {resp:.9e}")
            assert 0 < factor < 0.001 and 0 < resp < 0.001


if __name__ == "__main__":
    positivity()
    energy_test()
    two_trial_test()
    small_boxes()
