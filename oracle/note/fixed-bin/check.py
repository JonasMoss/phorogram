"""Numerical checks for notes I and VI. Run with Python 3.8+ and NumPy."""
from statistics import NormalDist

import numpy as np


def check_curvature(k, loss):
    # Start from equal widths for f(x) = 1 + 0.3(x - 1/2).
    slope = 0.3
    t = np.arange(1, k) / k

    def terms(splits):
        edges = np.r_[0, splits, 1]
        w = np.diff(edges)
        a = 1 + slope * (edges[:-1] + edges[1:] - 1) / 2
        if loss == "L2":
            return w, a, a**2, 2 * a, np.full(k, 2.0)
        return w, a, a * np.log(a), 1 + np.log(a), 1 / a

    def gradient(splits):
        _, a, phi, first, _ = terms(splits)
        f = 1 + slope * (splits - 0.5)
        return -np.diff(phi - a * first) - f * np.diff(first)

    J = slope / 2 * (np.eye(k, k - 1) + np.eye(k, k - 1, k=-1))
    # For KL the stationary partition differs slightly from equal widths.
    for _ in range(10):
        w, _, _, first, second = terms(t)
        D = -np.diff(first)
        B = J.T @ np.diag(w * second) @ J
        V = -np.diag(D * slope) - B
        g = gradient(t)
        if np.max(np.abs(g)) < 1e-13:
            break
        t += np.linalg.solve(V, g)
    else:
        raise ValueError("Newton iteration did not converge")
    if np.min(w) <= 0 or np.min(np.linalg.eigvalsh(V)) <= 0:
        raise ValueError("Expected a regular interior maximum")
    step = 1e-5
    numeric = np.column_stack([
        (gradient(t - h) - gradient(t + h)) / (2 * step)
        for h in step * np.eye(k - 1)
    ])
    np.testing.assert_allclose(V, numeric, rtol=0, atol=1e-9)

    # Change the first slope to annihilate the profiled tangent (VI, p. 6).
    v = np.ones(k - 1)
    if k > 2:
        v[1:] = np.linalg.solve(V[1:, 1:], -V[1:, 0])
    new_slope = -(B @ v)[0] / D[0]
    V[0, 0] += D[0] * (slope - new_slope)
    np.testing.assert_allclose(V @ v, 0, atol=1e-12)
    if new_slope <= 0 or np.any(v <= 0) or np.any(J @ v <= 0):
        raise ValueError("Unexpected slope or tangent sign")
    print(f"{loss} k={k}  first slope {new_slope:.6f}")


def check_thresholds():
    # VI, p. 9. One-sided Brownian maxima have the half-normal law.
    normal = NormalDist()
    masses = np.array([1/2, 1/3, 1/6])
    q = masses / np.cumsum(masses[::-1])[::-1]
    thresholds = [normal.inv_cdf(1 - p/2) for p in q]
    np.testing.assert_allclose(thresholds, [0.67449, 0.43073, 0], atol=5e-6)
    stop = np.array([2 * (1 - normal.cdf(c)) for c in thresholds])
    np.testing.assert_allclose(stop * np.cumprod(np.r_[1, 1 - stop[:-1]]), masses)
    print("First-success probabilities agree with the three target masses.")


if __name__ == "__main__":
    for loss in ("L2", "KL"):
        for k in (2, 3, 5, 10):
            check_curvature(k, loss)
    check_thresholds()
