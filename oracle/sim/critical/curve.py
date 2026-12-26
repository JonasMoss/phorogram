"""Evaluate the proposed continuum curve and cross-check its Laplace transform."""
from pathlib import Path
import numpy as np
from scipy.special import i0e
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = Path(__file__).resolve().parent


def fraction(x, r):
    z = np.sqrt(2 * r / (3 * np.sqrt(2 * np.pi))) * np.exp(-x / 4)
    return -np.expm1(-2 * (np.log(i0e(z)) + z))


def radial_laplace(t):
    # Start v(0)=0, v'(0)=1 and normalise by the derivative at infinity.
    sol = solve_ivp(lambda y, v: (v[1], 2*t*np.exp(-y)*v[0]), (0, 52),
                    (0, 1), method="DOP853", rtol=1e-12, atol=1e-14)
    assert sol.success
    return 1 / sol.y[1, -1]


def check():
    err = []
    grid = np.linspace(-12, 10, 501)
    for r in (1., 2., 4.):
        a = np.sqrt(6 / r**3)
        c = 2*a*r
        for x in np.linspace(-12, 10, 23):
            t = 4 / c**2 / (2*np.sqrt(2*np.pi)) * np.exp(-x/2)
            err.append(abs(1-radial_laplace(t)**2-fraction(x, r)))
        assert np.all(np.diff(fraction(grid, r)) < 0)
        assert np.allclose(fraction(grid, r), fraction(grid-2*np.log(r), 1), atol=1e-13, rtol=0)
        midpoint = brentq(lambda x: fraction(x, r)-0.5, -20, 20)
        print(f"r={r:g}, midpoint={midpoint:.6f}, risk at zero={1+2*fraction(0,r):.6f}")
    print(f"{len(err)} ODE checks, maximum absolute fraction error {max(err):.3g}")
    assert max(err) < 1e-10


def plot():
    x = np.linspace(-11, 9, 601)
    fig, ax = plt.subplots(figsize=(9, 5))
    fig.subplots_adjust(left=.1, right=.96, bottom=.18, top=.79)
    fig.text(.10, .9, "A wider preferred bin shifts the transition to the right",
             fontsize=16, weight="bold", color="#15293d")
    fig.text(.10, .84, "Continuum prediction for constant width factors  •  Each doubling shifts the midpoint by 1.386",
             fontsize=10, color="#456074")
    ax.set_axisbelow(True)
    ax.grid(axis="y", color="#dce5eb")
    ax.axvline(0, color="#8095a3", linestyle="--", lw=1)
    for r, color in zip([1, 2, 4], ["#225294", "#00836e", "#ce550c"]):
        ax.plot(x, 1+2*fraction(x,r), lw=2.7, color=color, label=f"r = {r}")
        ax.scatter([brentq(lambda z: fraction(z,r)-.5, -20, 20)], [2],
                   s=55, color=color, edgecolor="white", zorder=5)
    ax.text(.25, 2.85, "Corrected price", color="#546d80", fontsize=9)
    ax.set(xlim=(-11,9), ylim=(.94,3.06), yticks=[1,1.5,2,2.5,3],
           xticks=range(-10,9,2), xlabel=r"Price offset  $x = \lambda - L - (5/3)\log L$",
           ylabel=r"Scaled risk divided by $C_\gamma$")
    ax.legend(frameon=False, loc="upper right")
    for s in ax.spines.values():
        s.set_visible(False)
    ax.tick_params(length=0, pad=7)
    fig.savefig(ROOT / "curve.png", dpi=155)
    plt.close(fig)


if __name__ == "__main__":
    check()
    plot()
