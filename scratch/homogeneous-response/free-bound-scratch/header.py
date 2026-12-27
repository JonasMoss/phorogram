"""Exact checks for the projected Gaussian bound in bin-response.md §6.

The earlier checker supplies the interval arithmetic, the trigonometric
enclosures, and the normal integrals. Here a(ω) is raised by 0.03.
"""
from bisect import bisect_right
from fractions import Fraction as Q
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("Run the certificate with Python assertions enabled.")

bounds = run_path(str(Path(__file__).with_name("check-bin-response.py")))
I = bounds["I"]
S = I.S
rho, pi = bounds["rho"], bounds["pi"]
half_normal, gauss_tail = bounds["half_normal"], bounds["gauss_tail"]
k, c = I(".8273"), I(".641")


def panel_values(u):
    a, b2, sin2, h, diag = bounds["spectral_values"](u)
    return a + I(".03"), b2, sin2, h, diag


def spectrum(n):
    # The old proof of -(sinc^2)' <= .55 applies. The atom of the filter's
    # mixing law at 1 now has mass .33 instead of .30.
    second = I(".33") + I("2.56")/6
    assert (I(".55")*pi*rho*rho*second/2).hi < c.lo
    T = base = derivative = variance = odd = even = I(0)
    left = panel_values(I(0))
    for j in range(1, n+1):
        u = I(Q(j, n))
        right = panel_values(u)
        a, b2, sin2, slope, diag = [
            I(min(x.lo, y.lo), max(x.hi, y.hi)) for x, y in zip(left, right)]
        left = right
        T += a*b2
        base += (2*a-a*a)*b2
        panel = I(I(Q(j-1, n)).lo, u.hi)
        derivative += panel*panel*panel*panel*b2
        variance += 4*a*a*sin2
        odd += a*a*b2*slope*slope/4
        even += a*a*b2*diag
    derivative = 2*rho*(I(".33")*left[1]+I("2.56")*derivative/n)
    assert derivative.lo > k.hi
    return tuple(rho*v/n for v in (T, base, variance, odd, even))


