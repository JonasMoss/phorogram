"""Elementary checks for greedy-amise.md. No simulation or fit of P.

Run with Python 3. The synthetic cosine checks verify phase normalization,
not the existence, shape or amplitude of oscillations in greedy risk.
"""
from fractions import Fraction as Q
from math import cos, fsum, log2, pi, sin


def check_witness():
    # Unit trapezoid in greedy-certificate.md, with arbitrary root endpoint
    # shifts and path perturbations up to e. Use rational inequalities.
    e = Q(1, 100000)
    height = Q(6, 100)
    edge = Q(254, 1000)
    lo, hi = 1 - 2*e, 1 + 2*e
    # The actual midpoint lies in the plateau. The actual chord has
    # absolute value at most e, since the template is zero near the ends.
    assert Q(1, 2) - e > edge
    mid = lo**3/16 - 4*(height + 2*e)**2/lo
    # Outside plateau, smaller child width <= edge+e, with this width
    # the bias gain increases in root length and smaller child width.
    outside = hi*(edge + e)*(hi - edge - e)/4
    assert mid > outside
    locked = 4*(height - 2*e)**2/hi
    # Fixed cuts at 1/4, 3/4. All four knot heights are within e of 0.
    quarter = Q(1, 4)
    better = (2*(quarter + e)**3 + Q(1, 8))/12 + 3*(2*e)**2/(quarter - e)
    assert locked - better > Q(5, 10000)
    print("Certified scaled witness gap above", float(Q(5, 10000)))


def check_mixing():
    # The irrational shift is log2(3). The absolute difference before
    # integration is 2|sin(pi*k*shift) sin(2*pi*k*s-pi*k*shift)|.
    m = 16384
    shift = log2(3)
    weights = [1/(1-i/(2*m)) for i in range(m)]
    for k in (1, 2, 7):
        def profile(s):
            return 1 + cos(2*pi*k*s)
        target = 2*abs(sin(pi*k*shift))/pi
        for phase in (0., .37, .9):
            pairs = [(u, phase + log2(u)) for u in weights]
            mean = fsum(u*profile(s) for u, s in pairs)/fsum(weights)
            gain = fsum(u*abs(profile(s)-profile(s-shift))
                        for u, s in pairs)/(2*fsum(weights))
            assert abs(mean-1) < .0001 and abs(gain-target) < .0001
    print("Phase weights and absolute-difference normalization passed")


if __name__ == "__main__":
    check_witness()
    check_mixing()
