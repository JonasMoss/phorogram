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


# Keep the component of the odd quadratic form along the linear term.
def odd_projection(n, odd):
    # p(j*Omega/(2*n)) for 0 <= j <= 2*n, via duplication.
    plow, phigh = [], []
    mass, slope, weight = [], [], []
    for i in range(2*n+1):
        a, b2, _, h, diag = panel_values(I(Q(i, 2*n)))
        x = pi*rho*I(Q(i, 4*n))
        p2 = 2*(I(1)/b2-x*x-diag)-1
        plow.append(p2.lo)
        phigh.append(p2.hi)
        if i % 2 == 0:
            r = rho*a*a*b2/n
            if i:
                mass.append(I(r.lo, prev.hi))
                slope.append(I(last.lo, h.hi)/2)
                weight.append(mass[-1]*slope[-1])
            prev, last = r, h
    # K(x,y) = (p(x-y)-p(x+y))/2 is increasing in both variables.
    # Use integer products until the end of each row.
    lower, upper = I(0), I(0)
    frob = 0
    assert min(w.lo for w in weight) >= 0
    for i in range(n):
        a = sum(w.lo*(plow[abs(i-j)]-phigh[i+j]) for j, w in enumerate(weight))
        b = sum(w.hi*(phigh[abs(i-j)]-plow[i+j+2]) for j, w in enumerate(weight))
        # Upper-right endpoint for the nonnegative even kernel.
        frob += mass[i].hi*sum(w.hi*(2*phigh[i+1]*phigh[j+1]-
                        S*(plow[abs(i-j)]+plow[i+j+2]))**2 for j, w in enumerate(mass))
        inner = I(a//(2*S), -((-b)//(2*S)))
        lower += inner*weight[i]
        diff = inner-I(".3039")*slope[i]
        upper += mass[i]*diff*diff
    D, sigma2 = lower/odd, upper/odd
    return D, sigma2.sqrt(), I(Q(frob, 4*S**6)).sqrt()


def projected_cost(t, T, even, odd, D, sigma, M, weights, rate, end):
    # Enlarge sigma by conditional convexity and round D down.
    # Integrate the positive part against the product of linear hat functions.
    # For each y,z only a tail of the x^2, w^2 grid contributes.
    assert M.hi < even.hi < 2*M.hi
    vals = sorted((M.hi*i*i+(even.hi-M.hi)*j*j, 4*wi.hi*wj.hi)
                  for i, wi in enumerate(weights) for j, wj in enumerate(weights))
    xs = [-(-v//(rate*rate)) for v, _ in vals]
    tail = [0]*(len(xs)+1)
    second = [0]*(len(xs)+1)
    for i in reversed(range(len(xs))):
        tail[i] = tail[i+1]+vals[i][1]
        second[i] = second[i+1]+vals[i][1]*xs[i]
    signs = [(j, weights[abs(j)].hi*(2 if j == 0 else 1))
             for j in range(-end*rate, end*rate+1)]
    total = 0
    for j, wj in signs:
        y = I(Q(j, rate))
        row = 2*T-k-t*t/6-2*t*odd.sqrt()*y-I(D.lo, D.lo)*y*y
        mult = -2*I(sigma.hi, sigma.hi)*y/rate
        for l, wl in signs:
            c0 = (row+mult*l).hi
            i = bisect_right(xs, -c0)
            total += wj*wl*(tail[i]*c0+second[i])
    cost = I(Q(total, S**5))+I(D.lo, D.lo)/(4*rate*rate)
    # Off the cube, integrand <= 2*(1+x*x+w*w+y*y+z*z).
    assert (2*T-k).hi < S and even.hi < S and sigma.hi < S
    assert (2*t*odd.sqrt()).hi < 2*S and D.lo > 0
    e, f = gauss_tail(Q(end))
    return cost+8*(5*f+end*e)/half_normal


def projected_check():
    T, base, variance, odd, even = spectrum(16384)
    D, sigma, M = odd_projection(1536, odd)
    assert base.lo > I(".74233").hi and T.hi < I(".67685").lo
    assert variance.hi < I("1.14").lo and odd.hi < I(".04358").lo
    assert even.hi < I(".19435").lo and M.hi < I(".16674").lo
    assert D.lo > I(".3019").hi and sigma.hi < I(".03934").lo
    rate, end = 32, 6
    weights = bounds["hat_weights"](rate, end)
    for floor, target, first, second in [
        ("2.546", ".8256", ".01351", ".00200"),
        ("2.55", ".8270", ".01326", ".00194"),
        ("2.56", ".8304", ".01267", ".00182"),
    ]:
        d = I(floor)
        t = (d*d*d).sqrt()
        cost = projected_cost(t, T, even, odd, D, sigma, M, weights, rate, end)
        sd = variance.sqrt()
        z = Q(((t-2*c.sqrt())/sd).lo*1000//S, 1000)
        e, f = gauss_tail(z)
        # Monotonicity of T halves the slope of the ramp for shortfalls.
        extra = k/c.sqrt()*sd*(e-I(z)*f)/(4*half_normal)
        risk = (d*d*d/12+base-cost-extra)/d
        print("Projected bound: floor, charges and lower risk in millionths",
              floor, -(-cost.hi*10**6//S), -(-extra.hi*10**6//S), risk.lo*10**6//S)
        assert cost.hi < I(first).lo and extra.hi < I(second).lo
        assert risk.lo > I(target).hi


projected_check()
