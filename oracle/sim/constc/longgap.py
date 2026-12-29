"""Upper bound for the excursion weight on long gaps, §3n.

All mesh endpoints, Taylor remainders and cell averages use Arb balls.
The calculation is called by excursion.py at the same precision as §3b.
"""

from flint import arb

if not __debug__:
    raise RuntimeError("Run without -O to enable all certificate checks.")


def kernel(t, eta):
    """Factor L on the triangle s <= u using coordinates s and 1-u."""
    one = arb(1)
    y = t*arb(2).sqrt()
    k = y*y
    d = eta+t/k
    r = t/(1+t/4)
    T = t**3
    ch, sh = (y/2).cosh(), (y/2).sinh()
    a0 = (1-2*sh/(y*ch))/k
    a1 = (one/12-ch/(2*y*sh)+1/k)/k
    c0 = T*a0-1
    c1 = r-T*r*r*a1
    cs = T*d*d/(y*y.sinh())
    e3 = T*t*t/(6*k)
    e1 = e3-t-T*(2*eta*t/k+t*t/(k*k))

    def bilinear(u, v):
        # b and q1 are odd under reflection. Their terms change sign.
        return (c0*u[0]*v[0]+c1*u[1]*v[1]+cs*u[2]*v[2]+e1*u[3]*v[3]
                -e3*(u[3]*v[4]+u[4]*v[3])-T*(u[0]*v[5]+u[5]*v[0])
                +T*r*(u[1]*v[6]+u[6]*v[1]))

    def basis(s):
        b, p = one/2-s, s*(1-s)
        q0 = d*(1-(y*b).cosh()/ch)/k-t*p/(2*k)
        q1 = d*(b-(y*b).sinh()/(2*sh))/k-t*p*b/(6*k)
        return one, b, (y*s).sinh(), s, s**3, q0, q1

    def second(s):
        b = one/2-s
        return (0, 0, k*(y*s).sinh(), 0, 6*s,
                t/k-d*(y*b).cosh()/ch, t*b/k-d*(y*b).sinh()/(2*sh))

    return bilinear, basis, second


def log_weight(t, m=512):
    """Bound log(f(t) sqrt(1+t/4)) - t using (30) at a single knot."""
    one, pi = arb(1), arb.pi()
    eta = (950+96*t)/1000
    T, k = t**3, 2*t**2
    x = (k+T*eta).sqrt()
    bilinear, basis, second = kernel(t, eta)

    def S(z):
        return (x*z).sinh()/x

    den = S(one)

    def weights(s):
        a, b = S(s), S(1-s)
        sigma = (a*b/den).sqrt()
        if b.is_zero():
            return [sigma]  # last cell never needs the singular factors
        z = a/b
        h = a*(z/den).sqrt()
        return [sigma, h, h*z, h*z*z]

    half = [arb(j*j)/(2*m*m) for j in range(m+1)]
    mesh = half+[1-u for u in reversed(half[:-1])]
    edges = [weights(s) for s in mesh]
    parts = []
    diagonal = arb(0)
    for i, (a, b) in enumerate(zip(mesh, mesh[1:])):
        width, mid = b-a, (a+b)/2
        cell = mid+arb(0, width/2)
        bounds = basis(cell)
        means = [f+arb(0, (width**2*curvature/24).abs_upper())
                 for f, curvature in zip(basis(mid), second(cell))]
        row = []
        for w, left, right in zip(weights(mid), edges[i], edges[i+1]):
            avg = w.union((left+right)/2)
            # The covariance costs at most 1/4 the product of oscillations.
            row.append([width*(u*avg+arb(0, (abs(right-left)*v.rad()/2).abs_upper()))
                        for u, v in zip(means, bounds)])
        parts.append(row)
        sigma_max = edges[i+1 if i < m else i][0]
        diagonal += width**2*3*sigma_max**2*bilinear(bounds, basis(1-cell)).max(0)

    # Strictly ordered cells, in both orders. The reflected factor belongs
    # to the current cell and the prefix contains only earlier cells.
    coefs = [8/pi, 4/(3*pi), 1/(15*pi), 1/(70*pi)]
    prefix = [[arb(0)]*7 for _ in coefs]
    total = arb(0)
    for i, row in enumerate(parts):
        if i:
            other = parts[-i-1]
            for j, p in enumerate(prefix):
                total += 2*coefs[j]*bilinear(p, other[j])
        for j, integrals in enumerate(row):
            prefix[j] = [a+b for a, b in zip(prefix[j], integrals)]

    trace = (x/x.tanh()-1)/(2*x**2)
    assert 1+t/(pi*pi)+t/(1+t/4)/12 < 2*eta
    tail = (3-sum(coefs))*trace*T*eta**2/(pi**2+k)
    value = (x/x.sinh()).log()*3/2+T/2*(3*eta*trace+total+diagonal+tail)
    assert value.is_finite()
    return value.upper()


def integral(cut, airy):
    """Enclose the positive part of the cubic integral up to length 14."""
    knots = [cut]+[arb(i)/32 for i in range(92, 161)]
    assert 0 < cut < knots[1]
    values = [log_weight(t) for t in knots]
    total = arb(0)
    for a, b, left, right in zip(knots, knots[1:], values, values[1:]):
        # The log weight is convex in t^4. Interpolate the upper endpoints.
        slope = (right-left)/(b**4-a**4)
        for i in range(1024):
            t = a+(b-a)*arb(2*i+1, 1)/2048
            bound = (t+left+(t**4-a**4)*slope).exp()/((1+t/4)*t).sqrt()
            total += (b-a)*(t*t-cut*cut)*bound/1024
    for i in range(16384):
        t = 5+9*arb(2*i+1, 1)/32768
        total += 9*(t*t-cut*cut)*airy(t)/(16384*t.sqrt())
    return total/(12*arb.pi())
