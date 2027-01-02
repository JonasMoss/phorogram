# /// script
# requires-python = ">=3.10"
# dependencies = ["python-flint==0.9.0"]
# ///
"""Cross-check the moment tables and chain integrator. No certificate inputs."""
from contextlib import redirect_stdout
from io import StringIO
from itertools import combinations_with_replacement, groupby, product
from math import exp, factorial, prod, sqrt
from unittest import TestCase, main
from unittest.mock import patch
import subprocess

import chain


# For this test only, replace unit excursions by random constant paths.
MEAN, VAR = 0.5, 1/64
SECOND = MEAN**2+VAR
TERMINAL = (0.25, 0.625)
DETACHED = (0.0625, 0.375)
BINS = 4


def sizes(j):
    # One box per length at depth five keeps this direct test small.
    return (TERMINAL, DETACHED) if j < 5 else (TERMINAL[:1], DETACHED[1:])


def synthetic():
    # Concentrate each length at the top of its interval. All power
    # means then agree. The synthetic data still exercise the corner test.
    def lengths(sizes):
        lo = 0
        for d in sizes:
            factors = [0, d*d, sqrt(d)]*2
            yield [lo, d, 1, d, d, d, 0]+[d]*5+factors+[d]*5
            lo = d

    def line(row):
        return ' '.join(str(round(x*2**46)) for x in row)+'\n'

    moment = [MEAN, MEAN/6, MEAN/30, SECOND, 2*SECOND/3, SECOND/12, VAR, SECOND, 0, sqrt(VAR)]
    text = line(moment)*1025
    for j in range(1, 6):
        a, b = sizes(j)
        text += f'{j} {len(a)} {len(b)} {BINS}\n'
        text += ''.join(map(line, lengths(a)))
        text += ''.join(map(line, lengths(b)))
    return text


# Four-point Gauss rule, exact through degree seven. Use it on triangles
# for the pair integral so there is no diagonal singularity.
def nodes(a, b):
    for sign in (1, -1):
        x = sqrt((3+sign*2*sqrt(6/5))/7)
        weight = (b-a)*(18-sign*sqrt(30))/72
        for y in (x, -x):
            yield (a+b+y*(b-a))/2, weight


def radial_products(x, n):
    """Numerical check only. Integrate the exact two-radius mean on s < u."""
    from math import asin, cos, pi, sin, sinh

    # s = sin^2(a), u = s + (1-s)sin^2(b) removes endpoint square roots.
    grid = [(sin(a)**2, 2*sin(a)*cos(a)*w) for i in range(n)
            for a, w in nodes(i*pi/(2*n), (i+1)*pi/(2*n))]

    def S(t):
        return sinh(x*t)/x if x else t

    def sigma(t):
        return sqrt(S(t)*S(1-t)/S(1))

    for s, w in grid:
        sd = sigma(s)
        for y, v in grid:
            u = s+(1-s)*y
            scale = sd*sigma(u)
            r = min(1, S(s)*S(1-u)/S(1)/scale)
            pair = 2*scale*((1+2*r*r)*asin(r)/r+3*sqrt(1-r*r))/pi
            yield s, u, 2*w*v*(1-s)*pair, w*v*sd*sqrt(8/pi)


def radial_moments(x, n):
    A = B = G = R = mean = 0
    for s, u, mass, marginal in radial_products(x, n):
        A += mass
        B += mass*(1+s-u)
        G += mass*s*(1-u)
        R += mass*4*s*u
        mean += marginal
    return A, B, G, R, sqrt(A-mean*mean)


def ordered(j):
    step = 2/BINS
    for indices in combinations_with_replacement(range(BINS), j):
        volume = step**j
        means, rms, high = [], [], []
        for index, group in groupby(indices):
            r = len(list(group))
            volume /= factorial(r)
            for k in range(1, r+1):
                mean = k/(r+1)
                var = mean*(1-mean)/(r+2)
                means.append(step*(index+mean))
                rms.append(step*sqrt((index+mean)**2+var))
                high.append(step*(index+1))
        yield means, rms, high, volume


def intervals(directions, pieces):
    # Peel one end from the outside in, recording the absolute cut times.
    lengths = list(pieces)
    l, r = 0, sum(lengths)
    records = []
    for right in directions:
        x = r-lengths.pop() if right else l+lengths.pop(0)
        records.append((l, x, r))
        if right:
            r = x
        else:
            l = x
    return records+[(l, l+lengths[0], r)]


def parabola(record, z, t):
    total, grad, old = 0, 0, 0
    for (l, _, r), new in zip(record, z):
        if l <= t <= r:
            total += (new-old)*(t-l)*(r-t)/2
            grad += (new-old)*(l+r-2*t)/2
        old = new
    return total, grad


def noise(record, z):
    l, x, r = record[-1]
    value = z[-1]
    for u, v in [(l, x), (r, x)]:
        value += sum(2*abs(s-u)*w*parabola(record, z, s)[0]/abs(v-u)/(r-l)
                     for s, w in nodes(min(u,v), max(u,v)))
    return value


def moments(record, cells):
    l, x, r = record[-1]
    def limits(u, v):
        lo = sum(low for a, b, low in cells if u <= a and b <= v)
        return lo, v-u
    corners = [(a,b) for a,b in product(limits(l,x), limits(x,r)) if a+b]
    m = MEAN*max((a**1.5+b**1.5)/(a+b) for a,b in corners)
    var = VAR*max((a**3+b**3)/(a+b)**2 for a,b in corners)
    return m, var


def reduction(direction, cells, high, upper_width):
    # Rebuild the lower endpoint chain. Integrate each parabola in the
    # force and take the smaller of its two endpoint contributions.
    low = [v-2/BINS for v in high]
    record = intervals(direction, [c for _, _, c in cells])
    l, cut, r = record[-1]
    common = 3*((cut-l)**1.5+(r-cut)**1.5)/64
    result = 0
    for end in [l, r]:
        force = common+low[-1]
        old = 0
        for (a, _, b), z in zip(record, low):
            def arc(t):
                return (z-old)*(t-a)*(b-t)/2
            area = sum(w*arc(s) for s, w in nodes(a,b))
            force += arc(cut)+min(arc(cut), arc(end))+4*area/(4+cells[-1][1])
            old = z
        scale = abs(cut-end)**1.5
        change = force*scale*VAR/(1+force*scale*sqrt(VAR))
        result += scale*min(MEAN-3/8, change)/upper_width
    return result


def cost(record, z, rms, cells, *, pure=False):
    t = record[0][2]
    mu, var = (0, 0) if pure else (MEAN, VAR)
    # Direct integration in duration coordinates, including the cross
    # products between all pairs of pieces and the derivative energy.
    def mean(i, u):
        a, b, _ = cells[i]
        return parabola(record, z, u)[0]+mu*sqrt(b-a)
    result = 0
    for i, (a, b, _) in enumerate(cells):
        d = b-a
        cur = max(y for (l, _, r), y in zip(record, z) if l <= a and b <= r)
        result += cur*mu*d**1.5
        for u, w in nodes(a,b):
            height = mean(i,u)
            slope = parabola(record, rms, u)[1]
            result += w*(height**2+d*var+slope**2/2)
            for k in range(i+1):
                c, e, _ = cells[k]
                for s, weight in nodes(c, min(u,e)):
                    moment = height*mean(k,s)+(d*var if i == k else 0)
                    result += w*weight*(2+s)*(2+t-u)*moment/(4+t)
    if pure:
        return result  # fixed curvatures, no cell variance allowance
    # Uniform bound on the curvature variances. Integrate Q^2 and
    # (integral Q)^2 directly for the allowance on the two penalties.
    Q = lambda s: s*(t-s)/2
    area = sum(w*Q(s) for s, w in nodes(0,t))
    square = sum(w*Q(s)**2 for s, w in nodes(0,t))
    return result+(square+(4+t)*area**2/8)/(3*BINS**2)


def direct(j):
    result = 0
    for direction in product([False, True], repeat=j-1):
        if direction and not direction[0]:
            continue
        a, b = sizes(j)
        meshes = [a, a]
        for right in reversed(direction):
            meshes.insert(len(meshes) if right else 0, b)
        for pieces in product(*meshes):
            cells = [(sum(pieces[:i]), sum(pieces[:i+1]), 0 if d == mesh[0] else mesh[0])
                     for i, (d,mesh) in enumerate(zip(pieces,meshes))]
            record = intervals(direction, pieces)
            t = sum(pieces)
            factor = prod(r-l for l, _, r in record[1:])*(record[-1][2]-record[-1][0])
            for z, rms, high, volume in ordered(j):
                for k in range(1,j+1):
                    m, var = moments(record[:k], cells)
                    value = noise(record[:k], (z if k == j else high)[:k])
                    if k == j:
                        var += noise(record, [1]*j)**2/(3*BINS**2)
                        m -= reduction(direction, cells, high, record[-1][2]-record[-1][0])
                    profit = 343/64-(value+m)**2-var
                    if profit <= 0:
                        break
                else:
                    result += factor*volume*profit*exp(t-cost(record,z,rms,cells))/sqrt(1+t/4)
    return result


def grid(end, panels):
    return [pair for k in range(panels)
            for pair in nodes(end*k/panels, end*(k+1)/panels)]


def parabola_integral(panels):
    """One split with zero excursion remainder, on 0 <= a,b <= 1/2."""
    # P = z Q on the entire interval. Integrating the polynomials in
    # (27) gives W = z^2 (t^3/24 + t^5/120 + t^6/288 + 17t^7/40320).
    lengths = [(x*x, 2*x*x*w) for x, w in grid(sqrt(0.5), panels)]
    slopes = grid(2, panels)
    total = 0.0
    for a, wa in lengths:
        for b, wb in lengths:
            t = a+b
            charge = t**3/24+t**5/120+t**6/288+17*t**7/40320
            noise = 1+(t*t+a*b)/12
            gain = sum(w*exp(-z*z*charge)*(343/64-(z*noise)**2) for z, w in slopes)
            total += wa*wb*t*exp(t)*gain/sqrt(1+t/4)
    return total


def nested_integral(panels):
    """Two nested splits with zero remainder and a,b,c in [0,1/4]."""
    # Integrate in square roots of lengths. Detach c on the right at
    # the first split, leaving the two final children of lengths a,b.
    lengths = [(x*x, 2*w) for x, w in grid(0.5, panels)]
    slopes = [(x*y, y, y*v*w) for x, v in grid(1, panels)
              for y, w in grid(2, panels)]  # 0 < z1 < z2 < 2
    total = 0.
    for (a, wa), (b, wb), (c, wc) in product(lengths, repeat=3):
        d, t = a+b, a+b+c
        record = [(0, d, t), (0, a, d)]
        cells = [(0, a, 0), (a, d, 0), (d, t, 0)]

        # W is quadratic in z1,z2. Evaluate it on the two coordinate
        # axes and their sum by integrating the piecewise polynomials.
        def W(z):
            return cost(record, z, z, cells, pure=True)

        p, q = W([1,0]), W([0,1])
        r = W([1,1])-p-q
        u, v = noise(record, [1,0]), noise(record, [0,1])
        assert max(noise(record[:1], [2]), 2*(u+v))**2 < 343/64
        gain = sum(w*exp(-p*x*x-q*y*y-r*x*y)*(343/64-(u*x+v*y)**2)
                   for x, y, w in slopes)
        total += wa*wb*wc*a*b*d*d*exp(t)*gain/sqrt(1+t/4)
    return total


def parabola_cells(steps):
    # Zero moments switch off the random terms, area reduction and entropy.
    # Use the real length tables, including the detached piece at depth two.
    from flint import ctx
    with ctx.workprec(120):
        data = ('0 '*9+'0\n')*1025
        for depth, n in steps:
            end = 2**(20-depth)
            assert end % n == 0
            m = n if depth == 2 else 1
            data += f'{depth} {n} {m} {n}\n'
            for count, alpha in ((n,3), (m,1)):
                delta = end//count
                for j in range(count):
                    row = chain.length_cell(j*delta, (j+1)*delta, alpha)
                    data += ' '.join(map(str, row))+'\n'
        return data


class TestChain(TestCase):
    def test_finite_width_cells(self):
        # With zero remainders the whole integrand is explicit. This
        # exercises the averaged lengths and curvatures together, including
        # the first cells at length zero. The reference is numerical only.
        reference = {1: parabola_integral(12), 2: nested_integral(3)}
        self.assertAlmostEqual(parabola_integral(8), reference[1], delta=2e-12)
        self.assertAlmostEqual(nested_integral(2), reference[2], delta=1e-10)
        steps = [(1, n) for n in (4, 8, 16, 32, 64)]
        steps += [(2, n) for n in (4, 8, 16, 32)]
        sums = chain.run(parabola_cells(steps))
        self.assertEqual(len(sums), len(steps))
        previous = {1: 0, 2: 0}
        for (depth, n), raw in zip(steps, sums):
            with self.subTest(depth=depth, n=n):
                self.assertLess(previous[depth], raw/2**38)
                self.assertLess(raw/2**38, reference[depth])
                previous[depth] = raw/2**38
        self.assertGreater(previous[1], 0.9999*reference[1])
        self.assertGreater(previous[2], 0.9994*reference[2])

    def test_polynomial_integrals(self):
        sums = chain.run(synthetic())
        self.assertEqual(len(sums), 5)
        for j, raw in enumerate(sums, 1):
            reference = direct(j)
            self.assertLess(raw/2**38, reference)
            self.assertGreater(raw/2**38, reference*(1-1e-5))

    def test_excursion_moments(self):
        from flint import arb, ctx
        with ctx.workprec(120):
            half = [arb(j*j)/(2*80**2) for j in range(81)]
            mesh = half+[1-s for s in reversed(half[:-1])]
            for x in (0, 1.5, 5.5):
                values = radial_moments(x, 32)
                if x == 0:
                    self.assertAlmostEqual(values[0], 5/12, delta=5e-13)
                for a, b in zip(values, radial_moments(x, 16)):
                    self.assertAlmostEqual(a, b, delta=1e-8)
                for a, b in zip(values[:4], chain.moment_bounds(arb(x), mesh, True)):
                    self.assertLess(a, float(b))
                    self.assertAlmostEqual(a, float(b), delta=0.001)
                sd = float(chain.area_sd(arb(x), mesh))
                self.assertLess(sd, values[-1])
                self.assertAlmostEqual(sd, values[-1], delta=0.001)

    def test_odd_variance(self):
        # Integrate the signed two-radius moment on the whole square.
        # Undo the Jensen allowance to isolate the reflection estimate.
        from math import pi, tanh
        from flint import arb, ctx
        from excursion import variance_bound
        with ctx.workprec(100):
            for t in (0.125, 1, 2.5, 4):
                x = sqrt(2)*t
                def direct(n):
                    return sum((0.5-s)*(0.5-u)*w for s,u,w,_ in radial_products(x,n))
                reference = direct(32)
                self.assertAlmostEqual(direct(16), reference, delta=1e-12)
                trace = (x/tanh(x)-1)/(2*x*x)
                allowance = exp(t**4*(3-8/pi)*trace/(16*pi*pi))
                upper = float(variance_bound(arb(t), arb(t), 256))/allowance
                self.assertLess(reference, upper)
                self.assertLess(upper, 1.001*reference)

    def test_length_coefficients(self):
        # Directly integrate the monomials in the square-root coordinate.
        # Use all products of the allowed powers on the two path factors.
        from flint import ctx
        with ctx.workprec(120):
            for alpha in (1, 3):
                for start, end in ((0, 1/4), (1/4, 1), (1, 1.25)):
                    row = chain.length_cell(round(start*2**20), round(end*2**20), alpha)
                    vals = [v/2**46 for v in row]

                    def moment(k):
                        a, b = sqrt(start), sqrt(end)
                        def integral(n):
                            return (b**n-a**n)/n
                        return integral(k+alpha)/integral(alpha)

                    for r in (1, 2):
                        i = 12+3*(r-1)
                        x = vals[7 if r == 1 else 9]
                        factors = {0: 1, 1: vals[i+2], 2: x+vals[i], 4: vals[i+1]}
                        if r == 2:
                            factors[3] = vals[18]*factors[1]
                            factors[6] = vals[18]*factors[4]
                        scale = vals[4] if r == 1 else vals[7]**2
                        for a, b in product(factors, repeat=2):
                            bound = scale*factors[a]*factors[b]
                            self.assertGreaterEqual(bound*(1+1e-13), moment(2*r+a+b))

    def test_failed_integrator_after_output(self):
        with patch.object(chain, "compile_integrator"), patch("subprocess.Popen") as launch:
            process = launch.return_value.__enter__.return_value
            process.stdout = StringIO("1234\n"*5)
            process.wait.return_value = process.returncode = 1
            with self.assertRaises(subprocess.CalledProcessError):
                chain.run("")

    def test_weaker_cubic_is_insufficient(self):
        from bound import CUBIC
        with redirect_stdout(StringIO()), self.assertRaisesRegex(AssertionError, "rounded savings"):
            chain.combine([2**42]*5, CUBIC, chain.CHAIN_NOISE)

    def test_weaker_noise_is_insufficient(self):
        from bound import NOISE
        with redirect_stdout(StringIO()), self.assertRaisesRegex(AssertionError, "rounded savings"):
            chain.combine([2**42]*5, chain.CHAIN_CUBIC, NOISE)

    def test_incomplete_or_short_receipt(self):
        with self.assertRaises(ValueError):
            chain.combine([1,2,3], chain.CHAIN_CUBIC, chain.CHAIN_NOISE)
        with redirect_stdout(StringIO()), self.assertRaisesRegex(AssertionError, "depth 4"):
            chain.combine([2**42]*3+[1, 2**42], chain.CHAIN_CUBIC, chain.CHAIN_NOISE)


if __name__ == '__main__':
    main()
