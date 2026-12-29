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


def cost(record, z, rms, cells):
    t = record[0][2]
    # Direct integration in duration coordinates, including the cross
    # products between all pairs of pieces and the derivative energy.
    def mean(i, u):
        a, b, _ = cells[i]
        return parabola(record, z, u)[0]+MEAN*sqrt(b-a)
    result = 0
    for i, (a, b, _) in enumerate(cells):
        d = b-a
        cur = max(y for (l, _, r), y in zip(record, z) if l <= a and b <= r)
        result += cur*MEAN*d**1.5
        for u, w in nodes(a,b):
            height = mean(i,u)
            slope = parabola(record, rms, u)[1]
            result += w*(height**2+d*VAR+slope**2/2)
            for k in range(i+1):
                c, e, _ = cells[k]
                for s, weight in nodes(c, min(u,e)):
                    moment = height*mean(k,s)+(d*VAR if i == k else 0)
                    result += w*weight*(2+s)*(2+t-u)*moment/(4+t)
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


def parabola_integral(panels):
    """One split with zero excursion remainder, on 0 <= a,b <= 1/2."""

    def grid(end):
        return [pair for k in range(panels)
                for pair in nodes(end*k/panels, end*(k+1)/panels)]

    # P = z Q on the entire interval. Integrating the polynomials in
    # (27) gives W = z^2 (t^3/24 + t^5/120 + t^6/288 + 17t^7/40320).
    lengths = [(x*x, 2*x*x*w) for x, w in grid(sqrt(0.5))]
    slopes = grid(2)
    total = 0.0
    for a, wa in lengths:
        for b, wb in lengths:
            t = a+b
            charge = t**3/24+t**5/120+t**6/288+17*t**7/40320
            noise = 1+(t*t+a*b)/12
            gain = sum(w*exp(-z*z*charge)*(343/64-(z*noise)**2) for z, w in slopes)
            total += wa*wb*t*exp(t)*gain/sqrt(1+t/4)
    return total


def parabola_cells(steps):
    # Zero moments switch off the random terms, area reduction and entropy.
    # All terminal length cells have positive width and use the real tables.
    from flint import ctx
    with ctx.workprec(120):
        data = ('0 '*9+'0\n')*1025
        for n in steps:
            assert 2**19 % n == 0
            data += f'1 {n} 1 {n}\n'
            delta = 2**19//n
            for j in range(n):
                row = chain.length_cell(j*delta, (j+1)*delta, 3)
                data += ' '.join(map(str, row))+'\n'
            # The detached mesh is consumed but unused at depth one.
            data += ' '.join(map(str, chain.length_cell(0, 2**19, 1)))+'\n'
        return data


class TestChain(TestCase):
    def test_finite_width_cells(self):
        # With zero remainders the whole integrand is explicit. This
        # exercises the averaged lengths and curvatures together, including
        # the first cells at length zero. The reference is numerical only.
        reference = parabola_integral(12)
        self.assertAlmostEqual(parabola_integral(8), reference, delta=2e-12)
        steps = [4, 8, 16, 32, 64]
        sums = chain.run(parabola_cells(steps))
        self.assertEqual(len(sums), len(steps))
        previous = 0
        for n, raw in zip(steps, sums):
            with self.subTest(n=n):
                self.assertLess(previous, raw/2**38)
                self.assertLess(raw/2**38, reference)
                previous = raw/2**38
        self.assertGreater(previous, 0.9999*reference)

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
            chain.combine([2**42]*5, CUBIC, chain.NOISE)

    def test_incomplete_or_short_receipt(self):
        with self.assertRaises(ValueError):
            chain.combine([1,2,3], chain.CHAIN_CUBIC, chain.NOISE)
        with redirect_stdout(StringIO()), self.assertRaisesRegex(AssertionError, "depth 4"):
            chain.combine([2**42]*3+[1, 2**42], chain.CHAIN_CUBIC, chain.NOISE)


if __name__ == '__main__':
    main()
