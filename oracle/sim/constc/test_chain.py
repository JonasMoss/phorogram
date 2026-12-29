# /// script
# requires-python = ">=3.10"
# dependencies = ["python-flint==0.9.0"]
# ///
"""Cross-check the chain integrator on synthetic moments. No certificate inputs."""
from contextlib import redirect_stdout
from io import StringIO
from itertools import combinations_with_replacement, groupby, product
from math import exp, factorial, prod, sqrt
from unittest import TestCase, main

import chain


# For this test only, replace unit excursions by random constant paths.
MEAN, VAR = 0.5, 1/64
SECOND = MEAN**2+VAR
TERMINAL = (0.25, 0.625)
DETACHED = (0.0625, 0.375)
BINS = 4


def synthetic():
    # Concentrate each length at the top of its interval. All power
    # means then agree. The synthetic data still exercise the corner test.
    def lengths(sizes):
        lo = 0
        for d in sizes:
            yield [lo, d, 1, d, d, d, 0]+[d]*8
            lo = d

    def line(row):
        return ' '.join(str(round(x*2**46)) for x in row)+'\n'

    moment = [MEAN, MEAN/6, MEAN/30, SECOND, 2*SECOND/3, SECOND/12, VAR, SECOND, 0, sqrt(VAR)]
    text = line(moment)*1025
    for j in range(1, 5):
        text += f'{j} 2 2 {BINS}\n'
        text += ''.join(map(line, lengths(TERMINAL)))
        text += ''.join(map(line, lengths(DETACHED)))
    return text


# Four-point Gauss rule, exact through degree seven. Use it on triangles
# for the pair integral so there is no diagonal singularity.
def nodes(a, b):
    for sign in (1, -1):
        x = sqrt((3+sign*2*sqrt(6/5))/7)
        weight = (b-a)*(18-sign*sqrt(30))/72
        for y in (x, -x):
            yield (a+b+y*(b-a))/2, weight


def ordered(j):
    step = 2/BINS
    for indices in combinations_with_replacement(range(BINS), j):
        volume = step**j
        rms, high = [], []
        for index, group in groupby(indices):
            r = len(list(group))
            volume /= factorial(r)
            for k in range(1, r+1):
                mean = k/(r+1)
                var = mean*(1-mean)/(r+2)
                rms.append(step*sqrt((index+mean)**2+var))
                high.append(step*(index+1))
        yield rms, high, volume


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


def cost(record, z, cells):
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
            slope = parabola(record, z, u)[1]
            result += w*(height**2+d*VAR+slope**2/2)
            for k in range(i+1):
                c, e, _ = cells[k]
                for s, weight in nodes(c, min(u,e)):
                    moment = height*mean(k,s)+(d*VAR if i == k else 0)
                    result += w*weight*(2+s)*(2+t-u)*moment/(4+t)
    return result


def direct(j):
    result = 0
    for direction in product([False, True], repeat=j-1):
        if direction and not direction[0]:
            continue
        meshes = [TERMINAL, TERMINAL]
        for right in reversed(direction):
            meshes.insert(len(meshes) if right else 0, DETACHED)
        for pieces in product(*meshes):
            cells = [(sum(pieces[:i]), sum(pieces[:i+1]), 0 if d == mesh[0] else mesh[0])
                     for i, (d,mesh) in enumerate(zip(pieces,meshes))]
            record = intervals(direction, pieces)
            t = sum(pieces)
            factor = prod(r-l for l, _, r in record[1:])*(record[-1][2]-record[-1][0])
            for z, high, volume in ordered(j):
                for k in range(1,j+1):
                    m, var = moments(record[:k], cells)
                    value = noise(record[:k], (z if k == j else high)[:k])
                    if k == j:
                        m -= reduction(direction, cells, high, record[-1][2]-record[-1][0])
                    profit = 343/64-(value+m)**2-var
                    if profit <= 0:
                        break
                else:
                    result += factor*volume*profit*exp(t-cost(record,z,cells))/sqrt(1+t/4)
    return result


class TestChain(TestCase):
    def test_polynomial_integrals(self):
        sums = chain.run(synthetic())
        self.assertEqual(len(sums), 4)
        for j, raw in enumerate(sums, 1):
            reference = direct(j)
            self.assertLess(raw/2**38, reference)
            self.assertGreater(raw/2**38, reference*(1-1e-5))

    def test_weaker_cubic_is_insufficient(self):
        from bound import CUBIC
        with redirect_stdout(StringIO()), self.assertRaisesRegex(AssertionError, "rounded savings"):
            chain.combine([2**42]*4, CUBIC, chain.NOISE)

    def test_incomplete_or_short_receipt(self):
        with self.assertRaises(ValueError):
            chain.combine([1,2,3], chain.CHAIN_CUBIC, chain.NOISE)
        with redirect_stdout(StringIO()), self.assertRaisesRegex(AssertionError, "depth 4"):
            chain.combine([2**42]*3+[1], chain.CHAIN_CUBIC, chain.NOISE)


if __name__ == '__main__':
    main()
