# /// script
# requires-python = ">=3.11"
# dependencies = ["scipy==1.17.0"]
# ///
"""Block lengths needed by additive lower bounds in the binary walk.

The optimizer proposes a dual vector and edge flows. The verification
uses integers and does not trust the optimizer's reported objective.
"""

from collections import defaultdict
from fractions import Fraction
import math
from pathlib import Path
import subprocess
import tempfile
import warnings

from scipy.optimize import linprog, OptimizeWarning
from scipy.sparse import coo_matrix


if not __debug__:
    raise RuntimeError("Enable assertions.")

HERE = Path(__file__).resolve().parent
EXPORT = r"""
#define DIAGRAM_LIBRARY
#include "local-diagram.cpp"

template<int m> void output() {
    Grid<m> g;
    auto root=g.solve();
    std::printf("%d %lld %d %lld\n",g.n,(long long)g.D,root.id,(long long)root.off);
    std::set<int> active{root.id};
    for (int t=g.n;t>=1;t--) {
        std::set<int> next;
        for(int id:active) {
            std::printf("%d %d",g.n-t,id);
            for(bool bit:{false,true}) {
                Value z=g.a.child({id,0},t,bit);
                assert(z.id>=0);
                next.insert(z.id);
                std::printf(" %d %lld",z.id,(long long)z.off);
            }
            std::puts("");
        }
        active.swap(next);
    }
}
int main() { output<2>(); output<3>(); }
"""


def diagrams():
    """Export just the reachable states at each depth, in reading order."""
    with tempfile.TemporaryDirectory() as d:
        exe = Path(d, "export")
        subprocess.run(["g++", "-O2", "-std=c++17", "-I", str(HERE), "-x", "c++", "-",
                        "-o", str(exe)], input=EXPORT, text=True, check=True)
        lines = subprocess.check_output([str(exe)], text=True).splitlines()
    results = {}
    for line in lines:
        vals = list(map(int, line.split()))
        if len(vals) == 4:
            n, unit, root, offset = vals
            base = [{} for _ in range(n)]
            results[n // 12] = (unit, root, offset, base)
        else:
            t, state, v0, x0, v1, x1 = vals
            assert state not in base[t]
            base[t][state] = ((v0, x0), (v1, x1))
    return results


def network(root, base, k):
    """Previous k-1 signs accompany the current decision node."""
    memory = (1 << (k - 1)) - 1
    source = {(root, 0): 0}
    edges = []
    credits = 0
    for t, layer in enumerate(base):
        target = {}
        first = len(edges) // 2 + len(source)
        for (state, past), i in source.items():
            assert len(edges) == 2 * i
            for bit, (dest, cost) in enumerate(layer[state]):
                word = 2 * past + bit
                j = -1
                if t < len(base) - 1:
                    j = target.setdefault((dest, word & memory), first + len(target))
                else:
                    assert dest == 0
                edges.append((i, j, credits + past, 2 * bit - 1, cost, t, word))
        source = target
        credits += 1 << min(t, k - 1)
    size = len(edges) // 2
    assert all(i < j < size or j == -1 for i, j, *_ in edges)
    return size, credits, edges


def propose(unit, k, size, credits, edges):
    """Match plus and minus outflow after each observed context."""
    rows, cols, vals, obj = [], [], [], []
    for ix, (i, j, row, sign, cost, _, _) in enumerate(edges):
        rows.extend((i, size + row))
        cols.extend((ix, ix))
        vals.extend((1, sign))
        if j >= 0:
            rows.append(j)
            cols.append(ix)
            vals.append(-1)
        obj.append(cost / unit)
    A = coo_matrix((vals, (rows, cols)), shape=(size + credits, len(edges))).tocsc()
    rhs = [1 << k] + [0] * (size + credits - 1)
    with warnings.catch_warnings():
        warnings.filterwarnings("ignore", message="Unrecognized options.*threads", category=OptimizeWarning)
        sol = linprog(obj, A_eq=A, b_eq=rhs, method="highs", options={"threads": 1})
    if not sol.success:
        raise RuntimeError(sol.message)
    return sol.eqlin.marginals[size:], sol.x


def lower(unit, offset, size, edges, rewards):
    """Subtract signed credits from the costs and run a shortest path."""
    scale = 1 << 20
    prices = [round(float(p) * unit * scale) for p in rewards]
    best = [None] * size
    for i, j, row, sign, cost, _, _ in reversed(edges):
        val = (best[j] if j >= 0 else 0) + cost * scale - sign * prices[row]
        if best[i] is None or best[i] > val:
            best[i] = val
    return Fraction(offset * scale + best[0], unit * scale)


def upper(unit, offset, k, size, edges, flows):
    """Build a feasible integer subflow and bound the cost of completing it."""
    scale = 1 << 36
    cap = [max(0, math.floor(float(u) * scale)) for u in flows]
    # Forward, send no more than received, allowing stranding.
    remaining = [0] * (size + 1)
    remaining[0] = scale << k
    for ix, (i, j, *_) in enumerate(edges):
        v = cap[ix] = min(cap[ix], remaining[i])
        remaining[i] -= v
        remaining[j] += v
    # Backward, follow all flow reaching the sink. The last slot
    # is the sink, so j = -1 selects it.
    kept = remaining[-1]
    demand = [0] * size + [kept]
    cost = kept * offset
    blocks = defaultdict(int)
    for ix in range(len(edges) - 1, -1, -1):
        i, j, _, _, c, t, word = edges[ix]
        v = min(cap[ix], demand[j])
        demand[j] -= v
        demand[i] += v
        cost += v * c
        if t >= k - 1:
            blocks[t, word] += v
    assert demand[0] == kept and not any(demand[1:])
    full = max(scale, max(blocks.values())) << k
    assert 0 <= kept <= full
    # No bin can cost more than 1.9^2/3 + m/1.9 < 3 per unit.
    return Fraction(cost + 3 * unit * (full - kept), full * unit)


def check():
    data = diagrams()
    print("m k nodes lower upper in millionths")
    for m, k, expected in [
        (2, 3, 788007),
        (2, 4, 860874),
        (3, 6, 788010),
        (3, 7, 812877),
        (3, 8, 827065),
    ]:
        unit, root, offset, base = data[m]
        assert len(base) == 12 * m
        size, credits, edges = network(root, base, k)
        rewards, flows = propose(unit, k, size, credits, edges)
        low = lower(unit, offset, size, edges, rewards)
        high = upper(unit, offset, k, size, edges, flows)
        a = math.floor(10**6 * low)
        b = math.ceil(10**6 * high)
        print(m, k, size, a, b, flush=True)
        assert low <= high and a == expected and b == expected + 1
        # r_* cubed equals 9/16.
        if (m, k) in ((2, 4), (3, 8)):
            assert 16 * a**3 > 9 * 10**18
        else:
            assert 16 * b**3 < 9 * 10**18


if __name__ == "__main__":
    check()
