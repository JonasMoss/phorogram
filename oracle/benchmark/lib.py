"""Helpers for the files in series/. Each of them defines rows(), which yields the results of row(...) and use(...)."""
import numpy as np
from parts import Density, INF
from tags import Table, tags, RULES
from curves import NS, LIMIT, study

PLACE = 2**-.5            # the default place of a feature
SIDE = 5 / 7              # the place of a one-sided pole inside [0,1]


def row(id, problem_series, value, density, why, role='series', breaks=None, special=False):
    """one density of a problem. `value` is the value of the factor. role: series, control, near miss or composite.
    A near miss names in `breaks` the one condition it breaks. special=True: never averaged"""
    assert role in ('series', 'control', 'near miss', 'composite') and (role == 'near miss') == (breaks is not None)
    return dict(id=id, series=problem_series, value=value, density=density, why=why, role=role, breaks=breaks, special=special)


def use(id, problem_series, value, role='series', breaks=None):
    "a density that another file defines"
    return dict(id=id, series=problem_series, value=value, density=None, why=None, role=role, breaks=breaks, special=False)


def solve(make, number, target, lo, hi, tol=1e-6):
    """the density make(a) with number(make(a)) = target. number is a key of tags(), or a function of the density. a runs
    from lo to hi, both positive, and number has to be monotone in between"""
    f = (lambda m: tags(m)[number]) if isinstance(number, str) else number
    u, v = np.log(lo), np.log(hi); a, b = f(make(lo)), f(make(hi))
    if not min(a, b) <= target <= max(a, b): raise ValueError(f'target {target} is not between {a:.4g} and {b:.4g}')
    for _ in range(60):
        w = (u + v) / 2; y = f(make(np.exp(w)))
        if abs(y / target - 1) < tol: break
        if (y < target) == (a < b): u = w
        else: v = w
    return make(float(np.exp(w)))


def ramp(b=1.): return [1., 'lines', dict(x=[0., 1.], left=[1 - b / 2, 1 + b / 2])]
