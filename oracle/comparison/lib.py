"""The rules of the comparison from Python. By an AI agent.

    from lib import fit, NAMES
    edges, heights = fit(17, x, 'I')        # rule 17 on the sample x in [0,1]. None if the rule fails
"""
import ctypes, os, subprocess, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [os.path.join(HERE, '../../forest/sim'), os.path.join(HERE, '../benchmark')]
FLAGS = '-O3 -march=native -mprefer-vector-width=512 -ffast-math -std=c++17 -shared -fPIC'.split()
NAMES = {1: 'Freedman-Diaconis', 2: 'Cross-validation', 3: 'AIC', 4: 'Birge-Rozenholc', 5: 'Spline picks the number', 6: 'RMG, free', 7: 'RMG, equal or free', 8: 'Bayesian blocks',
         9: 'Random irregular', 10: 'Least width, AIC price', 11: 'Least width, spline picks', 12: 'Taut string, fixed tube', 13: 'Taut string, pmden', 14: 'CART, pruned', 15: 'CART, stopped',
         16: 'Dyadic tree, pruned', 17: 'Smooth pilot', 18: 'Average of trees', 19: 'Shifted histogram', 20: 'Learned forest', 101: 'Best partition', 102: 'Best equal bins'}
PAR = {10: (.4, 2.), 11: (.4,), 12: (1.,), 16: (6., 2.), 18: (.9, 16., .01)}         # the constants of our own rules
DOM = {'I': 0, 'H': 1, 'R': 2}


def build():
    so, src = os.path.join(HERE, 'rules.so'), [os.path.join(HERE, p) for p in ('rules.cpp', 'pmden.hpp', '../sim/treepilot/pilot.hpp')]
    if not os.path.exists(so) or any(os.path.getmtime(p) > os.path.getmtime(so) for p in src): subprocess.run(['g++', *FLAGS, src[0], '-o', so], check=True)
    return ctypes.CDLL(so)


LIB = build(); P = ctypes.c_void_p; BUF = [np.empty(4_000_000) for _ in range(2)]; ptr = lambda a: a.ctypes.data_as(P)


def fit(rule, x, domain, par=None, table=None):
    "x is sorted. table: points t, values F(t) of the distribution function and the number of natural lengths left of t, for the two references that know f. The points are the candidate cuts of rule 101"
    if rule == 20:
        import learn
        a, b = {'I': (0., 1.), 'H': (0., x[-1]), 'R': (x[0], x[-1])}[domain]
        e, h = learn.fit(np.clip(x / (b - a) - a / (b - a), 0, 1)); e = a + e * (b - a); ok = np.diff(e) > 0; return np.r_[e[0], e[1:][ok]], h[ok] / (b - a)
    par = np.array(PAR.get(rule, (0.,)) if par is None else par, float); t, F, A = table if table is not None else (BUF[0][:1],) * 3
    k = LIB.run(rule, ptr(x), ctypes.c_long(len(x)), DOM[domain], ptr(par), ptr(t), ptr(F), ptr(A), len(t), ptr(BUF[0]), ptr(BUF[1]), len(BUF[0]))
    return None if k < 1 else (BUF[0][:k + 1].copy(), BUF[1][:k].copy())


def check(x, edges, heights):
    "heights and edges are finite, edges increase, heights are not negative"
    return bool(np.isfinite(edges).all() and np.isfinite(heights).all() and (np.diff(edges) > 0).all() and (heights >= 0).all())
