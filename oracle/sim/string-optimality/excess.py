"""The excess over the best partition for g: the prior of game-prior.txt, same samples with and without knowledge of g.
g++ -O3 -march=native -ffast-math -fopenmp -std=c++17 game.cpp -o game && python3 excess.py > excess.txt     (a minute)"""
import os, subprocess, numpy as np
def raw(Q, runs, known):
    env = dict(os.environ); env.pop('ORACLE', None)
    if known: env['ORACLE'] = '1'
    return np.array([l.split() for l in subprocess.check_output(['./game', 'game-prior.txt', '901', str(runs), '230', str(Q)], text=True, env=env).splitlines()], float)
print('cells per unit, samples: histogram, string, best for g, excess of histogram, excess of string (standard errors)')
for Q, runs in ((16, 600), (64, 100)):
    a, b = raw(Q, runs, 0), raw(Q, runs, 1); L = a[:, 4].sum(); slope = a[:, 3].sum() / L; c = slope ** (2/3)
    X = np.c_[a[:, 1], a[:, 2], b[:, 1], a[:, 1] - b[:, 1], a[:, 2] - b[:, 1]]; v = X.sum(0) / L / c
    # error of the ratio, with the slope in the denominator
    r = X / c / a[:, 4:5] - v * (1 + 2/3 * (a[:, 3:4] / a[:, 4:5] / slope - 1))
    print(Q, runs, v.round(4), (r.std(0, ddof=1) / runs ** .5).round(4), flush=True)
