import numpy as np, one_fraction as o
from one_fraction import half_profile, constant, Solver
for hm in (.1, .02, .005):
    o.HMIN = hm; print('smallest cut', hm, half_profile(.005, [0, .25, .5, .75], 8), 'C(0.4) %.6f' % constant(.4, .005, 8, 6))
o.HMIN = .02
for d in (.01, .005, .0025): print('grid', d, half_profile(d, [0, .25, .5, .75], 8), 'C(0.4) %.6f' % constant(.4, d, 8, 6))
print('top 12, 10 nodes: C(0.4) %.6f %.6f' % (constant(.4, .005, 12, 6), constant(.4, .005, 8, 10)))
v = half_profile(.0025, np.arange(32)/32, 8); F = np.fft.rfft(v)/16
print('midpoint profile: min %.5f max %.5f mean %.5f, harmonics' % (v.min(), v.max(), v.mean()), np.abs(F[1:4]), 'phase', np.angle(F[1]))
# p = q^2: g(x) = q g(x-tau)+q^2 g(x-2 tau) has the second root -q^2, so g approaches its
# periodic limit only like 0.38^k. Iterate until that term is gone.
g = (3-5**.5)/2; q = 1-g; S = Solver(.005)
a = np.array([S.cost(8*q**(-k/24), g) for k in range(24)]); b = np.array([S.cost(8*q**(-1-k/24), g) for k in range(24)])
print('p = (3-sqrt 5)/2, still far from the limit: min %.5f max %.5f' % (min(a.min(), b.min()), max(a.max(), b.max())))
for _ in range(40): a, b = b, q*b+g*a
print('p = (3-sqrt 5)/2: min %.5f max %.5f mean %.5f' % (b.min(), b.max(), b.mean()))
print('p, C with 24 nodes, and changes in units of 1e-6 for: 40 nodes, longest interval 10, grid .01')
for p in (.5, .49, .48, .46, .45, .42, .4, .35, 1/3, .3, .25, .2, .15, .1, .05):
    c = constant(p, .005, 8, 24)
    print('p %.4f  C %.5f  %4.0f %4.0f %4.0f' % (p, c, *(1e6*(x-c) for x in (constant(p, .005, 8, 40), constant(p, .005, 10, 24), constant(p, .01, 8, 24)))), flush=True)
