import numpy as np, one_fraction as o
from one_fraction import half_profile, constant, Solver
for hm in (.1, .02, .005):
    o.HMIN = hm; print('smallest cut', hm, half_profile(.005, [0, .25, .5, .75], 8), 'C(0.4) %.6f' % constant(.4, .005, 8, 6))
o.HMIN = .02
for d in (.01, .005, .0025): print('grid', d, half_profile(d, [0, .25, .5, .75], 8), 'C(0.4) %.6f' % constant(.4, d, 8, 6))
print('top 12, 10 nodes: C(0.4) %.6f %.6f' % (constant(.4, .005, 12, 6), constant(.4, .005, 8, 10)))
v = half_profile(.0025, np.arange(32)/32, 8); F = np.fft.rfft(v)/16
print('midpoint profile: min %.5f max %.5f mean %.5f, harmonics' % (v.min(), v.max(), v.mean()), np.abs(F[1:4]), 'phase', np.angle(F[1]))
g = (3-5**.5)/2; v = [Solver(.005).cost(12*(1-g)**(k/12), g) for k in range(12)]
print('p = (3-sqrt 5)/2: min %.5f max %.5f mean %.5f' % (min(v), max(v), np.mean(v)))
for p in (.5, .49, .48, .46, .45, .42, .4, .35, 1/3, .3, .25, .2, .15, .1, .05): print('p %.4f  C %.5f' % (p, constant(p, .005, 8, 8)))
