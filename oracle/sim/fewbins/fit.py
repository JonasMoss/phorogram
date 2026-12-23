# Cost without the price at mesh width 0, by a line in r^(-1/2) through r = 160, 320 on the same paths.
# All prices use the same paths, so the difference to price 0 has little noise. Standard errors over the paths.
import collections, statistics as st
D = {}
for l in open(__file__.replace('fit.py', 'price.txt')):
    r, sd, s, m, c, _ = l.split(); D[float(s), int(r), int(sd)] = (float(m), float(c))
seeds = sorted({k[2] for k in D}); C = 0.220; a, b = 160**-.5, 320**-.5
ex = lambda s, sd: (D[s, 320, sd][1]*a - D[s, 160, sd][1]*b)/(a - b)
print(' price  bins/unit  excess    s.e.   relative to C   excess*r^5')
for s in sorted({k[0] for k in D})[1:]:
    e = [ex(s, sd) - ex(0., sd) for sd in seeds]; m = st.mean(D[s, 320, sd][0] for sd in seeds)
    E = st.mean(e); print(f'{s:6.0e} {m:8.3f} {E:9.4f} {st.stdev(e)/len(e)**.5:8.4f} {100*E/C:9.1f}% {E*m**5:12.3f}')
