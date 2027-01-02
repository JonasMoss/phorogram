"""Check of the lemma in entries/oracle-loss.md for f(x) = 2x: loss at the knot densities |f'|^(2/3) f^a, divided by the
claimed least loss. It should be 1 at a = 1/(1+p) - 1/3 and larger elsewhere."""
import numpy as np
N = 200000
x = (np.arange(N) + .5)/N
f, d = 2*x, 2.
theta, lam = (d*d/f)**(1/3), 3.
powers = {'-1/3': -1/3, '-1/6': -1/6, '0': 0, '1/3': 1/3}
print('p     ' + ''.join(f'{a:>12}' for a in powers))
for p in (5, 2, .5):
    least = lam**-p*np.mean(theta*f**(1/(1+p)))**(1+p)
    row = []
    for a in powers.values():
        rho = d**(2/3)*f**a
        r = lam*rho/rho.mean()/theta
        row.append(np.mean(theta*f*r**-p)/least)
    print(f'{p:<6}' + ''.join(f'{v:12.4g}' for v in row))
