"""Run with python3. Deterministic checks of the formulas in power-penalties.md."""
from math import isclose, log


def check(x, y):
    assert isclose(x, y, rel_tol=2e-9, abs_tol=2e-9), (x, y)


def phi(a, t):
    return 2*t*log(t) if a == 0 else 2*(t**(1+a)-t)/(a*(1+a))


def derivative(a, t):
    return 2*(1+log(t)) if a == 0 else 2*((1+a)*t**a-1)/(a*(1+a))


def loss(a, heights, widths, j):
    return sum(w*(g*derivative(a, g)-phi(a, g))
               for w, g in zip(widths, heights)) - derivative(a, heights[j])


def deletion(a, counts, widths):
    n = sum(counts)
    g = [c/(n*w) for c, w in zip(counts, widths)]
    score = n*sum(w*phi(a, x) for x, w in zip(g, widths))
    check(-score, sum(c*loss(a, g, widths, j) for j, c in enumerate(counts)))
    loo = 0
    for j, c in enumerate(counts):
        deleted = [(b-(i == j))/((n-1)*w)
                   for i, (b, w) in enumerate(zip(counts, widths))]
        loo += c*loss(a, deleted, widths, j)
    penalty = loo + score
    weight = sum(x**a*(1-c/n) for x, c in zip(g, counts))
    if a == 0:
        check(penalty, 2*sum(c*log((1-1/n)/(1-1/c)) for c in counts))
    if a == 1:
        check(penalty, (2*n/(n-1)+n/(n-1)**2)*weight)
    return abs(penalty - 2*n/(n-1)*weight)


def prices():
    k = 6**(-1/3)
    for alpha in (0, .25, 1, 2):
        for f in (.6, 1, 1.4):
            v, s = f**alpha, (1/f)**(1/3)
            A = f**(alpha-1)/12
            for rho in (.51, .75, 1, 1.25, 3):
                p = rho*v
                t = p-max(v-p, 0)
                u = (2*A/t)**(1/3)
                y = u if rho < 1 else (.37*u if rho == 1 else 0)
                check(A/u**2+v*y, p*(u+y)-(A/u**2+t*u)/3)
                b = t/v
                ratio = b**(2/3)+2*(y/u)*b**(-1/3)
                for gamma in (0, .5, 1, 2):
                    check(f**(gamma-1)*(1/(12*u*u)+f*y),
                          k/2*f**gamma*s*ratio)


if __name__ == '__main__':
    for power in (0, .25, .5, 1, 1.5, 2):
        errors = [deletion(power, [3*m, 9*m, 5*m], [.25, .4, .35])
                  for m in (1, 10, 100, 1000)]
        print(power, 'absolute LOO expansion errors', errors)
        assert errors[-1] < errors[0]/100
    prices()
    print('All checks passed.')
