# Keep the component of the odd quadratic form along the linear term.
def odd_projection(n, odd):
    # p(j*Omega/(2*n)) for 0 <= j <= 2*n, via duplication.
    plow, phigh = [], []
    mass, slope, weight = [], [], []
    for i in range(2*n+1):
        a, b2, _, h, diag = spectral_values(I(Q(i, 2*n)))
        x = pi*rho*I(Q(i, 4*n))
        p2 = 2*(I(1)/b2-x*x-diag)-1
        plow.append(p2.lo)
        phigh.append(p2.hi)
        if i % 2 == 0:
            a += I(".03")
            r = rho*a*a*b2/n
            if i:
                mass.append(I(r.lo, prev.hi))
                slope.append(I(last.lo, h.hi)/2)
                weight.append(mass[-1]*slope[-1])
            prev, last = r, h
    # K(x,y) = (p(x-y)-p(x+y))/2 is increasing in both variables.
    # Use integer products until the end of each row.
    lower, upper = I(0), I(0)
    frob = 0
    assert min(w.lo for w in weight) >= 0
    for i in range(n):
        a = sum(w.lo*(plow[abs(i-j)]-phigh[i+j]) for j,w in enumerate(weight))
        b = sum(w.hi*(phigh[abs(i-j)]-plow[i+j+2]) for j,w in enumerate(weight))
        # Upper-right endpoint for the nonnegative even kernel.
        frob += mass[i].hi*sum(w.hi*(2*phigh[i+1]*phigh[j+1]-
                        S*(plow[abs(i-j)]+plow[i+j+2]))**2 for j,w in enumerate(mass))
        inner = I(a//(2*S), -((-b)//(2*S)))
        lower += inner*weight[i]
        diff = inner-I('.3039')*slope[i]
        upper += mass[i]*diff*diff
    D, sigma2 = lower/odd, upper/odd
    print('D lower, S upper', D.lo/S, sigma2.hi/S)
    return D, sigma2.sqrt(), I(Q(frob,4*S**6)).sqrt()


def projected_cost(t,T,even,odd,D,sigma,M,weights,rate,end):
    # Supremum in the scales of the two independent, symmetric linear terms.
    # Integrate the positive part against the product of linear hat functions.
    # For each y,z only a tail of the x^2 grid contributes.
    assert M.hi < even.hi < 2*M.hi
    vals = sorted((M.hi*i*i+(even.hi-M.hi)*j*j,4*wi.hi*wj.hi)
                  for i,wi in enumerate(weights) for j,wj in enumerate(weights))
    xs = [-(-v//(rate*rate)) for v,_ in vals]
    tail = [0]*(len(xs)+1)
    second = [0]*(len(xs)+1)
    for i in reversed(range(len(xs))):
        tail[i] = tail[i+1]+vals[i][1]
        second[i] = second[i+1]+vals[i][1]*xs[i]
    signs = [(j, weights[abs(j)].hi*(2 if j == 0 else 1))
             for j in range(-end*rate,end*rate+1)]
    total = 0
    for j,wj in signs:
        y = I(Q(j,rate))
        row = 2*T-k-t*t/6-2*t*odd.sqrt()*y-I(D.lo,D.lo)*y*y
        mult = -2*I(sigma.hi,sigma.hi)*y/rate
        for l,wl in signs:
            c0 = (row+mult*l).hi
            i = bisect_right(xs,-c0)
            total += wj*wl*(tail[i]*c0+second[i])
    cost = I(Q(total,S**5))+I(D.lo,D.lo)/(4*rate*rate)
    # Off the cube, integrand <= 2*(1+x*x+y*y+z*z).
    assert (2*T-k).hi < S and even.hi < S and sigma.hi < S
    assert (2*t*odd.sqrt()).hi < 2*S and D.lo > 0
    e, f = gauss_tail(Q(end))
    return cost+8*(5*f+end*e)/half_normal


def projected_check():
    T, base, variance, odd, even = spectral_bounds(16384)
    print(T.hi/S,base.lo/S,odd.hi/S,even.hi/S)
    D, sigma, M = odd_projection(1536, odd)
    print('M',M.hi/S)
    rate, end = 32, 6
    weights = hat_weights(rate,end)
    for d in ['2.55','2.56','2.548']:
        d = I(d)
        t = (d*d*d).sqrt()
        cost = projected_cost(t,T,even,odd,D,sigma,M,weights,rate,end)
        sd = variance.sqrt()
        z = Q(((t-2*c.sqrt())/sd).lo*1000//S,1000)
        e, f = gauss_tail(z)
        extra = k/c.sqrt()*sd*(e-I(z)*f)/(4*half_normal)
        risk = (d*d*d/12+base-cost-extra)/d
        print('Projected', d.lo/S, risk.lo/S, cost.hi/S, extra.hi/S)
projected_check()
