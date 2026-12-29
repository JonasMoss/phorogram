"""Bound an exponential spacing scan. See the large-count proof in likelihood-count.md.
Run with Python 3 and python-flint 0.9.0. All transcendental evaluations
use Arb ball arithmetic. No floating-point inputs or fitted data are used.
"""
from flint import arb, ctx
from multiprocessing import Pool
ctx.prec = 100
one = arb(1)
half = one / 2

def roots(r, s, rate):
    z = -(-one-rate-s/r).exp()
    return -r*z.lambertw(), -r*z.lambertw(-1)

def tail(s, rate):
    # First crossing through r=32.
    out = arb(0)
    for r in range(1,33):
        l,u = roots(r,s,rate)
        if r==1:
            out += (-u).exp()
        else:
            out += (-u).exp()*up**(r-1)/arb(r-1).fac()
        if not l < half:
            assert l >= half
            if r==1 or lo < half:
                out += l.gamma_lower(r,regularized=1)
            else:
                assert lo >= half
                out += (l.gamma_lower(r,regularized=1)-lo.gamma_lower(r-1,regularized=1)
                        +(-l).exp()*lo**(r-1)/arb(r-1).fac())
        lo,up = l,u
    assert lo > half
    # Chord or fixed-tilt crossing bound on [r,2r].
    while not r*rate > 80:
        l,u = roots(2*r,s,rate)
        for branch,y,end in [(-1,lo,l),(0,up,u)]:
            c = (end-y)/r
            lam = -(-c*(-c).exp()).lambertw(branch)/c
            assert (lam > 1 if branch else lam < 1)
            prob = ((lam-1)*y-r*lam.log()).exp()
            if r<=4096:
                prob *= ((lam*y).lower().gamma_upper(r,regularized=1) if branch else
                         lam*(1-(lam*y).upper().gamma_upper(r,regularized=1)))
            out += min(prob.upper(),(-(s+r*rate)/2).exp().upper())
        r *= 2
        lo,up = l,u
    out += 2*(-s-80).exp()/rate
    assert out.is_finite()
    return min(one, out.upper())

def check(i):
    den = 10 if i < 90 else 2
    if den == 2:
        i //= 5
    # log(q-1) in [i/den, (i+1)/den], q=n/k
    t = arb(i)/den
    Q = 1+(t+one/den).exp()
    f = [one]+[tail(arb(j)/den,1/Q) for j in range(1,2*i+10*den)]
    value = (sum(f[2*i:])+half*sum(f[j]*f[2*i-1-j] for j in range(2*i)))/den
    result = Q*(value+2*Q*(-2*t-10).exp())
    assert result < arb(798)/1000, (i, den, result)
    return str(result)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that assertions are active")
    starts = list(range(10, 90)) + list(range(90, 260, 5))
    with Pool(4) as pool:
        for i, result in zip(starts, pool.imap(check, starts)):
            print(i, result, flush=True)
    print("Certified", len(starts), "intervals")
