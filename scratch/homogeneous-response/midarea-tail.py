from fractions import Fraction as Q
from math import isqrt
def tail_cost(k, q, tau=Q('.07')):
    # Bound on 2/L times the sum of e(e-k)_+ in expectation.
    def sqrt_up(x):
        return Q(1+isqrt(int(10**36*x)),10**18)
    def exp_down_arg(x):
        # Upper bound on exp(-x) via a positive Taylor sum for exp(x).
        assert x > 0
        y = Q(1)
        for i in range(100,0,-1):
            y = 1+x*y/i
        return 1/y
    def I(p):
        return k/p+2/p**2
    def J(p):
        return k*I(p)+k/p**2+4/p**3
    U, a, c = 3*q/2, 4*q, 2*q/3-16*tau/9
    b = (k-U*tau)/(4*tau)
    assert tau > 0 and q > 0 and c > 0 and b > 0 and k > q*q/2
    value = 4*exp_down_arg(2*tau*b*b)*I(b)
    value += 2*exp_down_arg(a*k-q**3/2-tau*a*a/2)*I(a)
    value += ((1+Q('1.6')*q*sqrt_up(tau))**2*exp_down_arg(a*k-2*q**3-4*tau*q*q)
              *(2*sqrt_up(Q('3.14159266')/c)*J(a)/3+q*I(a)/(3*c)))
    return 4*value/tau
for i in range(27,36):
    k=Q(i,10); q=Q('1.4')+(k-3)/4
    print(k,q,float(tail_cost(k,q)))
