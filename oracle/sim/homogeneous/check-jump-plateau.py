"""Rational check for the jump plateau bound in bin-response.md."""
from fractions import Fraction as Q
from math import factorial
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("Run the certificate with Python assertions enabled.")

bounds = run_path(str(Path(__file__).with_name("check-bin-response.py")))
I, pi, rho = bounds["I"], bounds["pi"], bounds["rho"]
S = I.S
d, c, r, q, h, z = map(I, ("2.537", "4.1036", "2.042", "2.533", "3.85", ".385"))
t = (d*d*d).sqrt()
a0, a2, a6 = map(I, (".8184", ".144", "-.615"))
assert rho.lo == rho.hi == I(".99").lo
assert (a0+a6).lo > 0 and (a0+a2).hi < S


def sinc(x):
    # Degree 38, with the next term as an error bound.
    xx = x*x
    assert xx.hi < 10*S and Q(10**20, factorial(41)) < Q(1, S)
    y = I(1)
    for j in range(19, 0, -1):
        y = 1-xx*y/(2*j*(2*j+1))
    return I(y.lo, y.hi+1)


def spectrum(n):
    x0 = pi*2/5
    b0 = sinc(x0)
    sd = (b0*b0*(1+I(1)/sinc(2*x0))/2-1).sqrt()
    total = odd = even = I(0)
    for i in range(n):
        u = I(i*S//n, -(-((i+1)*S)//n))
        x = pi*rho*u/2
        b, b2 = sinc(x), sinc(2*x)
        a = a0+a2*u*u+a6*u*u*u*u*u*u
        A = 4*x*x*b*b*a*a
        R = (b*b0*(I(1)/sinc(x+x0)+I(1)/sinc(x-x0))/2-1)/sd
        total += A*b*b
        odd += A*b*b*(I(1)/b2-1)/2
        even += A*(1-z*R)*(1-z*R)/(1+z*z)
    return tuple(rho*v/n for v in (total, odd, even))


def moments():
    # Integral of 2 rho u^(2i) a(u) [2-2cos(pi rho u)] on [0,1].
    w = pi*rho
    assert w.hi*w.hi < 10*S*S and Q(10**20, factorial(40)) < Q(1, S)

    def moment(i):
        return a0/(2*i+1)+a2/(2*i+3)+a6/(2*i+7)

    out = []
    for i in range(40):
        val = I(0)
        for j in range(19, 0, -1):
            val = (moment(i+j)-val)*w*w/((2*j-1)*(2*j))
        out.append(4*rho*I(val.lo-1, val.hi))
    return out


def trace(length, coeff):
    # A lower bound from the even-degree upper Taylor bound for cosine.
    x = pi*rho*length
    val = I(0)
    for j in reversed(range(len(coeff))):
        val = coeff[j]-x*x*val/((2*j+3)*(2*j+4))
    return val


def kernels(length):
    # Section 7, in units of the reference width.
    def pair(j):
        x, y = sorted((length, Q(j)))
        w = max(Q(0), 1+x-y)
        u = 1/y-x/(3*y*y)-(x/6-Q(1, 30)-w**5/60)/(x*y)**2
        v = (x-Q(1, 3)-w**3/6)/(3*(x*y)**2)
        return u, v
    return tuple((9*x+y)/10 for x, y in zip(pair(1), pair(2)))


def check():
    total, odd, even = spectrum(16384)
    # Reuse the two-variable charge with 2T-k=r^2, t/6=c'/sqrt(6).
    weights = bounds["hat_weights"](64, 6)
    C = bounds["gap_cost"]((I(6)/(1+z*z)).sqrt()*c, (r*r+bounds["k"])/2,
                           odd, even/6, weights, 64, 6)
    U, V = [I((9*x+y)/10) for x, y in zip(kernels(Q(1)), kernels(Q(2)))]
    var = 6*V
    threshold = Q(((t-q)/var.sqrt()).lo*10000//S, 10000)
    e, f = bounds["gauss_tail"](threshold)
    K = var*((1+I(threshold)*threshold)*f-e*threshold)/(4*h*bounds["half_normal"])
    width = I(".344")
    penalty = I("1.96")
    # Norm and one-step correlation of the derivative of the filter.
    first, second = Q(37, 40), Q(1, 40)
    variance = 2*(first*first+second*second)
    covariance = 2*first*second-first*first
    deriv = I(2*(variance-covariance))
    assert deriv.lo == deriv.hi == I("5.04375").lo
    extra_cost = width*width*width*deriv/(210*penalty)
    base = -extra_cost+t*t/12-U-K-(total+(t-c)*(t-c)+C)/6
    a = h/5
    coeff = moments()
    target = d*I(".8256")

    def test(length):
        l = I(length)
        g = l-1
        ramp = q*q*g*g*g/(12*l*(1+a*g*g))
        return (base+2*I(kernels(length)[0])+ramp+
                (trace(l, coeff)+r*r*(1-I(1)/l))/6)

    # Bound the linear interpolation error on [1,6].
    curvature = (I(8)/6+(I(80)/6+2*r*r)/6+
                 q*q/12*(I(2)/a+I(2)/a.sqrt()+2))
    # Minimise the additional gain separately on each panel.
    def extra(g):
        E = I(2)/width+penalty
        weight = 1+h*g*g/5
        linear = q*g*(1+h*g*g/30)
        return linear*linear/(4*(1+g)*weight*(E*weight+h*g*(I(".5")+h*g*g/60)))

    rate = 500
    old = test(Q(1))
    lower = None
    for i in range(rate, 6*rate):
        new = test(Q(i+1, rate))
        gap = I(I(Q(i-rate, rate)).lo, I(Q(i+1-rate, rate)).hi)
        val = min(old.lo, new.lo)+extra(gap).lo
        lower = val if lower is None else min(lower, val)
        old = new
    lower -= (curvature/(8*rate*rate)).hi
    assert lower > target.hi, (lower, target.hi)
    # Beyond 6, drop the nonnegative trace and use 2U_l >= 2/l - 2/l^2.
    b = q*q/(12*a)
    assert (2-r*r/6-b-(2+b*36/(25*a))/6).lo > 0
    tail = base+b+r*r/6
    assert tail.lo > target.hi
    print("Jump plateau bound in millionths", min(lower, tail.lo)*10**6//d.hi)


check()
