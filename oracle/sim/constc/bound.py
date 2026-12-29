# The proved bounds of constant-c.md, section 4. Exact rational arithmetic with directed rounding for the lower bound.
from fractions import Fraction as F
from math import isqrt,exp,sqrt
R=10**20
def up(x): return F(isqrt(x.numerator*R*R//x.denominator)+1,R)      # sqrt, rounded up
def expup(x,n=60):                                                    # upper bound for exp(-x), x>0
    t=s=F(1)
    for k in range(1,n): t*=x/k; s+=t
    return 1/s                                                       # exp(x) >= partial sum
CL=F(30004,10**6); CU=F(4295,10**4); gam=F(5825,10**4)               # 0.030004 < C < 0.4295, gamma > 0.5825
N=2*CL/3
def beta(h,M,th):
    e1=expup(2*M*M)/(2*M); e2=expup(M*M)/(2*M)                       # E(K-M)^+ and the root of E((K-M)^+)^2
    tail=2*th*(e1+up(4*CU)*e2/h)
    return (N-up(N/h))/up(F(h))/M-tail/M
for th,name in ((F(1,2),"plain chain"),(F(3,2),"penalized chain")):
    b=max((beta(F(h),F(m,20),th),h,m/20) for h in range(120,320,10) for m in range(36,60))
    print(name,"beta >",float(b[0]),"at h,M =",b[1],b[2]," c >",float(2*gam*b[0]))
def fl(C,CU=.2262):
    N=2*C/3
    return max(((N-sqrt(N/h))/sqrt(h)-(exp(-2*M*M)/(2*M)+sqrt(4*CU)*exp(-M*M)/(2*M)/h))/M for h in range(5,200) for M in [x/50 for x in range(50,150)])
b=fl(.2075); print("with 0.2075 <= C <= 0.2262 (95% interval, not a proof): beta >",b," c >",2*.5825*b)

# Smoothing bounds and Proposition 9. Decimal enclosures for pi and log(2)
# from Machin's identity and the series for 2 atanh(1/3).
def atan_sum(x, terms):
    return sum((-1)**k * x**(2*k+1)/(2*k+1) for k in range(terms))

pi_lo = 16*atan_sum(F(1,5),10) - 4*atan_sum(F(1,239),5)
pi_hi = 16*atan_sum(F(1,5),11) - 4*atan_sum(F(1,239),4)
log2_hi = 2*sum(F(1,(2*k+1)*3**(2*k+1)) for k in range(10)) + F(9,4*3**21)
lam = F(33,40)
r = lam/(2-lam)
series_hi = sum(r**j/(2*j+1) for j in range(20)) + r**20/(41*(1-r))
I_hi = 1/(12*lam)-(1-lam)/(4*lam**2)+(1-lam)**2/(4*lam**2)*2/(2-lam)*series_hi
J_hi = 12*I_hi/lam
K_hi = F(32,7)+F(1,2)-pi_lo**2/12
lower_cube = 27/(4096*K_hi*J_hi)
upper_cube = F(27,1024)*(log2_hi**2+pi_hi**2/12)
assert F('0.11826')**3 < lower_cube
assert upper_cube < F('0.32509')**3

def down(x):
    return up(x)-F(1,R)

n = 1024
s_lo = sum(down(F(1,k)) for k in range(1,n+1))
s_hi = s_lo + F(n,R)
gamma_lo = (2*down(n+F(1,2))-s_hi)/up(2*pi_hi)
gamma_hi = (2*up(F(n))+up(F(1,n))/2-s_lo)/down(2*pi_lo)
assert F('0.58259') < gamma_lo < gamma_hi < F('0.58260')
factor = 4*gamma_lo/(3*pi_hi)
assert factor*down(lower_cube) > F('0.01005')
assert factor*down(F('0.2075')**3) > F('0.0233')
print("Smoothing bounds: 0.11826 < C < 0.32509")
print("Proposition 9: c >", float(factor*down(lower_cube)))

# Conditional on the interval certificate in chord.py.
chord_cube = F(27,13568)
assert F('0.125781')**3 < chord_cube
assert factor*down(chord_cube) > F('0.01103')
print("With the chord certificate: C > 0.125781 and c > 0.01103")

# Section 3k of bin_test.py and the section 3e bound from the three upper certificates.
shift_lower = F("0.172709")
split_upper = F("0.24499")
assert factor*down(shift_lower**3) > F("0.01774")
# Corollary to Proposition 11, using only the rounded bounds in the note.
grid_numerator = (F("0.1943746902")-(F("0.15374695")+split_upper/3)/2
                  -up(2*split_upper*F("0.00684450")/3))
assert grid_numerator/F("1.596611") > F("0.027079")
assert 2*gamma_lo*F("0.027079") > F("0.031551")
print("Corollary to Proposition 11: c > 0.031551")
assert 16*F("6.18")**2*split_upper**3 < 9 < 16*F("10.45")**2*shift_lower**3
assert F("2.37")*split_upper < F("0.581")
print("Proposition 9 with the two-time comparison: c >", float(factor*down(shift_lower**3)))
print("Sample-size factor between 6.18 and 10.45, fitted risk ratio above 2.37")
