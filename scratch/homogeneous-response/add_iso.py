from pathlib import Path
p=Path('oracle/sim/homogeneous/check-area.py')
s=p.read_text()
s=s.replace('def pair(i):','def displacement(i, step):')
i=s.index('def displacement')
j=s.index('    contacts =',i)
k=s.index('def spacing',j)
s=s[:i]+s[i:j].replace('b<h','b<step').replace('(b-h)','(b-step)').replace('(a-h)','(a-step)').replace('*h*h','*step*step')+'''    return step*Q(root(a/(2*PI_UP)),S)*Q(expneg(loss),S)/(2*mesh)


@lru_cache(None)
def pair(i):
    contacts = sum(inner(i,(2*n+1)*int(h*mesh)) for n in range(3))
    return displacement(i, h)*contacts


'''+s[k:]
s=s.replace('def excursion(d):','def excursion(d, cap=None):').replace('        area += edge(i)', '''        if cap is not None:
            # Truncate the standardised integral at a lower bound on its limit.
            assert cap > 0
            t = cap*S/(root(w/2)+1)
            x = q*t+t*t/2
            den = 1
            for j in range(12,0,-1):
                den = 1+x*den/j
            mills = Q(max(0, (mills-1/(den*(q+t)))*S//1),S)
        area += edge(i)''')
p.write_text(s)
tail=Path('/workspace/midarea-tail.py').read_text().split('def tail_cost')[1].split('for i in range(27')[0].rstrip()
p=Path('oracle/sim/homogeneous/check-isotonic.py')
p.write_text('''"""Isotonic score and height bounds in homogeneous-gap.md, §§8 and 10."""
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("Run the certificate with Python assertions enabled.")

area = run_path(str(Path(__file__).with_name("check-area.py")))
h, mesh = area["h"], area["mesh"]
displacement, inner = area["displacement"], area["inner"]


@lru_cache(None)
def diagonal(i):
    # Both outer slope plateaux extend nh plus a common distance r.
    # Integrate r by 12 right rectangles. At r=h/2 the bound is zero.
    dr = h/24
    extra = dr*sum(displacement(i, h-2*j*dr) for j in range(1,12))
    return 2*sum((n*h*displacement(i,h)+extra)*inner(i,(2*n+1)*int(h*mesh))
                 for n in range(3))


def projection(d):
    return sum(diagonal(i)*(1-Q(i+1,mesh)/d) for i in range(int(d*mesh)))


@lru_cache(None)
def tail_cost'''+tail+'''


def costs(a, b, k, cap):
    # P means the score before charging the price.
    assert Q(".07") < a <= b and 0 <= cap <= k
    tail = tail_cost(k, Q("1.4")+(k-3)/4)
    boundary = 2*a*area["excursion"](b, cap) if cap else Q(0)
    return (area["spacing"](a), projection(a), tail/a, boundary)


def lower(a, b, score, k=Q("3.1"), cap=Q(0)):
    D, V, T, U = costs(a,b,k,cap)
    return (score-Q("1.329")+D + a*a/(k+cap)*(score-Q("1.9935")+V-T)
            + k/(k+cap)*U)
''')
