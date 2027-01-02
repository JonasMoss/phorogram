"""Rational upper bounds on the geometric sum and expected clipping error."""
from fractions import Fraction as F
def en(x):
    assert x>=0
    # Bound exp(-x) by the inverse sixteenth power of a lower sum at x/16.
    s=v=F(1)
    for i in range(1,13):
        v*=x/(16*i)
        s+=v
    return (1/s)**16
def small(x):
    # Positive Taylor truncation for the geometric sum, range reduction unnecessary.
    assert x>0
    s=v=F(1)
    for i in range(1,17):
        v*=x/i
        s+=v
    return (10**12*s.denominator//s.numerator+1)
def check():
    B=F('1.085')
    d=F('.84')
    assert d*F('7/3')<=2
    assert (1-2*F('1.1')*F('.35'))*F('2.1')**2>1
    assert F('.35')/F('1.6') <= F('.35')*F(7,12)/(F('.35')+F(7,12))
    assert F('13.32')/3 < F('4.5') and F('13.32')*F('2.5')/12 < F('2.8')
    for i in range(64,705):
        n=i//64
        a,b=divmod(i,n)
        assert F(b*(a+1)**3+(n-b)*a**3,64**3)<F('13.32')
    rho=0
    for i in range(64,641):
        l=F(i,64)
        b=128/(128-l+F(1,64))
        assert b<B
        assert F('.35')/(F('1.6')*l*(F('.65')-(l-F(1,64))/128)) < F('.75')
        x=min(2*d,b*l/F('1.5'))
        r=b*l*x-F('.75')*x*x+(b-1)*(F('4.7')*l*(l+F('2.25'))/3+F('.45')*l)-(F('1.65')*b-1)*F('1.6')*l**3/12
        rho+=8*small(10*(d*l-r))
    assert rho<9*10**11
    assert F('.65')**3*F('.83')**3<F('.462')**3*F('1.6')
    assert 2*d+(B-1)*F('.45')-d/B+F('.625')<F('1.57')
    assert (F('1.57')*2/3)**2*F('1.57')/F('.11') < F('4.025')**2
    assert F('.86')+F('.462')+F('.001')+(B*F('38.8')+F('24.6'))/128 < F('1.85')
    P=8193*80*en(F('25.6'))/1280
    D=16386*en(32*d*d)/(64*d)
    D2=16386*en(32*d*d)/32
    Z=8193*577*F('.085')*32*en(F('33.135'))/128
    R=(1+64*577*F('2.1'))**2*en(F('35.2'))/F('1.1')
    C=706**2*en(F(19**2,18))*9/19
    cost=P+2*B*D+Z+(B*(R+F(14,3)*D2)+C)/128
    assert cost<F('3.8e-6')
    print("Upper bounds (rounded for display)",rho/10**12,float(cost))
if __name__=='__main__':
    if not __debug__: raise RuntimeError('enable assertions')
    check()
