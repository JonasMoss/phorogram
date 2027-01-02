"""Rational arithmetic for the bounds in global-tail.md."""
from fractions import Fraction as F

def em(x):
    # Upper bound on exp(-x) by a positive Taylor sum.
    assert x>=0
    s=y=F(1)
    for k in range(1,17):
        y*=F(x,16*k)
        s+=y
    return s**(-16)

def verify(inputs,scale):
    b=F('1.123')
    d=F('.84')
    h=F(1,64)
    assert 128/(128-14+h)<b
    assert F('5.65')*h*h/6+F('1e-7')<F('.001')
    # Splitting exponent for every l>=14.
    assert (1-h*h/196)/64-h*(1+h*h/196)/(32*14)>F(1,70)
    assert 8/h*em(F(14**3,70)-4)/(1-em(3*14**2*h/70))<F('1e-7')
    # Fill variance and cube cost. End gaps use a fixed ordering.
    for j in range(64,961):
        n=j//64
        a,r=divmod(j,n)
        assert ((n-r)*a**3+r*(a+1)**3)*h**3<19
    # Upper lattice costs and Gaussian tail exponents.
    for j in range(1,897):
        l=j*h
        assert F(3,2)*(F('7.5')+l*l/6)**2/l>38
        if j>=64:
            # (4.7 sqrt(l)+6.4)l/114 - l^2/12 <= .03.
            a=114*(F('.03')+l*l/12)/l-F('6.4')
            assert a>0 and a*a>F('4.7')**2*l
    E=8193*em(32*d*d)/(64*d)
    J=8193*896*(b-1)*32*em(F('33.135'))/128
    R=(1+64*833)**2*em(F('.6')*59)/F('.6')
    C=962**2*em(F(26**2*3,76))*F(38,3*26)
    ordinary=2*b*E+J+(b*R+C)/128
    relaxed=2*b*E+b*8193*896*F(14,3)/F('7.5')*em(38)+em(12*F('1.3')**2)/24/F('1.3')
    assert max(ordinary,relaxed)<F('.00001')
    print('Integrated tail bounds',float(ordinary),float(relaxed))
    for name,c in scale.items():
        v,_=inputs(name)
        z=max(z for t,p,z in v)
        s=max(p/t for t,p,z in v)
        tmax=max(t for t,p,z in v)
        assert 0<=min(z for t,p,z in v) and z<=F('6.4') and s<=16 and tmax<=F('5.65')
        fixed=F('.831')+2*b*d
        if name in ['small','tip']:
            base=fixed+b*F('7.5')+(b-1)*z+F(4,3)+s/4+F('1.3')
        else:
            W={'outer':9,'belt':22,'high':110,'right':140,'top':140}[name]
            assert 14*max(p/t-z for t,p,z in v)<=W
            A=2*b*d+(b-1)*z+s
            assert 20*A**3<=9*W**2
            base=fixed+F('.03')+(b*59+26+2*(W+19*tmax/12))/128
        assert base<c,(name,base,c)
        print(name,'baseline <=',float(base),'scale',float(c))
