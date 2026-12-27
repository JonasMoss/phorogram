"""Rational lower sums for directed contact costs."""
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt
from pathlib import Path
from runpy import run_path
if not __debug__:
    raise RuntimeError("Run the certificate with Python assertions enabled.")
area = run_path('/workspace/phorogram/oracle/sim/homogeneous/check-area.py')
mesh, S, PI, PI_UP, h = map(area.get,('mesh','S','PI','PI_UP','h'))
root, expneg, survival = map(area.get,('root','expneg','survival'))
H=int(h*mesh)
assert H==h*mesh
length=5*mesh
def exp_grid(x):
    f=S+(-x*S//(24*mesh**3*2**24))
    assert f>0
    for _ in range(24):
        f=f*f//S
    return f


@lru_cache(None)
def margin(i):
    # Integral of z^{-1/2} and lower exponential drift prefactor
    a,b=Q(i,mesh),Q(i+1,mesh)
    dz=2*(root(b)-root(a)-1)
    pref=dz*root(h*h/(2*PI_UP))//S
    area = root(PI*a/8) if b<h else root(PI_UP*b/8)+1
    loss = (b-h)*Q(area,S)+b*max((a-h)**2,(b-h)**2)/24+b*h*h/12
    return pref*expneg(loss)//S


@lru_cache(None)
def transition(j):
    # Centre b in [j,j+1]/mesh, displacement z in [i,i+1]/mesh
    return [margin(i)*survival(2*(i-H+j))//S
            *exp_grid(3*(i+1)*max(abs(2*j+i-H),abs(2*j+i-H+3))**2)//S
            for i in range(length)]


def directed(d):
    # Weight z(d-z)_+ over each interval.
    def weight(i):
        z=Q(i,mesh)
        return max(0,z*(d-z))
    def hi(i):
        if 2*i<=d*mesh<=2*(i+1):
            return d*d/4
        return max(weight(i),weight(i+1))
    W=10**12
    lo=[int(W*min(weight(i),weight(i+1))) for i in range(int(d*mesh))]
    up=[int(W*hi(i))+1 for i in range(length)]
    order=sorted(range(length),key=up.__getitem__)
    seq=sorted((v,i) for i,v in enumerate(lo))
    total=0
    for j in range(-3*mesh,3*mesh):
        right=transition(j)
        left=transition(-j-1)
        # The preceding left transition has zero displacement.
        mass=survival(-2*(H+j+1))
        bill=0
        t=0
        for v,i in seq:
            while t<length and up[order[t]]<v:
                q=order[t]
                mass+=left[q]
                bill+=left[q]*up[q]
                t+=1
            total+=right[i]*(mass*v-bill)
    return Q(total,2*mesh*W*S**2)


for x in ['1.16','1.165','1.1675','1.17','1.1725','1.175','1.18','1.19','1.2']:
    d=Q(x)
    print(x, 'old',float(area['spacing'](d)),'new',float(directed(d)),flush=True)
