"""Factor per level of the first harmonic for finite M, from the root near 2 pi i/log 2 of E[p^(1+z)+q^(1+z)]=1. By the referee (AI agent)."""
import numpy as np, csv
from scipy.integrate import quad
from scipy.optimize import fsolve
L=np.log(2)
x,w=np.polynomial.legendre.leggauss(400); w=w/2; v=(x+1)/2
d={}
for r in csv.DictReader(open(__file__.replace('memory_root.py','memory.csv'))): d[(int(r['M']),int(r['grid']),int(r['j']))]=(float(r['modulus']),float(r['angle']),float(r['mean']))
for M in (8,16,32,64):
    # y=1-u^(1/M)
    y=1-v**(1/M); p=(1+y)/2;q=(1-y)/2
    def f(a):
        z=a[0]+1j*a[1]; r=np.sum(w*(p**(1+z)+q**(1+z)))-1; return [r.real,r.imag]
    z=fsolve(f,[-.1,2*np.pi/L]); 
    a,b=d[(M,3000,3)],d[(M,3000,11)]
    print(M,'root ratio %.4f angle %.4f'%(np.exp(z[0]*L),z[1]*L-2*np.pi),'table %.4f %.4f'%((b[0]/a[0])**(1/8),(b[1]-a[1])/8),'(2) %.4f %.4f fin %.4f'%(np.exp(-4*np.pi**2/L**2/M**2),2*np.pi/L/M**2,np.exp(-4*np.pi**2/L**2/(M+1)/(M+2))),
     'EX*M2',M*M*np.sum(w*-(p*np.log2(2*p)+q*np.log2(2*q))),-1/L,'EX2',M*M*np.sum(w*(p*np.log2(2*p)**2+q*np.log2(2*q)**2)),2/L**2)
