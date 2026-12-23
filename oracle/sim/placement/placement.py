import numpy as np
S='./'
D=np.loadtxt(S+'phi.txt'); r0,ph=D[:,0],D[:,1]; C=.2192
# fit tail
m=r0>=3
for p in (.4,.5,.6,.65): 
    A=np.c_[np.ones(m.sum()),r0[m]**-p]; w=1/D[m,2]; b=np.linalg.lstsq(A*w[:,None],ph[m]*w,rcond=None)[0]; print('tail p',p,'C,c',b,'chi2',(((A@b-ph[m])*w)**2).sum(), 'df',m.sum()-2)
# smooth phi: interpolate log(phi-C) with a quadratic fit in log r, exact for small r
co=np.polyfit(np.log(r0[r0>=.4]),np.log(ph[r0>=.4]-C),3)
def phi(r):
    r=np.maximum(r,1e-6); return np.where(r<.3,r+1/(12*r*r),C+np.exp(np.polyval(co,np.log(np.clip(r,.3,200)))))
print('fit err',np.max(np.abs(phi(r0[2:])-ph[2:])))
def inv(level): 
    R=np.geomspace(.3,190,4000); return R[np.argmax(phi(R)<=level)]
print('cells per natural length for risk 2,1.5,1.25,1.1 x C:',[round(inv(k*C),1) for k in (2,1.5,1.25,1.1)])
Rg=np.geomspace(1e-3,190,6000); Pg=phi(Rg); 
# convex hull slopes
def best(mu_f): # maximise: min over r of phi(r)+mu_f*r
    k=np.argmin(Pg[None,:]+mu_f[:,None]*Rg[None,:],axis=1); return Rg[k]
def dens(name):
    if name=='linear': x=np.linspace(0,1,4001);x=(x[1:]+x[:-1])/2; return x,.5+x,np.ones_like(x)
    if name=='normal': x=np.linspace(-4.5,4.5,4001);x=(x[1:]+x[:-1])/2;f=np.exp(-x*x/2)/np.sqrt(2*np.pi);return x,f,-x*f
    if name=='laplace': x=np.linspace(-10,10,4001);x=(x[1:]+x[:-1])/2;f=np.exp(-abs(x))/2;return x,f,-np.sign(x)*f
    if name=='t3': x=np.linspace(-25,25,8001);x=(x[1:]+x[:-1])/2;c=2/(np.pi*np.sqrt(3));f=c*(1+x*x/3)**-2;return x,f,-c*2*(2*x/3)*(1+x*x/3)**-3
for nm in ('linear','normal','laplace','t3'):
    x,f,g=dens(nm); dx=x[1]-x[0]; w=(f*abs(g))**(2/3)*dx; th=(g*g/f)**(1/3)+1e-12; I=w.sum(); print(nm,'natural lengths / T =',round((th*dx).sum(),2))
    for lam in (1,2,5,10,20,50):
        def risk(rho): rho=rho/(rho.sum()*dx); r=lam*rho/th; return (w*phi(np.minimum(r,190))).sum()/(C*I)
        lo,hi=-14,4
        for _ in range(40):
            mid=(lo+hi)/2; r=best(10**mid/f); G=(r*th*dx).sum(); lo,hi=(mid,hi) if G>lam else (lo,mid)
        opt=(w*phi(r)).sum()/(C*I)
        print(f'  G/T={lam:3d} uniform {risk(np.ones_like(x)):.2f} equal-prob {risk(f):.2f} natural {risk(th):.2f} f^(1/3)|f'|^(2/3) {risk(th*f**(2/3)):.2f} optimal {opt:.2f}')
