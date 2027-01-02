"""What a pole does to bandwidths. By an AI agent. No human has read this.

Least mean loss for f=(1-b)x^-b on [0,1], reflected at both ends, for kernels of order 2 (uniform) and 4 (from two uniforms), with one bandwidth or with the best bandwidth at each x, for n up to 1e12. f is known, so there is no simulation.
Expected by scaling: one bandwidth has the exponent (1-2b)/(2-2b) for both orders. Local bandwidths of order r have min(2r/(2r+1), (1-2b)/(1-b)), with a log at b = 1/(2r+2), and the order stops to matter above that.
This needs h(x) <= c x. Without such a limit, as here, some larger bandwidths have no bias at all where f is convex, and the best bandwidths use them. So the local columns fit the expected exponents only for b >= 1/4."""
import numpy as np
def run(b):
    F=lambda x: np.sign(x)*np.abs(x)**(1-b)
    def G(x):                                   # primitive of the reflected f
        k=np.floor((x+1)/2); y=x-2*k; return 2*k+F(y)
    x=np.r_[np.geomspace(1e-34,.02,2400),np.linspace(.02,1,700)[1:]]; w=np.gradient(x); f=(1-b)*x**-b
    h=np.geomspace(1e-34,.5,1000)[:,None]
    A=lambda h:(G(x+h)-G(x-h))/(2*h)
    a1=A(h); a2=A(2*h); near=h<1e-4*x           # cancellation: use the Taylor term
    c=f*b*(b+1)/x**2; d=c*(b+2)*(b+3)/x**2
    b2=np.where(near,c*h**2/6,a1-f); b4=np.where(near,-4*d*h**4/120,(4*a1-a2)/3-f); a1=np.where(near,f,a1); a2=np.where(near,f,a2)
    v2=a1/(2*h); inner=7/12; outer=1/12         # K=(4B_h-B_2h)/3
    v4=(inner**2*a1*2*h+outer**2*(a2*4*h-a1*2*h))/h**2
    out=[]
    for n in 10.**np.arange(3,13): 
        r=[]
        for B,V in ((b2,v2),(b4,v4)):
            L=B**2+V/n; r+=[((L*w).sum(1)).min(),(L.min(0)*w).sum()]
        out.append(r)
    return np.log10(np.array(out))
print('exponents, measured between 1e9 and 1e12, and expected'); print('beta | fixed 2, fixed 4 (expected) | local 2 (expected) | local 4 (expected)')
for b in (.05,.1,.15,.2,.25,.3,.4):
    L=run(b); s=-(L[9]-L[6])/3; g=(1-2*b)/(1-b); print(b,'|',*s[[0,2]].round(3),f'({g/2:.3f}) |',s[1].round(3),f'({min(.8,g):.3f}) |',s[3].round(3),f'({min(8/9,g):.3f})')
