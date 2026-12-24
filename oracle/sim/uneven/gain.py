"""Random test of Lemma 6 of oracle/notes/uneven-menus.md, and of the two facts in Lemma 5.
python3 gain.py > gain.txt   (numpy only)"""
import numpy as np
g=np.random.default_rng(1)
# 1. The gain when a cluster k_1<=...<=k_m near p is replaced by p. The proof gives
#    gain >= 2 kappa max(y,y') - C d, C = 2 s_l^2 + 2 s_r^2 + (alpha+beta+2d)^2/4 ... here the exact remainder is used:
#    2 s^2 d for the cross term, s_l^2 d + s_r^2 d for the shift, and the growth of the cubes.
worst=1e9; tight=1e9; bad=0; N=200000
for _ in range(N):
    al,be=g.uniform(.1,3,2); d=10**g.uniform(-6,-1.6); m=g.integers(1,5)
    k=np.sort(g.uniform(-d,d,m)); d=max(abs(k[0]),abs(k[-1])); sl=g.normal()*2; kap=10**g.uniform(-2,.5); sr=sl+kap
    y=np.abs(g.normal(size=m))*10**g.uniform(-4,-.5)           # W(p)-W(k_i), any heights >= 0
    x=np.r_[-al,k,be]; w=np.r_[-sl*al,-y,sr*be]; L=np.diff(x); D=np.diff(w)
    if (L<=0).any(): continue
    old=(L**3/12+D**2/L).sum(); new=al**3/12+be**3/12+sl**2*al+sr**2*be
    M=max(y[0],y[-1]); C=2*max(sl**2,sr**2)+sl**2+sr**2+((al+d)**2+(be+d)**2)/4
    s=old-new-2*kap*M+C*d; bad+=s<-1e-9*(1+old); worst=min(worst,s)
print(f"gain >= 2 kappa max(y,y') - C d with C = 2max(s^2)+s_l^2+s_r^2+((a+d)^2+(b+d)^2)/4: {bad} failures in {N}, least slack {worst:.2e}")
# 2. zeta-maxima of a walk: number per unit length against 1/(pi zeta), and the law of the depth at distance zeta
#    on the right, which must be that of a meander of length zeta at its end: P(depth>y)=exp(-y^2/(2 zeta)).
n=2**22; dt=1/4096; W=np.cumsum(g.normal(size=n))*dt**.5
from collections import deque
for zeta in (1/16,1/4,1):
    h=int(zeta/dt)
    def fmax(a):                                  # maximum over a window of h points that starts at i
        b=a.copy(); L=1
        while 2*L<=h: b[:-L]=np.maximum(b[:-L],b[L:]) ; L*=2
        r=b.copy(); r[:len(b)-(h-L)]=np.maximum(b[:len(b)-(h-L)],b[h-L:]); return r
    f=fmax(W); i=np.arange(h,n-2*h); ok=(W[i]>f[i+1])&(W[i]>f[i-h]); p=i[ok]
    cnt=len(p)/(len(i)*dt); u=np.exp(-(W[p]-W[p+h])**2/(2*zeta)); v=np.exp(-(W[p]-W[p-h])**2/(2*zeta))
    print(f"zeta {zeta:<7} maxima per unit {cnt:.4f} ({len(p)**.5/(len(i)*dt):.4f})  1/(pi zeta) {1/np.pi/zeta:.4f}   mean of exp(-depth^2/2zeta) right {u.mean():.3f} left {v.mean():.3f} (1/2)  correlation {np.corrcoef(u,v)[0,1]:.3f} (0), error {len(p)**-.5:.3f}")
