"""Size of the dyadic tree in rule-for-rough-densities.md, section 3: halve while the best line has squared error > 1/n.
f is the zigzag of which-densities.py, with f' = 0 almost everywhere. Prints pieces/n^{1/3} and n^{2/3} error.
Run: python3 rule-for-rough-densities.py (a few seconds)"""
import importlib.util,pathlib
import numpy as np
s=importlib.util.spec_from_file_location('w',pathlib.Path(__file__).with_name('which-densities.py'));w=importlib.util.module_from_spec(s);s.loader.exec_module(w)
def tree(f,lam):
    L,Y=f;e=np.r_[0,np.cumsum(L)];e/=e[-1];m=(e[1:]+e[:-1])/2;d=np.diff(e);Y=Y-.5
    P=[np.r_[0,np.cumsum(v*d)] for v in (Y,Y*m,Y*Y)];D=[Y,None,Y*Y]
    def I(x):
        i=np.clip(np.searchsorted(e,x,side='right')-1,0,len(Y)-1);t=x-e[i]
        return P[0][i]+Y[i]*t,P[1][i]+Y[i]*t*(x+e[i])/2,P[2][i]+Y[i]**2*t
    a=np.zeros(1);h=1.;n=0;err=0.
    while len(a):
        A,B=I(a),I(a+h);z=[q-p for p,q in zip(A,B)];c=a+h/2
        E=np.maximum(z[2]-z[0]**2/h-12*(z[1]-c*z[0])**2/h**3,0);k=E>lam
        n+=(~k).sum();err+=E[~k].sum();a=np.r_[a[k],a[k]+h/2];h/=2
    return n,err
for r in (16,32,64):
    f=w.build(5 if r==16 else 4,w.Z,1/r)
    for n in 10**np.arange(2,7.1,1):
        L,e=tree(f,1/n);print(f'ratio 1/{r}  n=1e{np.log10(n):.0f}  pieces/n^(1/3) {L/n**(1/3):.2f}  n^(2/3) error {e*n**(2/3):.2f}')
