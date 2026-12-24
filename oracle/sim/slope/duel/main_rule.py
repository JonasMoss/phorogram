import os,sys;D=os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../penalized');sys.path.insert(0,D);os.environ['WIDTH_SOLVER']=D+'/width'
import numpy as np;from concurrent.futures import ProcessPoolExecutor;from relaxed import fit
dn,n,R,lam=sys.argv[1],int(float(sys.argv[2])),int(sys.argv[3]),float(sys.argv[4]);b=f'dat/{dn}_{n}'
c=np.fromfile(b+'.cdf');n2=c[-1];C=c[:-1];x=np.fromfile(b+'.x',count=R*n).reshape(R,n)
for q in range(R):
    e,h=fit(x[q],lam);i=np.rint(e*65536).astype(int);w=np.diff(e);print(f"{dn},{n},{q},residual (main) lam={lam:g},{n**(2/3)*(n2+(w*h)@h-2*h@np.diff(C[i]))},{len(h)}")
