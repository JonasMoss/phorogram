"""The residual rules of ../penalized on the samples of data.R. Usage: residual.py dir law n lam [native]
The scales k, d and the budget come from the frozen `design` on its own dyadic grid. The histogram
and the trend are fitted to the counts on the grid G of the benchmark, a multiple of that grid.
With `native` everything is on the grid of `design`."""
import os,subprocess,sys,time
import numpy as np
here=os.path.dirname(os.path.abspath(__file__));sys.path.insert(0,os.path.join(here,'..','penalized'))
import relaxed,adaptive
from rank_one import design
proc=subprocess.Popen([os.environ['WIDTH_SOLVER']],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
def solve_width(count,k,B,m,pin=False,knots=None):
    """relaxed.solve_width with one running process"""
    row=[len(count),k if knots is None else -k,B,m,int(pin),*count]
    if knots is not None:
        assert len(knots)==k+1 and knots[0]==0 and knots[-1]==len(count) and min(np.diff(knots))>0
        row.extend(map(int,knots[1:-1]))
    proc.stdin.write(' '.join(map(str,row))+'\n');proc.stdin.flush()
    score,*ends=proc.stdout.readline().split()
    return float(score),np.array([0,*map(int,ends)])
relaxed.solve_width=adaptive.solve_width=solve_width
def main(dir,law,n,lam,native):
    n=int(n);M=16384;lam=float(lam)
    z=np.fromfile(f'{dir}/law_{law}');n2,F=z[0],z[1:]
    d=np.fromfile(f'{dir}/x_{law}_{n}');R=int(d[0]);d=d[2:].reshape(R,n+int(d[1])+2);G=128
    for r in range(R):
        x=d[r,:n]
        t0=time.perf_counter();c,k,dd,B,K=design(x,lam);g=len(c) if native else G;assert g%len(c)==0
        count=np.bincount((x*g).astype(int),minlength=g).tolist();t1=time.perf_counter()
        for name in ('adaptive residual','block residual'):
            t2=time.perf_counter()
            if name[0]=='a':cuts,_,guard=adaptive.select((count,k,dd,B,K),geometry='haar',charge=6)
            else:cuts,guard=relaxed.relaxed(count,k,dd,B,K)
            ms=1000*(time.perf_counter()-t2+t1-t0)
            assert cuts[0]==0 and cuts[-1]==g and min(np.diff(cuts))>0 and len(cuts)-1<=B
            w=np.diff(cuts)/g;D=np.diff(np.r_[0,np.cumsum(count)][cuts])/n;assert abs(D.sum()-1)<1e-12
            L=n2+np.sum(D/w*(D-2*np.diff(F[np.asarray(cuts)*(M//g)])))
            print(f"{law},{n},{r+1},{lam:g},{name}{' native' if native else ''},{L:.10g},{len(w)},{w.max():.5f},{int(guard)},{ms:.4g}")
main(*sys.argv[1:5],len(sys.argv)>5)
