"""Expected losses per unit length and Monte Carlo SE by independent path."""
import numpy as np,sys,csv
from collections import defaultdict
def report(path):
    paired=path.endswith("pairs.csv")
    data=defaultdict(list)
    with open(path) as f:
        for i,row in enumerate(csv.DictReader(f)):
            rep,k,d,p,L,m,B,N,X,stuck,fall=map(float,row.values())
            x=m/L; r=1.5/6**(1/3)
            vals=[x,B/L,N/L,(B+N)/L,(B+N)/L-r,x+1/(12*x*x)-r,B/L-1/(12*x*x),(N-m)/L,X/(2*L),(N-m+X/2)/L,stuck/m,fall/m]
            assert abs(sum(vals[5:8])-vals[4])<1e-10
            key=d,p,int(k),L
            if paired:
                assert rep==i//2
                if i%2==0:
                    prev=np.array(vals)
                    assert m==24
                    data['fixed',*key].append(vals)
                else:
                    data['free',*key].append(vals)
                    data['free-fixed',*key].append(vals-prev)
            else:
                data['free',*key].append(vals)
    for key,values in sorted(data.items()):
        a=np.array(values)
        yield (*key,len(a),*[v for pair in zip(a.mean(0),a.std(0,ddof=1)/np.sqrt(len(a))) for v in pair])
if __name__=='__main__':
    out=csv.writer(sys.stdout,lineterminator='\n')
    names='density B N risk gap count spacing reuse cross optimism stuck falling'.split()
    out.writerow(['fit','delta','price','rate','horizon','paths']+[v for n in names for v in [n,n+'_se']])
    for path in sys.argv[1:]:out.writerows(report(path))
