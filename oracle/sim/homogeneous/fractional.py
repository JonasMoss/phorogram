"""Paired fractional secant experiments. No certification of expectations."""
import csv,sys,math,itertools
from collections import Counter
import numpy as np
R=1.5/6**(1/3)
h=1/64

def correction(t,q):
    if q==1: return 0.
    assert (1+q)*t>=2
    k=(1-q)/t
    x=t/(2*(1-q)*math.sqrt(1+h))
    return (16*k*(1+h)/h*math.exp(-x*x/2)/math.sqrt(2*math.pi)
            /x**3/(-math.expm1(-1.5*h*x*x)))

def two_edge(t,q):
    if q==1: return 0.
    k=(1-q)/t
    x=1/(2*k*math.sqrt(.5+h))
    d=32*k*(1+2*h)/h*math.exp(-x*x/2)/math.sqrt(2*math.pi)/x**3/(-math.expm1(-.75*h*x*x))**2
    return min(d,correction(t,q))

def load(path):
    rows={}
    with open(path) as fp:
        for r in csv.DictReader(fp):
            key=tuple(float(r[k]) for k in ('t','price','q'))
            a=rows.setdefault(key,[])
            assert int(r['rep'])==len(a)
            a.append(tuple(float(r[k]) for k in ('gap','dt','ds')))
    return {k:np.array(a) for k,a in rows.items()}

def matrix(rows,face,q,bound):
    # Symmetric matrix for the normalised quadratic chord test per path.
    # w'Mw equals the score margin in eq. (2) divided by q.
    x=np.array([(t,p/t) for t,p in face])
    a=np.stack([rows[t,p,q] for t,p in face],axis=1)
    d=(a[:,:,0]-[bound(t,q)+1e-7 for t,p in face])/q-R*x[:,0]**(-1/3)
    g=a[:,:,1:]/q
    H=((g[:,:,None]-g[:,None,:])*(x[:,None]-x[None,:])).sum(axis=-1)
    return (d[:,:,None]+d[:,None,:]-H)/2

def worst(m):
    M=m.mean(axis=0)
    best=math.inf
    for size in (1,2,3):
        for ix in itertools.combinations(range(3),size):
            mat=np.ones((size+1,size+1))
            mat[:-1,:-1]=M[np.ix_(ix,ix)]
            mat[-1,-1]=0
            try: u=np.linalg.solve(mat,np.r_[np.zeros(size),1])[:-1]
            except np.linalg.LinAlgError: continue
            if min(u)<-1e-10: continue
            w=np.zeros(3)
            w[list(ix)]=u
            if w@M@w<best: best=w@M@w; weights=w
    return weights,best

def cells(rows):
    ts,ps,qs=[sorted(set(x),reverse=(i==2)) for i,x in enumerate(zip(*rows))]
    assert len(rows)==len(ts)*len(ps)*len(qs)
    for p,v in zip(ps,ps[1:]):
        for t,u in zip(ts,ts[1:]):
            for j,m in enumerate([(t,v),(u,p)]):
                yield (t,u,p,v,j),[(t,p),m,(u,v)],qs

def se(y): return y.std(ddof=1)/math.sqrt(len(y))

def evaluate(train,test,path,bound=correction):
    summary=[]
    with open(path,'w') as fp:
        wr=csv.writer(fp,lineterminator='\n')
        wr.writerow('t0 t1 price0 price1 half selected_q fixed1 fixed085 fixed08 fixed075 fixed07 selected se worst_t worst_price paired_gain_at_selected_point paired_se smallest_matrix_entry'.split())
        for key,face,qs in cells(train):
            assert qs==[1,.85,.8,.75,.7]
            q=max(qs,key=lambda s:worst(matrix(train,face,s,bound))[1])
            mats={s:matrix(test,face,s,bound) for s in qs}
            w,val=worst(mats[q])
            y=w@mats[q]@w
            diff=y-w@mats[1]@w
            t,s=w@np.array([(t,p/t) for t,p in face])
            values=[worst(mats[j])[1] for j in qs]
            row=(*key,q,*values,val,se(y),t,t*s,diff.mean(),se(diff),mats[q].mean(0).min())
            wr.writerow(row)
            summary.append(row)
    a=np.array(summary)
    print(path,Counter(a[:,5]),'fixed and adaptive minima',a[:,6:12].min(0))
    print('worst row',summary[a[:,11].argmin()])
    print('matrix minimum',a[:,-1].min(),'improved cells',sum(a[:,11]>a[:,6]))
    return a

if __name__=='__main__':
    train,test=map(load,sys.argv[1:3])
    assert train.keys()==test.keys()
    evaluate(train,test,'fractional.csv')
    evaluate(train,test,'fractional-two.csv',two_edge)
