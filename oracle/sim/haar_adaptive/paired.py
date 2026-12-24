"""Paired iid linear experiment by exact multinomial counts. Fixed design f0=.5+x."""
import numpy as np
import csv
rng=np.random.default_rng(27145)
T=2.65
J=.6*(1.5**(5/3)-.5**(5/3))
def F(x): return x*(1+x)/2
def sample(n,reps):
    m=round(n**(1/3)*1.5*(1.5**(2/3)-.5**(2/3))/T)
    x=np.linspace(.5**(2/3),1.5**(2/3),m+1)**1.5-.5
    x[0],x[-1]=0,1
    h=np.diff(x)
    edges=x[:-1,None]+h[:,None]*[0,.4,.5,.6]
    probs=np.diff(F(np.r_[edges.ravel(),1]))
    chunks=[]
    for start in range(0,reps,500):
        c=rng.multinomial(n,probs,size=min(500,reps-start)).reshape(-1,m,4)
        mass=c.sum(2)/n
        base=h**3/12+(mass-np.diff(F(x)))**2/h
        p=np.array([.4,.5,.6])
        d=np.cumsum(c,axis=2)[:,:,:3]/n-mass[:,:,None]*p
        v=h[:,None]*p*(1-p)
        beta=-h[:,None]*v/2
        gain=(2*d*beta-d*d)/v
        # estimate slope from counts below 1/2 using additional binomial draw
        ed=np.r_[edges.ravel(),1]
        j=np.searchsorted(ed,.5)-1
        flat=c.reshape(len(c),-1)
        below=flat[:,:j].sum(1)+rng.binomial(flat[:,j],np.clip((F(.5)-F(ed[j]))/probs[j],0,1))
        slope=np.clip(8*(.5-below/n),-2,2)
        pg=(2*d*beta*slope[:,None,None]-d*d)/v
        def pick(scores,idx):
            a=np.argmax(scores[:,:,idx],axis=2)
            return np.where(scores[:,:,idx].max(2)>0,np.take_along_axis(gain[:,:,idx],a[:,:,None],axis=2)[:,:,0],0)
        idx=[0,2]
        b=base.sum(1)
        g=np.maximum(gain,0)
        losses=np.column_stack([b,b-g[:,:,1].sum(1),b-g[:,:,idx].sum(1).max(1),b-pick(gain,idx).sum(1),b-pick(pg,idx).sum(1),b-g.max(2).sum(1)])
        assert np.all(losses[:,3] <= np.minimum(losses[:,2],losses[:,4])+1e-12)
        assert np.all(losses[:,5] <= np.minimum(losses[:,1],losses[:,3])+1e-12)
        chunks.append(losses*n**(2/3)/J)
    y=np.vstack(chunks)
    for key,v in zip(['whole','mid','global40or60','local40or60','slopePilot','local40_50_60','globalMinusLocal'],[*y.T,y[:,2]-y[:,3]]):
        yield [n,m,reps,key,v.mean(),v.std(ddof=1)/np.sqrt(reps)]
if __name__=='__main__':
    with open('paired.csv','w') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow(['n','blocks','reps','rule','scaled','se'])
        for n,r in [(500,30000),(8000,30000),(125000,20000),(8000000,10000)]:
            w.writerows(sample(n,r))
