import numpy as np
rng=np.random.default_rng(1)
# white noise Y = mu + sigma*xi on [0,1], m cells; mu=x; gap=2<g-mu,e>, loss=|g-mu|^2
m=4000;x=(np.arange(m)+.5)/m;mu=x
def iso(y):
    v=[];w=[]
    for a in y:
        v.append(a);w.append(1)
        while len(v)>1 and v[-2]>=v[-1]:
            s=w[-1]+w[-2];v[-2]=(v[-2]*w[-2]+v[-1]*w[-1])/s;w[-2]=s;v.pop();w.pop()
    return np.repeat(v,w)
def two(y):
    S=np.cumsum(y);k=np.arange(1,m);g=S[:-1]**2/k+(S[-1]-S[:-1])**2/(m-k);i=g.argmax()+1
    return np.r_[np.full(i,y[:i].mean()),np.full(m-i,y[i:].mean())]
for s in(.03,.01,.003):
    r={'mono':[],'two':[]}
    for _ in range(400):
        e=s*np.sqrt(m)*rng.normal(size=m);y=mu+e
        for n,g,v0 in(('mono',iso(y),0),('two',two(y),1/48)):
            r[n].append((np.mean((g-mu)**2)-v0,2*np.mean((g-mu)*e)))
    print(s,{n:(np.round(np.mean(a,0),6),round(np.mean(a,0)[1]/np.mean(a,0)[0],2)) for n,a in r.items()})
