import numpy as np
from scipy.special import softmax
def sizes(n):
    return np.unique(np.ceil(n**.25*np.array([.1,.2,.3,.4,.5,.65,.8,1,1.25,1.5,1.75,2,2.5,3,4,5,6,8])).astype(int))
def candidates(n,ks,cv):
    active=np.isin(ks,sizes(n))
    old=np.isin(ks,[1,2,3,4,5,6,8,10,12,16,20,24,32]+[max(3,round(c*n**.25)) for c in [.5,1,1.5]])
    cost=n*(cv+1)
    def blend(mask,p,temp=4):
        return softmax(np.where(mask,-(cost+p*ks)/temp,-np.inf),axis=1)
    w={'old':blend(old,2),'scaled':blend(active,2)}
    for cap in [False,True]:
        z=np.where(active,-(cost+2*(np.minimum(ks,2*n**.25) if cap else ks))/4,-np.inf)
        if cap:w['cap']=softmax(z,axis=1)
        w['both' if cap else 'shrink']=softmax(np.c_[z,np.full(len(cost),.5)],axis=1)[:,:-1]
    return w
