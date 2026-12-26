import numpy as np
# exact Gaussian-count covariances of criterion noise (quadratic+full linear part incl. ends) on [0,1]
def dens(name):
    if name=='lin':
        a=1.6; return (lambda x:1+a*(x-.5)),(lambda x:x+a*(x*x-x)/2),(lambda x:a+0*x)
    if name=='tent': # kink, f(0)>0
        f=lambda x:.4+2.4*np.minimum(x,1-x)
        F=lambda x:np.where(x<.5,.4*x+1.2*x*x,1-(.4*(1-x)+1.2*(1-x)**2))
        return f,F,(lambda x:np.where(x<.5,2.4,-2.4))
def terms(m,F,kind,a=None):
    """returns list of (cells, matrix A, step coefs): form = xi'A xi/(n^2 h)"""
    if kind=='lag':
        K=len(a)-1; s=a[0]+2*sum(a[1:]); A=s*np.eye(m)
        for l in range(1,K+1):
            i=np.arange(m-l)
            A[i,i]-=a[l];A[i+l,i+l]-=a[l];A[i,i+l]+=a[l];A[i+l,i]+=a[l]
        return m,A*m
    if kind=='dbl': # T0(G/2)-T0(G) on 2m cells
        M=2*m;A=2*np.eye(M)
        J=np.kron(np.eye(m),np.ones((2,2)));return M,(A-J)*m
def run(name,m0,step,cnt):
    f,F,df=dens(name)
    t=(np.arange(400000)+.5)/400000
    A=np.mean(df(t)**2);n=6*m0**3/A;nf=np.mean(f(t)**2);r=np.mean(df(t)**2*f(t))/A/nf
    V=2*nf*m0/n**2
    ms=m0+step*(np.arange(cnt)-cnt//2)
    rules={'_':('lag',[1.]),'lscv':('lag',[-1.]),'energyG':('lag',[4/3,-1/6]),'bcv':('lag',[2.,-1.]),
     'K2':('lag',[-2*(-(8+5)/34),-8/34,-5/34]),'dbl':('dbl',None)}
    th={'_':0,'lscv':-(1+3*r)**-.5,'energyG':9/np.sqrt(82+108*r),'bcv':3/10**.5,'K2':np.sqrt(34/35),'dbl':-(1/6)/np.sqrt((2/3+.75*r)/3)}
    def build(kind,a):
        out=[]
        for m in ms:
            M,B=terms(m,F,kind,a);e=np.linspace(0,1,M+1);p=np.diff(F(e))
            c=2*B@p  # linear coefficient (step fn), on (P_n-P)
            if kind=='lag': s=a[0]+2*sum(a[1:])
            else: s=0
            out.append((e,p,B,c,s))
        return out
    def ov(e,e2):
        lo=np.maximum(e[:-1,None],e2[None,:-1]);hi=np.minimum(e[1:,None],e2[None,1:])
        return np.where(hi>lo,F(np.maximum(hi,lo))-F(lo),0)
    x=(np.arange(60000)+.5)/60000;fx=f(x)/60000
    def lin(o):
        e,p,B,c,s=o; i=np.minimum((x*len(p)).astype(int),len(p)-1); return c[i]-2*s*f(x)
    def cov(O,P):
        C=np.zeros((cnt,cnt));Lq=C.copy()
        GO=np.array([lin(o) for o in O]);GP=np.array([lin(o) for o in P])
        Lq=(GO*fx)@GP.T/n-np.outer(GO@fx,GP@fx)/n
        for i,o in enumerate(O):
            for j,q in enumerate(P):
                W=ov(o[0],q[0]);C[i,j]=2/n**2*np.sum((o[2]@W)*(W@q[2]))
        return C,Lq
    D=build('lag',[1.])
    # D has no linear part
    def tc(C): return C-C.mean(0)-C.mean(1)[:,None]+C.mean()
    CD=tc(cov(D,D)[0]);
    print(name,'m0',m0,'r',round(r,3),'3 VarD~/V',round(3*np.trace(CD)/cnt/V,3))
    for k,(kd,a) in rules.items():
        if k not in('bcv','K2'): continue
        Z=build(kd,a);q,l=cov(Z,Z);Q=tc(q);L=tc(l);X=tc(cov(Z,D)[0])
        rho=np.trace(X)/np.sqrt(np.trace(Q+L)*np.trace(CD))
        off=np.abs(Q+L-np.diag(np.diag(Q+L))).max()/np.diag(Q+L).mean()
        print(' ',k,'corr %.4f theory %.4f | quad/V %.4f lin/V %.4f maxoff %.3f'%(rho,th[k],np.trace(Q)/cnt/V,np.trace(L)/cnt/V,off))
run('tent',1100,11,8)
