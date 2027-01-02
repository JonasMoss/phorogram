import numpy as np
# Thm 3(d): try to beat rho_K with position dependent, zero row sum weights (Gaussian counts, f const locally: V-normalised, averaged over offsets)
# optimise: maximise Cov(Z,D~)/sd for generic w on a long circle, K=1,2 : random ascent through linear algebra
def sup(K,M=12,seed=0):
    # variables w_{i,i+l}; Var Z~ = Var Z - Var<Z>; if w varies with G erratically, <Z> has less variance, so take worst case Var Z~ >= Var Z - Var<Z>.
    # model: G-independent pattern of period M in i. avg over window kernel: qbar(t)= mean_i sum_l w_il Lam(t-l)
    idx=[(i,l) for i in range(M) for l in range(K+1)]
    n=len(idx); ip=lambda a,b:{0:2/3,1:1/6}.get(abs(a-b),0)
    # quad: 1/M sum_{i,l in -K..K} w^2 - int qbar^2
    ent=[]
    full=np.zeros((M*(2*K+1),n))
    for v,(i,l) in enumerate(idx):
        full[i*(2*K+1)+K+l,v]=1
        if l: full[((i+l)%M)*(2*K+1)+K-l,v]=1
    Q=full.T@full/M
    avg=np.zeros((2*K+1,M*(2*K+1)))
    for i in range(M):
        for l in range(2*K+1): avg[l,i*(2*K+1)+l]=1/M
    G=np.array([[ip(a,b) for b in range(-K,K+1)] for a in range(-K,K+1)])
    Ab=avg@full; Q=Q-Ab.T@G@Ab
    c=Ab[K]*1.0-np.array([ip(0,b) for b in range(-K,K+1)])@Ab
    R=np.array([[full[i*(2*K+1)+l,v] for l in range(2*K+1)] for i in range(M) for v in range(n)]).reshape(M,n,2*K+1).sum(2)
    U,S,Vt=np.linalg.svd(R);N=Vt[(S>1e-9).sum():].T
    Qr=N.T@Q@N;cr=N.T@c
    return np.sqrt(cr@np.linalg.pinv(Qr)@cr*3)
for K in(1,2,3): print(K,sup(K),np.sqrt(1-3/((K+1)*(2*K+1)*(2*K+3))))
