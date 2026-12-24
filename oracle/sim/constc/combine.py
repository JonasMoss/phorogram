# usage: python3 combine.py DIR   (DIR has run12_*, run15_*, run18_*, run21_*.txt, outputs of adapt)
# Two level estimate: the many short runs (r <= 2^12) serve as control variates for the runs to 2^18, and these for the runs to 2^21.
import sys,math,glob
import numpy as np
G=0.5825971579390107; dirn=sys.argv[1]
def load(J):
    d={}
    for f in glob.glob("%s/run%d_*.txt"%(dirn,J)):
        for l in open(f):
            t=l.split()
            if len(t)==36: d.setdefault((t[0],t[1]),{})[int(t[2])]=[float(x) for x in t[4:]]
    return np.array([[x[j] for j in range(5,J+1)] for x in d.values() if len(x)==J-4])
R={J:load(J) for J in (12,15,18,21)}
print({J:len(R[J]) for J in R})
def ctrl(D): # controls, all from levels <= 12
    F=D[:,:,0]+D[:,:,1]; c=[F[:,7],D[:,7,2],D[:,7,3]]+[D[:,7,5+q] for q in range(6)]+[F[:,i]-F[:,i+1] for i in range(7)]+[D[:,3,3],D[:,3,7]]
    return np.array(c).T
X12=ctrl(R[12]); mu=X12.mean(0); cov=np.cov(X12.T)/len(X12)
def cv(D,y): # y: one number per path. returns estimate, standard error
    X=ctrl(D); n=len(y); Z=X-X.mean(0); b=np.linalg.lstsq(Z,y-y.mean(),rcond=None)[0]
    res=y-y.mean()-Z@b; return y.mean()+(mu-X.mean(0))@b, math.sqrt(res@res/(n-X.shape[1]-1)/n+b@cov@b)
P15=np.concatenate([R[15],R[18][:,:11]]) if len(R[15]) else R[18][:,:11]
def est(fun,j): # fun(D,i) at level j
    i=j-5
    if j<=12: y=fun(R[12],i); return y.mean(),y.std(ddof=1)/math.sqrt(len(y))
    if j<=15: return cv(P15,fun(P15,i))
    if j<=18: return cv(R[18],fun(R[18],i))
    a,s=cv(R[18],fun(R[18],13)); y=fun(R[21],i)-fun(R[21],13); return a+y.mean(),math.hypot(s,y.std(ddof=1)/math.sqrt(len(y)))
F=lambda D,i:D[:,i,0]+D[:,i,1]
print("beta(r), bins, net kinks beta_rho(r)")
for j in range(5,22):
    o="%2d "%j
    for col in [3,2]+[5+q for q in range(9)]: o+=" %.4f(%2.0f)"%((lambda e:(e[0],e[1]*1e4))(est(lambda D,i:D[:,i,col],j)))
    print(o)
print("c(r) from phi(r)-phi(r'), r'=2r | r'=2^15, 2^18")
f=1/(1-2**-.5); cr={}
for j in range(5,21):
    i=j-5; r=2.**j; D=R[12] if j<12 else P15 if j<15 else R[18] if j<18 else R[21]
    y=(F(D,i)-F(D,i+1))*r**.5*f; plain=(y.mean(),y.std(ddof=1)/math.sqrt(len(y)))
    cr[j]=cv(D,y) if 12<=j<18 else plain; o="%2d %.4f %.4f"%(j,*cr[j])
    for K,D in ((15,P15),(18,R[18])):
        if 8<=j<K: y=(F(D,i)-F(D,-1))/(r**-.5-2.**(-K/2)); o+=" | %d: %.4f %.4f"%((K,)+cv(D,y))
    print(o)
# fits c(r) = c + a r^-e, weighted, r >= 2^m
print("fits of c(r) = c + a r^-e to the first column (r, 2r), r >= 2^m : c, se, chi2, df")
for e in (.2,.25,.3,.375,.5):
  for m in (6,8,10):
    js=[j for j in cr if j>=m]; x=np.array([2.**(-j*e) for j in js]); y=np.array([cr[j][0] for j in js]); w=1/np.array([cr[j][1] for j in js])
    A=np.array([w,w*x]).T; b=np.linalg.lstsq(A,w*y,rcond=None)[0]; V=np.linalg.inv(A.T@A); print("e=%.3f m=%2d c=%.4f %.4f a=%.3f chi2 %.1f df %d"%(e,m,b[0],V[0,0]**.5,b[1],((w*y-A@b)**2).sum(),len(js)-2))
# fits beta(r) = beta + a r^-e, coupled over paths
print("fits of beta(r) = beta + a r^-e on levels m..21 (means over paths, then least squares)")
B=np.array([est(lambda D,i:D[:,i,3],j)[0] for j in range(5,22)])
for e in (.125,.18,.2,.22,.25):
  for m in (8,11,14):
    js=np.arange(m,22); x=2.**(-js*e); A=np.array([np.ones(len(js)),x]).T; b,res=np.linalg.lstsq(A,B[js-5],rcond=None)[:2]; print("e=%.3f m=%d beta=%.4f a=%.3f rms %.5f"%(e,m,b[0],b[1],math.sqrt(res[0]/len(js))))
# the least squares below use the means only, without weights
print("beta(r) = beta + a r^-e + b r^-2e, levels m..21")
for e in (.125,.1875,.2):
  for m in (8,10,12):
    js=np.arange(m,22); x=2.**(-js*e); A=np.array([np.ones(len(js)),x,x*x]).T; b,res=np.linalg.lstsq(A,B[js-5],rcond=None)[:2]; print("e=%.4f m=%d beta=%.4f a=%.3f b=%.3f rms %.5f"%(e,m,*b,math.sqrt(res[0]/len(js))))
print("net kinks beta_rho(r) = beta_rho + a r^-e, levels 14..21 and 16..21, by the best e and by e = 1/5, 2/5")
for q in range(1,6):
    T=np.array([est(lambda D,i:D[:,i,5+q],j)[0] for j in range(14,22)])
    def fit(e,m):
        js=np.arange(m,22); A=np.array([np.ones(len(js)),2.**(-js*e)]).T; b,res=np.linalg.lstsq(A,T[m-14:],rcond=None)[:2]; return b[0],math.sqrt(res[0]/len(js))
    o="rho=2^-%d last %.4f"%(q,T[-1])
    for m in (14,16):
        e=min(np.arange(.05,1.5,.01),key=lambda e:fit(e,m)[1]); o+=" | from %d: e=%.2f %.4f rms %.5f; 1/5: %.4f %.5f; 2/5: %.4f %.5f"%((m,e)+fit(e,m)+fit(.2,m)+fit(.4,m))
    print(o)
N=[est(lambda D,i:D[:,i,2],j)[0] for j in range(5,22)]
print("local exponent of the number of bins",*["%.3f"%math.log2(b/a) for a,b in zip(N,N[1:])])
for b0 in (.116,.128,.131,.134): print("local exponent of beta(r)-%.3f"%b0,*["%.3f"%math.log2((a-b0)/(b-b0)) for a,b in zip(B,B[1:])])
print("phi(r), sampling error 0.001:")
m12=F(R[12],7); print("phi(2^12) %.5f %.5f"%(m12.mean(),m12.std(ddof=1)/math.sqrt(len(m12))))
for j in (15,18): p=est(F,j); print("phi(2^%d) %.5f %.5f, minus .153 r^-1/2: %.5f"%(j,*p,p[0]-.153*2**(-j/2)))
