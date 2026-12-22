import numpy as np,glob
names=["bins","cross","rho.05","rho.1","rho.2"]
R={}
for M in (50,100,200,400):
    a=[np.loadtxt(f) for f in sorted(glob.glob(f"lat_{M}_*.txt*"))]
    ss=list(dict.fromkeys(a[0][:,1])); X=[]
    for x in a:
        n=len(x)//len(ss); X.append(x[:n*len(ss)].reshape(n,len(ss),-1))
    X=np.concatenate(X); n=len(X); m=X.mean(0)
    print(f"\nM={M} reps={n} units={X[0,0,2]*n:.0f} longest bin={X[:,:,9].max()}")
    for i,s in enumerate(ss):
        r=X[:,i,3:8]-X[:,0,3:8]*(m[i,3:8]/m[0,3:8]); 
        print(f"s={s:<5g}"," ".join(f"{names[k]} {m[i,3+k]:.4f}({X[:,i,3+k].std()/n**.5:.4f}) /Phi0 {m[i,3+k]/m[0,3+k]:.4f}({r[:,k].std()/n**.5/m[0,3+k]:.4f})" for k in (0,1,3)))
