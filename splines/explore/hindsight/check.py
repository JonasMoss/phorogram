# Independent check of cont: brute force by dense least squares on a tiny problem, and equal knots against h^4/720.
import numpy as np, itertools
def loss(kn,N=None):
    # exact Gram matrix, load of g=x^2/2, for hats on kn
    k=len(kn);G=np.zeros((k,k));b=np.zeros(k)
    for i in range(k-1):
        a,c=kn[i],kn[i+1];L=c-a
        G[i,i]+=L/3;G[i+1,i+1]+=L/3;G[i,i+1]+=L/6;G[i+1,i]+=L/6
        x,w=np.polynomial.legendre.leggauss(4);t=(a+c)/2+L/2*x;w=w*L/2
        b[i]+=sum(w*(c-t)/L*t**2/2);b[i+1]+=sum(w*(t-a)/L*t**2/2)
    T=kn[-1];return T**5/20-b@np.linalg.solve(G,b),G
for h in (1.,2.825):
    kn=np.arange(41)*h;print(h,loss(kn)[0]/kn[-1],h**4/720)
import subprocess,os
o=subprocess.run("./cont 4 4 40 7 1 9 40 4 .1 0".split(),env=dict(os.environ,KN="1",PATHOUT="1"),capture_output=True,text=True).stdout.splitlines()
A=np.array([[0,0]]+[list(map(float,l.split()[1:])) for l in o if l.startswith("path")])
kn=sorted(map(float,[l for l in o if l.startswith("knots")][0].split(":")[1].split()))
kn=np.array([0.]+kn) if kn[0]>0 else np.array(kn)
bias,G=loss(kn);z=np.zeros(len(kn))
for i in range(len(kn)-1):
    p,q=int(kn[i]*4),int(kn[i+1]*4);u,m=A[q]-A[p];L=kn[i+1]-kn[i];B=(m-kn[i]*u)/L;z[i+1]+=B;z[i]+=u-B
print("dense",(bias+z@np.linalg.solve(G,z))/40,"recursion",o[-1]); print(kn)
