# usage: python3 analyze.py file...   (outputs of adapt). Means over paths, standard errors, both routes to c.
import sys,math
import numpy as np
G=0.5825971579390107  # -zeta(1/2)/sqrt(2 pi)
d={}
for f in sys.argv[1:]:
    for l in open(f):
        t=l.split('|')[0].split()
        if len(t)!=36: continue
        try: d.setdefault((t[0],t[1]),{})[int(t[2])]=[float(x) for x in t[4:]]
        except ValueError: pass
J=max(max(x) for x in d.values()); j0=min(min(x) for x in d.values())
D=np.array([[x[j] for j in range(j0,J+1)] for x in d.values() if len(x)==J+1-j0])
n=len(D); M=D.mean(0); S=lambda a:a.std(0,ddof=1)/math.sqrt(n)
print("paths",n)
F=D[:,:,0]+D[:,:,1]
print(" j  phi        se      bias/phi  bins   beta(r)  se     same with c*2gamma | c from phi(r/2)-phi(r) se | c from excess over last level se | sign changes")
f=1/(2**.5-1)
for i in range(J+1-j0):
    j=j0+i; r=2.**j; o="%2d %.6f %.6f %.4f %7.3f  %.4f %.4f  %.4f"%(j,F[:,i].mean(),S(F[:,i]),M[i,0]/F[:,i].mean(),M[i,2],M[i,3],S(D[:,i,3]),2*G*M[i,3])
    if i:
        y=(F[:,i-1]-F[:,i])*r**.5*f; o+=" | %.4f %.4f"%(y.mean(),S(y))
    else: o+=" | --"
    if j<J:
        y=(F[:,i]-F[:,-1])/(r**-.5-2.**(-J/2)); o+=" | %.4f %.4f"%(y.mean(),S(y))
    else: o+=" | --"
    print(o+" | %.3f"%M[i,4])
print("net kinks beta_rho(r) between the bins of length >= rho, rho = 2^-q")
print(" j "+"".join("   q=%-2d "%q for q in range(13)))
for i in range(J+1-j0): print("%2d "%(j0+i)+"".join(" %.4f "%M[i,5+q] for q in range(13)))
print("se "+"".join(" %.4f "%S(D[:,-1,5+q]) for q in range(13)))
print("share of length in bins < rho")
for i in range(J+1-j0): print("%2d "%(j0+i)+"".join(" %.4f "%M[i,18+q] for q in range(13)))
print("longest bin",D[:,:,31].max())
