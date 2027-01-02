# The conditional mean and variance of the far noise given the points in [-R,R) (section 5): exact simulation, exponential and Laplace tails.
import numpy as np
r=np.random.default_rng(3)
for dom,A,R2 in (("expon",.5,.5),("laplace",.25,.25)):
    for m0 in (30,100,300):
        n=round(6*m0**3/A); V=2*R2*m0/n**2; R=1; e=np.arange(R*m0,40*m0+1)/m0
        S=np.exp(-e)*(1 if dom=="expon" else .5); p=-np.diff(S); D=np.zeros(4000)
        for s in range(1 if dom=="expon" else 2):   # the two sides, Poisson counts (independent of the near ones)
            for a in range(4000): N=r.poisson(n*p); D[a]+=m0/n**2*((N-n*p)**2-n*p*(1-p)).sum()
        f2=(p*p).sum()*m0*(1 if dom=="expon" else 2)
        print("%-8s m0=%4d  mean/sqrt V %.3f  sd/sqrt V %.3f  sqrt(far share of int f^2) %.3f  sd/gamma_n %.3f"%(dom,m0,D.mean()/V**.5,D.std()/V**.5,(f2/R2)**.5,D.std()/np.sqrt(V/2*np.log(m0))))
