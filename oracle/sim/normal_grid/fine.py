"""Grids beyond n^(3/4) on [0,1], f = 1 + cos(pi x)/2, least and largest count of the oracle and least count of a reflected pilot with nb^3 = 10.
Run: python3 fine.py /tmp/fit.so"""
from normal import *
L=lib(sys.argv[1]); rng=np.random.default_rng(3)
for n,Gs in ((10**4,(10**3,10**4,10**5)),(10**5,(5600,31600,100000))):
    for G in Gs:
        x=np.arange(G+1)/G; p=np.diff(x+.5*np.sin(np.pi*x)/np.pi); w=np.exp(-.5*(np.pi*np.arange(G+1)*(10/n)**(1/3))**2); r=[]
        for _ in range(8):
            N=rng.multinomial(n,p/p.sum()); g=np.fft.irfft(np.fft.rfft(np.r_[N,N[::-1]])*w,2*G)[:G]; Nr=N[::-1]  # cells from the low end
            r.append([occ(half(Nr,q[::-1],n,1/G,d,L),Nr).sum() for q,d in ((p*n,1e-7),(p*n,-1e-7),(g,1e-7))])
        r=np.array(r)/(n**(4/15)*G**.2); print("n=%.0e G=n^%.2f  count/(n^(4/15)G^(1/5)): m-=%.3f m+=%.3f pilot m-=%.3f  (se<=%.3f)"%(n,math.log(G)/math.log(n),*r.mean(0),(r.std(0,ddof=1)/8**.5).max()),flush=True)
