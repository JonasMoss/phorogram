"""Bins for unbounded densities. For f = c x^(-b) on (0,1]: n^(2/3) times the exact mean loss of the
greedy bins (cut when bias = noise/2, which is best for a line), and 0.8255 J where J is finite. Then, for random rough f with zeros
and spikes, the largest ratio (mean f * bias of f) / (bias of f^2), which should be at most 1.
Run: python3 square.py"""
import numpy as np
def bias(b,e):                       # of x^(-b) on [1-e,1], times c
    c=1-b
    if e<1e-3: return (c*b)**2*e**3/12*(1+(b+1)*e)
    p=-np.expm1((1-b)*np.log1p(-e)) if e<1 else 1.
    q=c*c/(1-2*b)*(-np.expm1((1-2*b)*np.log1p(-e)) if e<1 else 1.)
    return q-p*p/e
def noise(b,e): return -np.expm1((1-b)*np.log1p(-e))/e if e<1 else 1.
# the exact noise of a bin with mass p is (p - p^2)/(n |I|). The cut ignores p^2, the loss does not
def greedy(b,n):
    r=1.0;tot=0;best=np.inf
    while True:                      # from right to left. The last bin [0,r] may be any of these
        A=r**(1-2*b);B=r**(-b)/n;best=min(best,tot+A*(bias(b,1.)-1/n)+B)
        if A*bias(b,1.)<=B/2: return n**(2/3)*best
        lo,hi=1e-12,1-1e-12          # share of [0,r] in the bin. For a line, bias = noise/2 is best
        for _ in range(60):
            m=(lo+hi)/2
            if A*bias(b,m)<B*noise(b,m)/2: lo=m
            else: hi=m
        tot+=A*(bias(b,lo)-noise(b,lo)**2*lo/n)+B*noise(b,lo);r*=1-lo
def J(b): return ((1-b)**2*b)**(2/3)*3/(1-4*b) if b<.25 else np.inf
for b in (.1,.2,.24,.3,.4): print('b=%.2f'%b,'0.8255 J = %.2f'%(.8255*J(b)),[round(float(greedy(b,n)),2) for n in (1e3,1e5,1e7,1e9,1e11)])
rng=np.random.default_rng(1);w=0
for _ in range(20000):
    k=rng.integers(2,30);f=np.exp(rng.normal(0,3,k))*(rng.random(k)<.6)
    if f.std()>0: w=max(w,f.mean()*f.std()/(f**2).std())
print('largest ratio',round(w,4))
