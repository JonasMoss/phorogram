"""Unbiased search degrees of freedom for n training points given n+1 draws."""
from fractions import Fraction
import numpy as np


def scales(c,level):
    """All deleted-sample design scores, with rational comparisons near ties."""
    n,G = int(c[0].sum()),c.shape[1]
    terms = []
    for j in range(level):
        k = 2**j
        q = G//k
        x = c.reshape(len(c),k,q)
        t = 2*np.arange(q)+1-q
        a = x.sum(2)
        b = x@t
        e = x@(t*t)
        u = k*(2*(n-1)-(a*(a-1)).sum(1))
        v = -3*k*(b*b-e).sum(1)
        terms.append((u,v,q*q-1))
    scores = np.array([u+v/d for u,v,d in terms])
    win = scores.argmin(0)
    for i in np.flatnonzero((abs(scores-scores.min(0))<1e-10*n*n).sum(0)>1):
        win[i] = min(range(level),key=lambda j: int(terms[j][0][i])+
                     Fraction(int(terms[j][1][i]),terms[j][2]))
    return 2**win


def paths(c,k,r,charge):
    """Batch the bounded-length trend DP over deletions at one effective scale."""
    N,G = c.shape
    n = int(c[0].sum())
    L = 4*k
    h = G//L
    p = np.pad(c.cumsum(1),((0,0),(1,0)))
    z = np.pad((c*(2*np.arange(G)+1)).cumsum(1),((0,0),(1,0)))
    x = np.arange(L)*h
    # Only interior starts at least two lattice steps from the ends can occur.
    fee = np.zeros((N,L))
    a = x[2:-1]
    fee[:,2:-1] = (p[:,a+r]-2*p[:,a]+p[:,a-r])**2/(2.*r)
    best = np.full((L+1,N),np.inf)
    prev = np.zeros((L+1,N),int)
    best[0] = 0
    # Multiply all costs by n^2/G.
    for j in range(2,L+1):
        i = np.arange(j-2,max(-1,j-9),-1)
        b = j*h
        a = i*h
        m = p[:,b,None]-p[:,a]
        t = z[:,b,None]-z[:,a]-(a+b)*m
        values = best[i].T+fee[:,i]+charge*n/G-m**2/(b-a)-3.*t**2/(b-a)**3
        prev[j] = i[values.argmin(1)]
        best[j] = values.min(1)
    out = []
    for i in range(N):
        j = L
        knots = [G]
        while j:
            j = prev[j,i]
            knots.append(j*h)
        out.append(tuple(reversed(knots)))
    return out


def groups(count,charge=6.):
    n = int(sum(count))-1
    level = 1
    while 8**level<n:
        level += 1
    G = 2**(level+level//4+1)
    if n<2 or len(count)!=G or min(count)<0:
        raise ValueError('need n+1 cell counts on the training grid for n >= 2')
    # The batch code uses int64 for centered moments and squared sums.
    if 12*(n+1)**2*G**2 >= 2**63:
        raise OverflowError("use wider integer arithmetic for this design")
    b = 1
    while (2*b)**3<=n:
        b *= 2
    active = np.flatnonzero(count)
    if b==1:
        return {(1,(0,G)):list(active)}
    c = np.tile(count,(len(active),1))
    c[np.arange(len(c)),active] -= 1
    ks = np.minimum(scales(c,level),b//2)
    result = {}
    for k in np.unique(ks):
        mask = ks==k
        for j,M in zip(active[mask],paths(c[mask],int(k),G//b,charge)):
            result.setdefault((k,M),[]).append(j)
    return result


def interaction(count,M):
    """For each cell, sum projection kernels against all other observations."""
    G = len(count)
    u = np.empty(G)
    for a,b in zip(M,M[1:]):
        t = 2*np.arange(b-a)+1-(b-a)
        c = count[a:b]
        u[a:b] = G/(b-a)*(sum(c)-1+3.*t*(c@t-t)/(b-a)**2)
    return u


def split(count,models):
    # Each unordered pair of deletion groups contributes once.
    count = np.asarray(count)
    N = int(count.sum())
    ans = np.zeros(3)
    if len(models)==1:
        return ans
    rows = []
    for (k,M),cells in models.items():
        w = np.zeros(len(count))
        w[cells] = count[cells]/N
        u = interaction(count,M)
        for old,P,v,t in rows:
            which = 0 if old!=k else 1 if len(P)!=len(M) else 2
            ans[which] += (w.sum()*v-v.sum()*w)@(u-t)
        rows.append((k,M,w,u))
    return ans*N/(N-2)


def search_df(count,charge=6.):
    """lambda=1, full Haar fee. Return scale, count and location contributions."""
    count = np.asarray(count)
    if not np.issubdtype(count.dtype,np.integer):
        raise ValueError('integer counts required')
    count = count.astype(np.int64)
    return split(count,groups(count,charge))
