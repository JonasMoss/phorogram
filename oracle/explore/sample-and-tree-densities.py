#!/usr/bin/env python3
"""Checks for sample-and-tree-densities.md. Run: python3 sample-and-tree-densities.py (under a minute).

1. The prior of the lower bound, built for random bounded densities: the energy the proof needs can be sent, the lowest
   nodes first; the result is between 1/2 and 3/2; the exact second moment is below the bound of the proof.
2. Example 2: the posterior probability of the true place of a high spike, and the two costs.
3. Example 3: cost of the best tree with the price that follows the height, against the flat cost.
"""
import numpy as np
from scipy.optimize import linprog

rng = np.random.default_rng(1)


def haar(f):
    """Haar coefficients of a step function on 2^d cells. Node i has the children 2i, 2i+1, the root is 1."""
    N = len(f); avg = np.zeros(2*N); avg[N:] = f; b = np.zeros(N)
    for i in range(N-1, 0, -1):
        avg[i] = (avg[2*i]+avg[2*i+1])/2
        b[i] = (avg[2*i]-avg[2*i+1])/2*2.0**(-(i.bit_length()-1)/2)
    return avg, b


def best_tree(e, w):
    """Smallest sum of e outside the tree plus w in the tree, and the tree."""
    N = len(e); below = np.zeros(2*N); cost = np.zeros(2*N); cut = np.zeros(N, bool)
    for i in range(N-1, 0, -1):
        below[i] = e[i]+below[2*i]+below[2*i+1]
        c = w[i]+cost[2*i]+cost[2*i+1]
        cut[i] = c < below[i]; cost[i] = min(c, below[i])
    T = set(); stack = [1]
    while stack:
        i = stack.pop()
        if i < N and cut[i]:
            T.add(i); stack += [2*i, 2*i+1]
    return cost[1], T


def check_prior(f, n):
    """All three claims of section 3 and 4 of the proof, inside and outside the best tree. Energies in units 1/n."""
    avg, b = haar(f); N = len(b); M = max(f.max(), 1); c0 = 1/(42*M*M); e = n*b*b
    _, T = best_tree(e, np.ones(N))
    out = set()
    for i in range(1, N):
        if i not in T and e[i] > 1:
            j = i
            while j and j not in T:
                out.add(j); j //= 2
    used = []
    for F, inside in ((T, True), (out, False)):
        kids = lambda i: [j for j in (2*i, 2*i+1) if j in F]
        silent = {i for i in F if e[i] < .5 and len(kids(i)) == 1}
        chains = []
        for i in sorted(silent):
            if i//2 not in silent:
                c = [i]
                while (k := kids(c[-1])[0]) in silent: c.append(k)
                chains.append(c)
        s = sum(e[i] >= .5 for i in F)
        assert len(chains) <= 2*s and len(F)-len(silent) <= 2*s
        if not chains: continue
        send = [i for i in F if i not in silent]
        up = lambda i, c: i.bit_length() > c[-1].bit_length() and i >> (i.bit_length()-c[-1].bit_length()) == c[-1]
        pairs = [(i, k) for i in send for k, c in enumerate(chains) if up(i, c)]
        A = np.zeros((len(send), len(pairs))); B = np.zeros((len(chains), len(pairs)))
        for q, (i, k) in enumerate(pairs): A[send.index(i), q] = 1; B[k, q] = 1
        m = np.array([len(c) for c in chains])
        if inside: a = m/2
        else:  # the most that the chains can receive, at most m each
            r = linprog(-np.ones(len(pairs)), np.vstack([A, B]), np.r_[e[send], m], method="highs")
            a = B@r.x
            need = sum(e[i] for i in F if e[i] > 1)
            assert need <= 2*s+a.sum()+1e-6
            a = a*(1-1e-9)
        r = linprog([-i.bit_length() for i, _ in pairs], A, e[send], B, a, method="highs")
        assert r.status == 0, "the energy cannot be sent"
        sent = dict(zip(send, A@r.x))
        g = np.zeros(N)
        for i in send: g[i] = np.sign(b[i])*np.sqrt(c0*max(sent[i], 0)/n)
        for i in send:  # the lowest nodes first
            if sent[i] > 1e-6:
                assert all(sent[j] > e[j]-1e-5 for j in send if j > i and j >> (j.bit_length()-i.bit_length()) == i)
        h = np.ones(2*N)
        for i in range(1, N):
            t = g[i]*2.0**((i.bit_length()-1)/2); h[2*i] = h[i]+t; h[2*i+1] = h[i]-t
        assert .5 <= h[N:].min() and h[N:].max() <= 1.5
        x = {}
        for i in sorted(F, reverse=True):
            y = sum(x[j] for j in kids(i))
            x[i] = np.log1p(np.expm1(y)/2) if i in silent else 2*c0*max(sent[i], 0)+y
        X = sum(x[i] for i in F if i//2 not in F)
        assert X <= sum(2.0**(-m/2))+1e-9
        used.append((int(m.sum()), float(a.sum()), X, float(np.abs(h[N:]-1).max())))
    return used


print("1. prior: (length of the chains, energy, log second moment, largest |g-1|) inside, outside")
done = 0; worst = 0
for t in range(300):
    d = 9; N = 2**d; f = np.ones(N)
    for _ in range(rng.integers(1, 12)):
        w = 2**rng.integers(0, 4); p = rng.integers(0, N//w)*w
        f[p:p+w] = rng.choice([0, .3, 2, 4, 6, 9])
    if t % 3 == 0: f += rng.uniform(0, 1, N)
    f /= f.mean(); u = check_prior(f, N//2*2)
    done += len(u); worst = max([worst]+[v[3] for v in u])
    if t < 4: print("  ", u)
print(f"   {done} priors, all claims hold, largest |g-1| = {worst:.3f}")

print("2. a spike of height m at one of n places of width 1/n")
print("   n        m   E(posterior of the truth)   n*risk of Bayes   n*cost of the path, price with the height")
for n in (10**4, 10**6):
    for m in (2, 4, 6, 8):
        base = 1-m/n; rho = (base+m)/base; post = []
        for _ in range(60 if n > 10**5 else 400):
            k = rng.binomial(n, (base+m)/n)
            c = rng.multinomial(n-k, np.full(n-1, 1/(n-1)))
            post.append(1/(1+np.sum(rho**(c-float(k)))))
        print(f"   {n:<8} {m}   {np.mean(post):.3f}   {m*m*(1-np.mean(post)):8.2f}   {np.log2(n)+2*m:8.2f}")

print("3. nested steps of heights 2^i after chains of length 2^(k-i): cost / 2^k on the path")
for k in (4, 6, 8, 10):
    m = [0]+[2**(k-i) for i in range(1, k)]  # chain i, from L_i to L_(i+1)
    K = 8; best = {}
    for name in ("height", "flat"):
        # stop at L_i for some i. Bias in units 1/n: sum over j > i of 2^j mu_j, log2(mu_j/K) = 2^(r+1)-2-r, r = k-j
        bias = [sum(2.0**j*K*2.0**min(2**(k-j+1)-2-(k-j), 900) for j in range(i+1, k+1)) for i in range(1, k+1)]
        cost = np.cumsum([0]+[m[i]*(2**i if name == "height" else 1) for i in range(1, k)])
        best[name] = min(np.array(bias)+cost)/2**k
    print(f"   k={k}: price with the height {best['height']:.2f}, flat price {best['flat']:.2f}")
