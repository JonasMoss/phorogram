"""The opponent that learns: which random staircase makes the data hardest to use? See section 4.2 of ../../notes/string-optimality.md.
g++ -O3 -march=native -ffast-math -fopenmp -std=c++17 game.cpp -o game     (first)
python3 game.py learn    learn the law of (step length, jump) from a broad start, about 1 minute on 4 cores; writes game-learned.txt
python3 game.py final    evaluate game-prior.txt on fresh samples, about 1 minute; output kept in game.txt
python3 game.py check    claimed against true losses, and a second program (numpy) on geometric gaps, about 1 minute
The learning rule is a heuristic. Every law gives a valid lower bound, whatever way it was found."""
import numpy as np, subprocess, sys
M, D, A, J = 16, .5, 192, 14
dd, jj = np.arange(1, A+1)/M, np.arange(1, J+1)*D
def write(name, P):
    with open(name, 'w') as f: f.write(f"{M} {D} {P.shape[0]} {P.shape[1]}\n"); np.savetxt(f, P, fmt='%.4e')
def raw(name, seed, runs, Q, rec=''):
    return np.array([l.split() for l in subprocess.check_output(['./game', name, str(seed), str(runs), '230', str(Q)]+([rec] if rec else []), text=True).splitlines()], float)
def values(o):   # losses of any estimator, any histogram, the string, scaled to slope 1, with standard errors
    s = o.sum(0); v = s[:3]/s[4]/(s[3]/s[4])**(2/3)
    r = o[:, :3]/s[:3]-(2/3)*(o[:, 3:4]/s[3])-(1/3)*(o[:, 4:5]/s[4]); return v, v*np.sqrt((r**2).sum(0))

def learn(its=21, runs=64, seed=2000):
    P = np.outer(np.exp(-dd/3)*dd, np.exp(-jj/3)*jj); P /= P.sum(); G = W = 0
    z = np.log(dd+.15); K = np.exp(-.5*((z[:, None]-z)/.22)**2); L = np.exp(-.5*((jj[:, None]-jj)/.45)**2)
    for k in range(its):
        write('tmp-prior.txt', P); v, e = values(raw('tmp-prior.txt', seed+k, runs, 16, 'tmp.bin')); r = np.fromfile('tmp.bin').reshape(-1, 5)
        print(k, 'any %.4f histogram %.4f string %.4f' % tuple(v), 'SE %.4f' % e[1], flush=True)
        # influence of a step: the loss near it, less what its length and jump add to the scale
        rn, d, j, l = r[:, 0], r[:, 1].astype(int), r[:, 2].astype(int), r[:, 3]
        X = np.c_[np.ones(len(d)), d/M, np.sqrt(d/M), j*D]; f = X@np.linalg.lstsq(X, l, rcond=None)[0]; s = f.copy()
        for o in range(-2, 4): s += np.roll(l-f, -o)*(np.roll(rn, -o) == rn)
        inf = s/l.mean()-d/(3*d.mean())-2*j/(3*j.mean()); inf -= inf.mean()
        H, N = np.zeros((A, J)), np.zeros((A, J)); np.add.at(H, (d-1, j-1), inf); np.add.at(N, (d-1, j-1), 1)
        G = .6*G+K@H@L; W = .6*W+K@N@L; write('game-learned.txt', P)
        P = P*np.exp(np.clip(.8/(1+k/15)*G/(W+8), -1, 1)); P /= P.sum()

def final():
    P = np.loadtxt('game-prior.txt', skiprows=1); P /= P.sum()
    print('mean step %.2f, mean jump %.2f, slope %.3f' % ((P.sum(1)*dd).sum(), (P.sum(0)*jj).sum(), (P.sum(0)*jj).sum()/(P.sum(1)*dd).sum()))
    print('cells per unit (two cuts each), samples: any, histogram, string (standard errors)')
    for Q, runs in ((16, 300), (64, 300), (256, 60)):
        v, e = values(raw('game-prior.txt', 901, runs, Q)); print(Q, runs, v.round(4), e.round(4), flush=True)

def check():
    o = raw('game-prior.txt', 77, 256, 16); s = o.sum(0); th = (s[3]/s[4])**(2/3)
    for a, b, n in ((5, 0, 'posterior mean'), (6, 1, 'histogram')):
        d = o[:, a]-o[:, b]; print(n, 'true loss - claimed: %.4f (%.4f)' % (d.sum()/s[4]/th, d.std()*len(d)**.5/s[4]/th))
    q = 1/48; n_j = 8; w = np.array([1, 2, 3, 3, 2, 2, 1, 1.]); w /= w.sum()
    write('tmp-prior.txt', np.outer(q*(1-q)**np.arange(480), w)); v, e = values(raw('tmp-prior.txt', 5, 96, 16)); print('geometric gaps, game.cpp: any %.4f (%.4f)' % (v[0], e[0]))
    rng = np.random.default_rng(3); R, T = 120, 200; n = T*M; jp = np.where(rng.random((R, n)) < q, rng.choice(np.arange(1, n_j+1), p=w, size=(R, n)), 0); g = D*np.cumsum(jp, 1)
    y = g+rng.normal(size=(R, n))*M**.5; N = int(g.max()/D)+30; lev = D*np.arange(N); Fw = np.zeros((n, R, N)); f = np.zeros((R, N)); f[:, 0] = 1
    def em(i): L = -(y[:, i, None]-lev)**2/(2*M); return np.exp(L-L.max(1, keepdims=True))
    for i in range(n):
        z = (1-q)*f
        for j in range(n_j): z[:, j+1:] += q*w[j]*f[:, :-(j+1)]
        z *= em(i); f = z/z.sum(1, keepdims=True); Fw[i] = f
    b = np.ones((R, N)); va = np.zeros((n, R))
    for i in range(n-1, -1, -1):
        z = Fw[i]*b; z /= z.sum(1, keepdims=True); mu = z@lev; va[i] = z@lev**2-mu*mu; x = b*em(i); z = (1-q)*x
        for j in range(n_j): z[:, :-(j+1)] += q*w[j]*x[:, j+1:]
        b = z/z.max(1, keepdims=True)
    L = va[15*M:n-15*M].sum(0)/M; ri = g[:, n-15*M]-g[:, 15*M]; le = T-30; v = L.sum()/(R*le)/(ri.sum()/(R*le))**(2/3)
    print('geometric gaps, numpy:    any %.4f (%.4f)' % (v, v*np.std(L/L.mean()-2/3*ri/ri.mean())/R**.5))
{'learn': learn, 'final': final, 'check': check}[sys.argv[1]]()
