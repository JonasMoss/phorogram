"""Independent checks of the archived baseline, weighting and partition choice."""
import csv
import numpy as np
from experiment import BETA, G, HERE, MENU, MODELS, Z, W, combine, fit_risk, tables
from compare import draws
from estimate import fit, partition


def enumerate_eight(p, q, w):
    # Compute squared errors of each feasible histogram against each pilot
    # separately on eight cells, then weight the errors.
    g = 8
    p, q = p[::G//g], q[:, ::G//g]
    edges, heights = partition(p, w@q)
    actual = np.repeat(heights, np.rint(g*np.diff(edges)).astype(int))
    def objective(h):
        return w@np.mean((h-g*np.diff(q))**2, axis=1)
    opt = np.inf
    for mask in range(1 << (g-1)):
        knots = [0]+[i for i in range(1, g) if mask & (1 << (i-1))]+[g]
        length = np.diff(knots)
        h = np.repeat(g*np.diff(p[knots])/length, length)
        opt = min(opt, objective(h))
    assert abs(objective(actual)-opt) < 1e-10


def main():
    with (HERE.parent/"pilot_ranking/hindsight.csv").open() as src:
        baseline = {r["law"]: float(r["cv"]) for r in csv.DictReader(src) if int(r["G"]) == G}
    for name, norm, cdfs, _, samples in draws(Z):
        x = samples[-1000:]
        p, s, q = (np.vstack(v) for v in zip(*(tables(a) for a in np.array_split(x,20))))
        hard = q[np.arange(len(x)), s.argmin(axis=1)]
        assert abs(fit_risk(p,hard,cdfs[G],norm).mean()-baseline[name]) < 1e-9
        avg, w = combine(s,q,x.shape[1])
        losses = fit_risk(p,avg,cdfs[G],norm)
        assert np.max(abs(w.sum(axis=1)-1)) < 1e-12
        for k in range(8):
            enumerate_eight(p[k],q[k],w[k])
            edges, h, spec = fit(x[k])
            obs = np.histogram(x[k], bins=edges)[0]/x.shape[1]
            assert np.allclose(h*np.diff(edges),obs,atol=1e-12,rtol=0)
            loss = norm + np.dot(h,obs-2*np.diff(cdfs[G][np.rint(G*edges).astype(int)]))
            assert abs(loss-losses[k]) < 1e-10
            assert np.max(abs(w[k]-[spec[j] for j in MENU])) < 1e-10
        # Evaluate all 13 leave-one-out estimates directly at the deleted point.
        a = x[:1,:13]
        _, small, qs = tables(a)
        _, weights = combine(small,qs,13)
        raw = []
        for m in MODELS:
            coef = m.features(a[0])
            values = (m.basis(a[0])*((coef.sum(axis=0)-coef)/12)).sum(axis=1)
            v = m.basis(Z)@coef.mean(axis=0)
            raw.append(W@(v*v)-2*values.mean())
        assert np.max(abs(small-np.array(raw))) < 1e-9
        z = np.exp(-13*(raw-np.min(raw))/BETA)
        assert np.max(abs(z/z.sum()-weights)) < 1e-9
        print(name,"passed",flush=True)


if __name__ == "__main__":
    main()
