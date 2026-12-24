"""Compare true pilot ISE, grid-average ISE and downstream ISE, paired.

Run from oracle/ with OPENBLAS_NUM_THREADS=1 python3 sim/pilot_ranking/compare.py.
Only base R, NumPy and SciPy are needed. All integrals are over [0,1].
"""
import csv
import subprocess
from functools import lru_cache
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np
from scipy.special import betainc, gammaln, roots_legendre

HERE = Path(__file__).resolve().parent
LAWS = ["Gentle", "Waves", "Ramp", "Bowl", "Peak", "Modes"]
GRIDS = (12, 32, 64)
FAMILIES = ["Spline", "Cosine", "Histogram", "Gaussian", "Bernstein"]
MENU = [(family, j) for family in FAMILIES for j in (1, 2, 4, 8)]
NAMES = np.array([f"{a}{j}" for a, j in MENU])
REPLAY, TRAIN, TEST = 200, 500, 1000
N = 500


def quadrature(order):
    # Split at all knots. Order 260 integrates products through degree 519.
    nodes, weights = roots_legendre(order)
    return ((nodes[None, :] + 1 + 2*np.arange(8)[:, None])/16).ravel(), np.tile(weights/16, 8)


def draws(nodes):
    with TemporaryDirectory() as folder:
        out, absc = (Path(folder)/f for f in ("samples", "nodes"))
        nodes.astype("<f8").tofile(absc)
        subprocess.run(["Rscript", HERE/"draw.R", out, absc], check=True)
        with out.open("rb") as src:
            def take(k):
                return np.fromfile(src, "<f8", k)
            for name in LAWS:
                norm = take(1)[0]
                cdfs = {g: take(g+1) for g in GRIDS}
                pdf = take(len(nodes))
                x = take((REPLAY+TRAIN+TEST)*N).reshape(-1, N)
                assert ((x >= 0) & (x < 1)).all()
                yield name, norm, cdfs, pdf, x
            assert src.read() == b""


def indices(x, k):
    return np.minimum((x*k).astype(int), k-1)


class Model:
    """A kernel column at t is basis(x) times the coefficient vector at t."""
    def __init__(self, family, j):
        self.family, self.j = family, j
        self.m = 4*j*j if family == "Bernstein" else j
        if family == "Spline":
            gram = np.diag([2]+[4]*(j-1)+[2]) + np.eye(j+1, k=1)+np.eye(j+1, k=-1)
            self.inv = np.linalg.inv(gram/(6*j))
        if family in ("Cosine", "Gaussian"):
            k = j if family == "Cosine" else int(np.ceil(36*j/np.pi))
            self.w = np.pi * np.arange(1, k+1)
            a = np.ones(k) if family == "Cosine" else np.exp(-.5*(self.w/(4*j))**2)
            self.mult = np.r_[1., 2*a]
        if family == "Bernstein":
            self.k = np.arange(self.m)
            self.lb = gammaln(self.k+1)+gammaln(self.m-self.k)-gammaln(self.m+1)

    def basis(self, x):
        z = x[..., None]
        if self.family == "Spline":
            return np.maximum(1-np.abs(self.j*z-np.arange(self.j+1)), 0.)
        if self.family == "Histogram":
            return (indices(z, self.j) == np.arange(self.j))*float(self.j)
        if self.family == "Bernstein":
            return np.exp(np.log(z)*self.k+np.log1p(-z)*(self.m-1-self.k)-self.lb)
        return np.concatenate((np.ones_like(z), np.cos(z*self.w)), axis=-1)

    @lru_cache(None)
    def primitive(self, g):
        x = np.linspace(0, 1, g+1)[:, None]
        if self.family == "Histogram":
            return np.clip(x*self.j-np.arange(self.j), 0, 1)
        if self.family == "Bernstein":
            return betainc(self.k+1, self.m-self.k, x)
        if self.family == "Spline":
            z = self.j*x - np.arange(self.j+1)
            v = np.where(z <= 0, .5*np.clip(z+1, 0, 1)**2, 1-.5*np.clip(1-z, 0, 1)**2)
            return (v-v[0])/self.j
        return np.column_stack((x, np.sin(x*self.w)/self.w))

    def features(self, x):
        if self.family in ("Histogram", "Bernstein"):
            return np.eye(self.m)[indices(x, self.m)]
        b = self.basis(x)
        return b @ self.inv if self.family == "Spline" else b*self.mult

    def score_batch(self, x, grids, gram, target, norm):
        """The trace subtracts the observation's own contribution in LOO CV."""
        n = x.shape[1]
        b = self.basis(x)
        sparse = self.family in ("Histogram", "Bernstein")
        if sparse:
            ii = indices(x, self.m)
            coef = np.array([np.bincount(row, minlength=self.m) for row in ii])/n
            diag = np.take_along_axis(b, ii[..., None], axis=2).mean(axis=(1, 2))
        else:
            a = b @ self.inv if self.family == "Spline" else b*self.mult
            coef = a.mean(axis=1)
            diag = np.einsum("ijk,ijk->i", a, b)/n
        norm2 = ((coef @ gram)*coef).sum(axis=1)
        ise = norm + norm2 - 2*(coef @ target)
        cv = norm2 - 2*(n*(coef*b.mean(axis=1)).sum(axis=1)-diag)/(n-1)
        yield ise, cv
        for g, (u, counts) in grids.items():
            primitive = self.primitive(g)
            cell = np.diff(primitive, axis=0)*g
            if sparse:
                tr = cell[u, ii].mean(axis=1)
            else:
                tr = np.einsum("ijk,ijk->i", a, cell[u])/n
            q = coef @ primitive.T
            assert np.max(np.abs(q[:, -1]-1)) < 1e-10
            qcell = np.diff(q)*g
            grid_cv = (qcell**2).mean(axis=1) - 2*((counts*qcell).sum(axis=1)-tr)/(n-1)
            yield q, grid_cv


def fit_risk(p, q, F, norm, details=False):
    """All predecessors, using only empirical and pilot masses to select paths."""
    g = p.shape[1]-1
    # A row-specific CDF lets us score each training fit on its own validation set.
    F = np.broadcast_to(F, p.shape)
    objective = np.zeros_like(p)
    true_loss = np.zeros_like(p)
    if details:
        count_error = np.zeros_like(p)
        bins = np.zeros_like(p)
    rows = np.arange(len(p))
    for j in range(1, g+1):
        mass = p[:, j, None]-p[:, :j]
        height = mass*(g/np.arange(j, 0, -1))
        scores = objective[:, :j]+height*(mass-2*(q[:, j, None]-q[:, :j]))
        # Prefer the leftmost predecessor within 2e-14 of the minimum.
        ix = np.argmax(scores <= scores.min(axis=1)[:, None]+2e-14, axis=1)
        objective[:, j] = scores[rows, ix]
        true_loss[:, j] = true_loss[rows, ix] + height[rows, ix]*(
            mass[rows, ix]-2*(F[rows, j]-F[rows, ix]))
        if details:
            error = mass[rows, ix] - (F[rows, j]-F[rows, ix])
            count_error[:, j] = count_error[rows, ix] + g*error**2/(j-ix)
            bins[:, j] = bins[rows, ix]+1
    if details:
        total = norm+true_loss[:, -1]
        return total, total-count_error[:, -1], count_error[:, -1], bins[:, -1]
    return norm + true_loss[:, -1]


def batch(x, models, norm, cdfs, grams, targets):
    ng, r, m = len(GRIDS), len(x), len(models)
    data = np.empty((ng, r, m, 5))
    oracle = np.empty((ng, r))
    grids = {}
    for g in GRIDS:
        u = indices(x, g)
        grids[g] = (u, np.array([np.bincount(z, minlength=g) for z in u]))
    for j, model in enumerate(models):
        values = model.score_batch(x, grids, grams[j], targets[j], norm)
        ise, cv = next(values)
        for k, (q, gridcv) in enumerate(values):
            g = GRIDS[k]
            counts = grids[g][1]
            p = np.column_stack((np.zeros(r), counts.cumsum(axis=1)/x.shape[1]))
            F = cdfs[g]
            if j == 0:
                oracle[k] = fit_risk(p, np.broadcast_to(F, p.shape), F, norm)
            cellise = g*(np.diff(q-F)**2).sum(axis=1)
            risk = fit_risk(p, q, F, norm)
            data[k, :, j] = np.stack((ise, cellise, risk, cv, gridcv), axis=1)
            assert np.min(ise-cellise) > -1e-9
            assert np.min(risk-oracle[k]) > -1e-9
            if model.family == "Histogram" and g % model.j == 0:
                assert np.max(abs(risk-ise)) < 1e-9
    return data, oracle


def validate(models, grams, nodes, weights, draws0, targets, norm, pdf):
    x = draws0[:1, :13]
    other = quadrature(320)
    for j, model in enumerate(models):
        b = model.basis(other[0])
        assert np.max(abs(grams[j]-b.T @ (other[1][:, None]*b))) < 1e-8
        a = model.features(x[0])
        grids = {}
        for g in GRIDS:
            u = indices(x, g)
            grids[g] = u, np.bincount(u[0], minlength=g)[None, :]
        it = model.score_batch(x, grids, grams[j], targets[j], norm)
        ise, cv = next(it)
        v = model.basis(nodes) @ a.mean(axis=0)
        assert abs(ise[0]-(weights @ ((v-pdf)**2))) < 1e-9
        # Direct independent leave-one-out refits, one for each held-out point.
        reduced = (a.sum(axis=0)-a)/(len(a)-1)
        direct = (reduced * model.basis(x[0])).sum(axis=1)
        assert abs(cv[0]-(weights @ (v*v)-2*direct.mean())) < 1e-9
        for g in GRIDS:
            q, score = next(it)
            means = g*np.diff(reduced @ model.primitive(g).T, axis=1)
            direct = means[np.arange(len(a)), grids[g][0][0]]
            assert abs(score[0]-(g*(np.diff(q)**2).sum()-2*direct.mean())) < 1e-9


def run():
    nodes, weights = quadrature(260)
    models = [Model(*m) for m in MENU]
    bases = [model.basis(nodes) for model in models]
    grams = [b.T @ (weights[:, None]*b) for b in bases]
    results = {}
    for name, norm, cdfs, pdf, x in draws(nodes):
        assert abs(weights @ (pdf**2)-norm) < 1e-10
        targets = [b.T @ (weights*pdf) for b in bases]
        if name == LAWS[0]:
            validate(models, grams, nodes, weights, x, targets, norm, pdf)
        records = [batch(x[start:start+50], models, norm, cdfs, grams, targets)
                   for start in range(0, len(x), 50)]
        data, oracle = (np.concatenate(z, axis=1) for z in zip(*records))
        with (HERE.parent/"linear_time/pilot-menus.csv").open() as src:
            old = {z["pilot"]: float(z["new_menu"]) for z in csv.DictReader(src)
                   if z["law"] == name}
        for k, fam in enumerate(FAMILIES):
            v = data[1, :REPLAY, 4*k:4*k+4, :]
            idx = v[:, :, 3].argmin(axis=1)
            observed = v[np.arange(REPLAY), idx, 2].mean()
            assert abs(old[fam]-observed) < 1e-9, (name, fam, old[fam], observed)
        print(name, "five archived means matched", flush=True)
        results[name] = data[:, REPLAY:]
        results[name+"_oracle"] = oracle[:, REPLAY:]
    report(results)


def stat(v):
    return [v.mean(), v.std(ddof=1)/np.sqrt(len(v))]


def paired_ratio(a, b):
    r = a.mean()/b.mean()
    return [r, stat(a-r*b)[1]/b.mean()]


def write(filename, head, data):
    with (HERE/filename).open("w") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(head.split())
        for row in data:
            assert len(row) == len(head.split())
            writer.writerow([f"{x:.12g}" if isinstance(x, float) else x for x in row])


def report(results):
    candidates, fixed, hindsight = [], [], []
    for name in LAWS:
        for g, all_trials, oracles in zip(GRIDS, results[name], results[name+"_oracle"]):
            train, test = all_trials[:TRAIN], all_trials[TRAIN:]
            assert test.shape == (TEST, len(MENU), 5)
            # Freeze three choices on training draws before comparing on independent trials.
            choice = train.mean(axis=0)[:, :3].argmin(axis=0)
            a, b, c = choice
            for j, label in enumerate(NAMES):
                candidates.append([name, g, label, *train[:, j, :3].mean(axis=0),
                                   *stat(test[:, j, 0]), *stat(test[:, j, 1]), *stat(test[:, j, 2])])
            fixed.append([name, g, *NAMES[choice], *test[:, choice, 2].mean(axis=0),
                          *stat(test[:, a, 0]-test[:, c, 0]),
                          *stat(test[:, a, 2]-test[:, c, 2]),
                          *paired_ratio(test[:, a, 2], test[:, c, 2])])
            # Every criterion below is evaluated by downstream loss on the same sample.
            downstream = test[np.arange(TEST)[:, None], test.argmin(axis=1), 2]
            pilot, cell, best, cv, cellcv = downstream.T
            assert np.min(best-oracles[TRAIN:]) > -1e-9
            hindsight.append([name, g, TEST, *downstream.mean(axis=0), oracles[TRAIN:].mean(),
                              (pilot-best > 1e-10).mean(), *paired_ratio(pilot, best),
                              *paired_ratio(cell, best), *paired_ratio(cellcv, cv)])
    write("candidates.csv",
          "law G candidate train_pilot train_cell train_hist pilot pilot_se cell cell_se hist hist_se",
          candidates)
    write("fixed.csv",
          "law G by_pilot by_cell by_hist hist_A hist_B hist_C pilot_A_minus_C pilot_diff_se "
          "hist_A_minus_C hist_diff_se ratio_A_C ratio_se", fixed)
    write("hindsight.csv",
          "law G reps by_pilot by_cell by_hist cv cellcv grid_oracle strict_loss_frequency "
          "pilot_ratio pilot_se cell_ratio cell_se cv_ratio cv_se", hindsight)


if __name__ == "__main__":
    run()
