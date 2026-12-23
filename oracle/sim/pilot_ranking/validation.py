"""Pilot versus histogram selection on the same five held-out folds."""
import csv
import numpy as np
from compare import (HERE, MENU, NAMES, Model, N, TEST, draws, quadrature, indices,
                     fit_risk, paired_ratio, write)

G, K = 32, 5


def counts(x, g):
    return np.array([np.bincount(v, minlength=g) for v in indices(x, g)])


def cdf(cnt):
    return np.column_stack((np.zeros(len(cnt)), cnt.cumsum(axis=1)/cnt.sum(axis=1)[:, None]))


def complement(v):
    v = v.reshape(-1, K, v.shape[-1])
    return (v.sum(axis=1, keepdims=True)-v).reshape(-1, v.shape[-1])


def evaluate(x, models, grams, norm, F):
    rows = np.arange(len(x))
    folds = x.reshape(-1, N//K)
    cnt = counts(folds, G)
    p, hold, train = cdf(counts(x, G)), cdf(cnt), cdf(complement(cnt))
    scores, pilots, risks = [], [], []
    for model, gram in zip(models, grams):
        # All scores use only observed data. F and norm are for final risk only.
        basis = model.basis(folds)
        avg = basis.mean(axis=1)
        primitive = model.primitive(G)
        if model.family in ("Histogram", "Bernstein"):
            coef = counts(folds, model.m)/(N//K)
        elif model.family == "Spline":
            coef = avg @ model.inv
        else:
            coef = avg*model.mult
        tr = complement(coef)/(K-1)
        cv_p = ((tr @ gram - 2*avg)*tr).sum(axis=1)
        cv_h = fit_risk(train, tr @ primitive.T, hold, 0.)
        # A regular histogram on a nested grid is already a feasible fit.
        if model.family == "Histogram":
            assert np.max(abs(cv_p-cv_h)) < 1e-10
        trial = model.score_batch(x, {G: (indices(x, G), counts(x, G))},
                                  gram, np.zeros(len(gram)), 0.)
        _, loo = next(trial)
        q, _ = next(trial)
        assert np.max(abs(q - coef.reshape(-1, K, coef.shape[-1]).mean(axis=1) @ primitive.T)) < 1e-10
        pilots.append(q)
        scores.append(np.column_stack([loo, cv_p.reshape(-1, K).mean(axis=1),
                                       cv_h.reshape(-1, K).mean(axis=1)]))
        risks.append(fit_risk(p, q, F, norm))
    table = np.column_stack(risks)
    winners = np.stack(scores, axis=1).argmin(axis=1)
    result = table[rows[:, None], winners]
    # Vary contrasts around the flat density after ordinary pooled LOO selection.
    q = np.stack(pilots, axis=1)[rows, winners[:, 0]]
    flat = np.arange(G+1)/G
    variants = [fit_risk(p, flat+c*(q-flat), F, norm) for c in (.9, 1.1, 1.25)]
    # c=1.25 has the same ordering as adding 1/6 raw empirical weight.
    assert np.max(abs(variants[-1]-fit_risk(p, (5*q+p)/6, F, norm))) < 1e-10
    return table, np.column_stack([result, *variants])


def run():
    nodes, weights = quadrature(260)
    models = [Model(*m) for m in MENU]
    grams = [b.T @ (weights[:, None]*b) for b in (m.basis(nodes) for m in models)]
    with (HERE/"candidates.csv").open() as src:
        fixed = {(r["law"], r["candidate"]): float(r["hist"]) for r in csv.DictReader(src)
                 if int(r["G"]) == G}
    with (HERE/"hindsight.csv").open() as src:
        baseline = {r["law"]: float(r["cv"]) for r in csv.DictReader(src) if int(r["G"]) == G}
    out = []
    for name, norm, cdfs, _, x in draws(nodes):
        pieces = [evaluate(a, models, grams, norm, cdfs[G])
                  for a in np.array_split(x[-TEST:], TEST//50)]
        table, risks = (np.vstack(v) for v in zip(*pieces))
        ref = [fixed[name, label] for label in NAMES]
        assert np.max(abs(table.mean(axis=0)-ref)) < 1e-9
        assert abs(risks[:, 0].mean()-baseline[name]) < 1e-9
        for j, label in enumerate(["LOO", "pilot5", "hist5", "scale90", "scale110", "scale125"]):
            v = risks[:, j]
            out.append([name, G, TEST, label, v.mean(), *paired_ratio(v, risks[:, 0]),
                        *paired_ratio(v, risks[:, 1])])
        print(name, risks.mean(axis=0), flush=True)
    write("validation.csv", "law G reps rule hist vs_loo vs_loo_se vs_pilot5 vs_pilot5_se", out)


if __name__ == "__main__":
    run()
