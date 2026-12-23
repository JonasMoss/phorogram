"""Same-sample pilot averaging. Run from oracle/ with OPENBLAS_NUM_THREADS=1."""
from concurrent.futures import ProcessPoolExecutor
import csv
from pathlib import Path
import subprocess
import sys
import tempfile
import numpy as np
from scipy.special import softmax

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/"pilot_ranking"))
from compare import LAWS, MENU, Model, indices, quadrature, fit_risk, paired_ratio, stat

G = 32
BETA = 2.
MODELS = [Model(*x) for x in MENU]
Z, W = quadrature(260)
GRAMS = [b.T@(W[:, None]*b) for b in (m.basis(Z) for m in MODELS)]


def tables(x):
    """Return empirical CDF, LOO scores, and candidate CDFs. No truth inputs."""
    cell = indices(x, G)
    cnt = np.array([np.bincount(z, minlength=G) for z in cell])
    p = np.column_stack((np.zeros(len(x)), cnt.cumsum(axis=1)/x.shape[1]))
    scores, pilots = [], []
    for model, gram in zip(MODELS, GRAMS):
        trial = model.score_batch(x, {G: (cell, cnt)}, gram, np.zeros(len(gram)), 0.)
        scores.append(next(trial)[1])
        pilots.append(next(trial)[0])
    return p, np.stack(scores, axis=1), np.stack(pilots, axis=1)


def combine(cv, q, n, beta=BETA):
    """Average the contrasts before optimization, preserving empirical heights."""
    weights = softmax(-n*(cv-cv.min(axis=1, keepdims=True))/beta, axis=1)
    return np.einsum("ij,ijk->ik", weights, q), weights


def evaluate(p, cv, q, n, F, norm):
    rows = np.arange(len(p))
    best = cv.argmin(axis=1)
    hard = q[rows, best]
    avg, w = combine(cv, q, n)
    oracle = fit_risk(p, np.broadcast_to(F, p.shape), F, norm)
    hard_loss, ap0, me0, bins0 = fit_risk(p, hard, F, norm, details=True)
    avg_loss, ap1, me1, bins1 = fit_risk(p, avg, F, norm, details=True)
    # Randomly picking a pilot with these same weights would have this exact
    # conditional mean loss. Running all 20 DPs is only for this diagnostic.
    candidates = np.column_stack([fit_risk(p, b, F, norm) for b in q.transpose(1, 0, 2)])
    lottery = (candidates*w).sum(axis=1)
    assert np.max(abs(hard_loss-candidates[rows, best])) < 1e-10
    assert np.min(np.minimum(avg_loss, candidates.min(axis=1))-oracle) > -1e-9
    gap = np.sum(w*(cv-cv.min(axis=1, keepdims=True)), axis=1)
    assert np.max(gap) <= BETA*np.log(len(MENU))/n+1e-12
    # Ordinary LOO, weighted pilot, weighted random choice, known-f optimum.
    yield np.column_stack([hard_loss, avg_loss, lottery, oracle, ap1-ap0, me1-me0,
                           bins0, bins1, w.max(axis=1), gap*n])
    # Exploratory sensitivity only.
    yield np.column_stack([fit_risk(p, combine(cv, q, n, t)[0], F, norm) for t in (1.,4.,8.)])


def one_case(file):
    name, n, path = file
    with path.open("rb") as src:
        norm = np.fromfile(src, "<f8", 1)[0]
        F = np.fromfile(src, "<f8", G+1)
        x = np.fromfile(src, "<f8").reshape(-1, n)
    assert ((x > 0) & (x < 1)).all()
    assert abs(F[0])+abs(1-F[-1]) < 1e-12
    res = []
    for start in range(0, len(x), 500):
        a = x[start:start+500]
        split = max(1, 25000//n)
        tab = [tables(a[k:k+split]) for k in range(0,len(a),split)]
        p, cv, q = (np.vstack(col) for col in zip(*tab))
        res.append(tuple(evaluate(p, cv, q, n, F, norm)))
    main, sensitivity = (np.vstack(col) for col in zip(*res))
    hard, avg, lottery, oracle, approx, mass, bins0, bins1, largest, gap = main.T
    delta = avg-hard
    row = [name,n,len(x),hard.mean(),avg.mean(),*paired_ratio(avg,hard),
           *stat(delta),lottery.mean(),*paired_ratio(lottery,hard),oracle.mean(),
           *stat(approx),*stat(mass),bins0.mean(),bins1.mean(),largest.mean(),gap.mean(),
           (delta < -1e-10).mean(),(delta > 1e-10).mean()]
    extra = [name,n,*[v for r in sensitivity.T for v in paired_ratio(r, hard)]]
    print(name,n,'average %+.2f%%  random %+.2f%%'%((row[5]-1)*100,(row[10]-1)*100),flush=True)
    return row, extra


def write(name, columns, rows):
    with (HERE/name).open("w") as f:
        out = csv.writer(f, lineterminator="\n")
        out.writerow(columns.split())
        for row in rows:
            assert len(row) == len(columns.split())
            out.writerow([f"{v:.12g}" if isinstance(v,float) else v for v in row])


def main():
    with tempfile.TemporaryDirectory() as folder:
        subprocess.run(["Rscript", HERE/"samples.R", folder],check=True)
        cases = [(name,n,Path(folder)/f"{name}{n}") for n in (500,128,2000)
                 for name in LAWS+["Flat","Shift","Linear"]]
        with ProcessPoolExecutor(3) as pool:
            rows, extra = zip(*pool.map(one_case,cases))
    write("results.csv", "law n reps hard average ratio ratio_se difference diff_se "
          "lottery lottery_ratio lottery_se grid_oracle approx_diff approx_se mass_diff mass_se "
          "hard_bins average_bins max_weight n_score_gap better worse", rows)
    write("sensitivity.csv","law n beta1 se1 beta4 se4 beta8 se8",extra)


if __name__ == "__main__":
    main()
