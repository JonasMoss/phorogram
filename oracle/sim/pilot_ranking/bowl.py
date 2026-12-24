"""Independent replication of the Bowl contrast on 20,000 fresh samples."""
import csv
from tempfile import TemporaryDirectory
from pathlib import Path
import subprocess
import numpy as np
from compare import HERE, Model, indices, quadrature, fit_risk


def run():
    z, w = quadrature(260)
    with TemporaryDirectory() as folder:
        out, nodes = Path(folder)/"draws", Path(folder)/"nodes"
        z.astype("<f8").tofile(nodes)
        subprocess.run(["Rscript", HERE/"bowl.R", out, nodes], check=True)
        with out.open("rb") as src:
            norm = np.fromfile(src, "<f8", 1)[0]
            F = np.fromfile(src, "<f8", 33)
            pdf = np.fromfile(src, "<f8", len(z))
            x = np.fromfile(src, "<f8").reshape(20000, 500)
    series = []
    for family, j in [("Spline", 4), ("Bernstein", 2)]:
        model = Model(family, j)
        basis = model.basis(z)
        gram = basis.T @ (w[:, None]*basis)
        target = basis.T @ (w*pdf)
        rows = []
        for a in np.array_split(x, 100):
            u = indices(a, 32)
            cnt = np.array([np.bincount(v, minlength=32) for v in u])
            p = np.column_stack((np.zeros(len(a)), cnt.cumsum(axis=1)/500))
            (loss, _), (q, _) = model.score_batch(a, {32: (u, cnt)}, gram, target, norm)
            mse = 32*(np.diff(q-F)**2).sum(axis=1)
            fit = fit_risk(p, q, F, norm, details=True)
            center = (p+np.arange(33)/32)/2
            y, v = np.diff(F-center), np.diff(q-center)
            scale = np.maximum(0, (y*v).sum(axis=1)/(v*v).sum(axis=1))
            ray = 32*((y-v*scale[:, None])**2).sum(axis=1)
            assert np.all(ray <= mse+1e-10)
            assert np.allclose(fit[0], fit_risk(p, center+.7*(q-center), F, norm), atol=1e-10, rtol=0)
            rows.append(np.column_stack((loss, mse, ray, *fit)))
        series.append(np.vstack(rows))
    with (HERE/"bowl.csv").open("w") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(["metric", "reps", "spline4", "bernstein2", "spline_minus_bernstein", "paired_se"])
        metrics = ["pilot", "cell", "ray", "histogram", "approximation", "mass_error", "bins"]
        for metric, s, b in zip(metrics, series[0].T, series[1].T):
            writer.writerow([metric, len(s), s.mean(), b.mean(), (s-b).mean(),
                             (s-b).std(ddof=1)/np.sqrt(len(s))])


if __name__ == "__main__":
    run()
