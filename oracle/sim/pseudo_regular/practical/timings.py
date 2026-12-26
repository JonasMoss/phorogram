"""One-core batch timings on the same Beta(2,6) samples in R and Python."""
import csv
import subprocess
import tempfile
from pathlib import Path
from time import perf_counter
from unittest.mock import patch

import numpy as np

import estimator as e
from benchmark import pool_fit


def measure(fn, samples):
    fn(samples[0])
    times = []
    for _ in range(3):
        start = perf_counter()
        for x in samples:
            fn(x)
        times.append((perf_counter()-start)*1000/len(samples))
    return np.median(times)



r = '''
source("sim/methods.R")
source("sim/boundary.R")
source("sim/quarter_hist.R")
source("sim/spline_knots.R")
a <- commandArgs(TRUE)
n <- as.integer(a[2])
x <- asplit(matrix(readBin(a[1],"double",100*n),nrow=n),2)
measure <- function(f) {
  invisible(f(x[[1]]))
  median(replicate(3,system.time(for(z in x)f(z))[["elapsed"]]*10))
}
cat(measure(select_models),measure(function(x)spline_fit(x,"linear",pilot_mode="sliding")))
'''

if __name__ == '__main__':
    rng = np.random.default_rng(71023)
    with tempfile.TemporaryDirectory() as tmp, open('times.csv', 'w') as f:
        sample_path = Path(tmp)/'x'
        writer = csv.writer(f, lineterminator='\n')
        writer.writerow(['n', 'native_ms', 'numpy_ms', 'pool_ms',
                         'select_models_ms', 'sliding_ms'])
        for n in (100, 500, 2000):
            x = rng.beta(2, 6, size=(100, n))
            x.tofile(sample_path)
            ms = [measure(e.fit, x)]
            with patch.object(e, "_native", lambda: None):
                ms.append(measure(e.fit, x))
            ms.append(measure(pool_fit, x))
            out = subprocess.check_output(['Rscript', '--vanilla', '-e', r,
                                           str(sample_path), str(n)], cwd='../../../../splines')
            writer.writerow([n]+[round(t, 3) for t in ms]+out.decode().split())
