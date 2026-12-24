"""Paired scaling check. Run from oracle/ with OPENBLAS_NUM_THREADS=1."""
import csv
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import numpy as np

from recursive import bench, compile_fit, pilots, HERE

REPS = 1000
DESIGN = ((125,40), (500,64), (2000,102))
DRAW = """
source("../splines/sim/audit_lib.R")
args <- commandArgs(TRUE)
out <- file(args[1], "wb")
emit <- function(x) writeBin(as.double(x), out, endian="little")
n <- as.integer(args[2])
g <- as.integer(args[3])
for (i in seq_along(catalog$unit)) {
    law <- catalog$unit[[i]]
    set.seed(8244300+i+if (n==500) 0 else n)
    emit(law$norm2)
    emit(law$cdf((0:g)/g))
    for (r in seq_len(as.integer(args[4]))) emit(law$draw(n))
}
close(out)
"""


def evaluate(fit,x,F,norm):
    g = len(F)-1
    # Only CV and the primitives are used. Integrated pilot loss is unused.
    p,qs = pilots(x,g,F,np.zeros(1),norm,np.zeros(1),np.ones(1))
    for name in ("Truth","SplineCV","SplineWide","CosineWide"):
        q = qs[name]
        haar = fit(p,q,F,"Haar","Optimal")
        triple = fit(p,q,F,"Triple","Optimal")
        full = bench.fit_risk(p,q,F,norm)
        assert np.all(triple[:,0] <= haar[:,0]+1e-10)
        assert np.all(bench.fit_risk(p,q,q,0) <= triple[:,0]+1e-10)
        yield name, np.column_stack((haar[:,1]+norm,triple[:,1]+norm,full,triple[:,2]))


def main():
    rows = []
    with TemporaryDirectory() as tmp:
        fit = compile_fit(tmp)
        path = Path(tmp)/"data"
        for n,g in DESIGN:
            subprocess.run(["Rscript","-e",DRAW,path,str(n),str(g),str(REPS)],check=True)
            with path.open("rb") as src:
                for law in bench.LAWS:
                    norm, *cdf = np.fromfile(src,"<f8",g+2)
                    F = np.array(cdf)
                    x = np.fromfile(src,"<f8",REPS*n).reshape(REPS,n)
                    assert ((x>=0)&(x<1)).all()
                    batches = {}
                    for block in np.split(x,20):
                        for name,values in evaluate(fit,block,F,norm):
                            batches.setdefault(name,[]).append(values)
                    for name,blocks in batches.items():
                        haar,triple,full,bins = np.vstack(blocks).T
                        assert np.min([haar,triple,full])>=-1e-10
                        row = [n,g,law,name,REPS,haar.mean(),triple.mean(),full.mean(),bins.mean()]
                        for ref in (haar,full):
                            diff = triple-ref
                            row += [diff.mean(),diff.std(ddof=1)/np.sqrt(REPS)]
                        rows.append(row)
                assert not src.read()
            for name in batches:
                vals = np.array([r[5:8] for r in rows if r[0]==n and r[3]==name])
                print(n,name,"vs Haar, vs full",np.mean(vals[:,1,None]/vals[:,[0,2]],axis=0),flush=True)
    with (HERE/"scaling.csv").open("w",newline="") as fp:
        writer = csv.writer(fp,lineterminator="\n")
        writer.writerow("n grid law target reps haar triple full triple_bins vs_haar se_haar vs_full se_full".split())
        writer.writerows(rows)


if __name__ == "__main__":
    main()
