"""Replay the compact R benchmark in Python and score its returned bins in R.

Run from oracle/ after validate.R. Rscript must be on PATH.
"""
import csv
from pathlib import Path
import subprocess
import tempfile

import numpy as np
from fit import fit


def main():
    raw = Path("../.lake/spline-study")
    with tempfile.TemporaryDirectory(dir=raw) as tmp:
        data = Path(tmp) / "paths.csv"
        with (raw/"inputs.bin").open("rb") as f, data.open("w",newline="") as out:
            writer = csv.writer(out)
            writer.writerow(("law","n","rep","mult","l","r","h"))
            for i in range(24):
                n = (100,500,2000,10000)[i%4]
                for r in range(10):
                    x = np.fromfile(f,"<f8",n)
                    assert len(x)==n
                    for mult in [1,4]:
                        y = fit(x,multiplier=mult)
                        for a,b,h in zip(y.edges,y.edges[1:],y.heights):
                            writer.writerow((i//4+1,n,r+1,mult,a,b,h))
        subprocess.run(["Rscript","-",str(data)],check=True,text=True,input="""
source("../splines/sim/audit_lib.R")
d <- read.csv(commandArgs(TRUE)[1])
u <- read.csv("sim/linear_time/runs/unit.csv.gz")
v <- do.call(rbind,lapply(split(d,list(d$law,d$n,d$rep,d$mult),drop=TRUE),function(g){
  law <- catalog$unit[[g$law[1]]]
  data.frame(id=names(catalog$unit)[g$law[1]],n=g$n[1],rep=g$rep[1],
             mult=g$mult[1],ise=loss(law,g$l,g$r-g$l,g$h))
}))
m <- merge(u,v,by=c("id","n","rep"))
err <- abs(m$ise-ifelse(m$mult==1,m$base,m$fine_wide))
print(tapply(err,m$mult,max))
stopifnot(nrow(m)==480,max(err)<1e-10)
""")


if __name__ == "__main__":
    main()
