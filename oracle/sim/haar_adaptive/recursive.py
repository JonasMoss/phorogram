"""Run from oracle/ with OPENBLAS_NUM_THREADS=1 python sim/haar_adaptive/recursive.py."""
import csv
import ctypes as ct
from pathlib import Path
import subprocess
import sys
import tempfile

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "pilot_ranking"))
import compare as bench

GRIDS = (32, 64)
DICT = {"Haar": [5], "Fixed40": [4], "Pair": [4,6], "Triple": [3,5,7],
        "Five": list(range(3,8)), "Nine": list(range(1,10)), "All": []}
MODES = ("Optimal","Prune","Stop")



def compile_fit(path):
    lib = Path(path)/"recursive.so"
    subprocess.run(["g++","-std=c++17","-O3","-fPIC","-shared",HERE/"recursive.cpp",
                    "-o",lib],check=True)
    func = ct.CDLL(str(lib)).evaluate
    vec = np.ctypeslib.ndpointer(np.float64,flags="C_CONTIGUOUS")
    func.argtypes = [ct.c_int,ct.c_int,vec,vec,vec,ct.c_int,
                     np.ctypeslib.ndpointer(np.int32,flags="C_CONTIGUOUS"),ct.c_int,vec]
    func.restype = None
    def run(p,q,F,dictionary,mode):
        out = np.empty((len(p),5))
        spec = np.array(DICT[dictionary],dtype=np.int32)
        func(len(p),p.shape[1]-1,p,q,F,len(spec),spec,MODES.index(mode),out)
        return out
    return run


def pilots(x,g,F,pdf,norm,nodes,w):
    u = bench.indices(x,g)
    counts = np.array([np.bincount(row,minlength=g) for row in u])
    p = np.column_stack([np.zeros(len(x)),counts.cumsum(1)/x.shape[1]])
    out = {"Truth":np.broadcast_to(F,p.shape).copy()}
    for family in ("Spline","Cosine"):
        scores, cdfs = [], []
        for j in (1,2,4,8,16,32):
            model=bench.Model(family,j)
            b=model.basis(nodes)
            # Analytic Gram matrices also cover knots outside the original quadrature.
            gram = (np.linalg.inv(model.inv) if family=="Spline"
                    else np.diag([1.]+[.5]*j))
            target=b.T @ (w*pdf)
            (_,cv),(q,_) = model.score_batch(x,{g:(u,counts)},gram,target,norm)
            scores.append(cv)
            cdfs.append(q)
        for cap,tag in ((4,"CV"),(6,"Wide")):
            chosen=np.argmin(scores[:cap],axis=0)
            out[family+tag]=np.array(cdfs)[chosen,np.arange(len(x))]
    return p,out


def main():
    nodes,w=bench.quadrature(260)
    rows=[]
    with tempfile.TemporaryDirectory() as tmp:
        fit=compile_fit(tmp)
        for law,norm,cdfs,pdf,data in bench.draws(nodes):
            x=data[-bench.TEST:]
            for g in GRIDS:
                F=cdfs[g]
                p,qs=pilots(x,g,F,pdf,norm,nodes,w)
                for name,q in qs.items():
                    result={}
                    for dic in DICT:
                        for mode in MODES:
                            z=fit(p,q,F,dic,mode)
                            z[:,1]+=norm
                            assert np.min(z[:,1]) > -1e-10
                            result[dic,mode]=z
                        opt,prune,stop=(result[dic,m][:,0] for m in MODES)
                        assert np.max(opt-prune)<1e-10 and np.max(prune-stop)<1e-10
                        if dic in ("Haar","Fixed40"):
                            np.testing.assert_allclose(opt,prune,atol=1e-10)
                    full=result["All","Optimal"]
                    # Check unrestricted DP against independent predecessor implementation.
                    np.testing.assert_allclose(full[:,0],bench.fit_risk(p,q,q,0),atol=1e-10)
                    haar=result["Haar","Optimal"][:,1]
                    for (dic,mode),z in result.items():
                        assert np.max(full[:,0]-z[:,0])<1e-10
                        loss=z[:,1]
                        d=loss-haar
                        diff=loss-full[:,1]
                        rows.append([law,g,name,dic,mode,len(x),loss.mean(),loss.std(ddof=1)/np.sqrt(len(x)),
                                     d.mean(),d.std(ddof=1)/np.sqrt(len(x)),diff.mean(),
                                     diff.std(ddof=1)/np.sqrt(len(x)),*z[:,2:].mean(0)])
            print(law,flush=True)
    with (HERE/"recursive.csv").open("w",newline="") as fp:
        writer=csv.writer(fp,lineterminator="\n")
        writer.writerow("law grid target dictionary method reps ise se vs_haar paired_se vs_all paired_se_all bins states cuts".split())
        writer.writerows(rows)


if __name__ == "__main__":
    main()
