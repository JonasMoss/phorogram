"""Independent reconstruction checks against the compiled benchmark scorer."""
import numpy as np
import tempfile
from recursive import compile_fit,DICT,MODES
from tree_fit import fit,spline_cdf

rng=np.random.default_rng(8803)
with tempfile.TemporaryDirectory() as tmp:
    evaluate=compile_fit(tmp)
    for g in (8,32,64):
        grid=np.arange(g+1)/g
        F=grid**2
        for x in (rng.beta(2,1,500),rng.random(101),np.array([0,.25,.5,.5,.875])):
            p=np.searchsorted(np.sort(x),grid)/len(x)
            q=spline_cdf(x,g)
            for name,tenths in DICT.items():
                for mode in MODES:
                    z=evaluate(p[None,:],q[None,:],F,name,mode)[0]
                    edges,h=fit(x,grid=g,tenths=tenths,method=mode)
                    np.testing.assert_allclose(h@np.diff(edges),1.)
                    assert len(h)==z[2] and np.all(h>=0)
                    assert edges[0]==0 and edges[-1]==1 and np.all(np.diff(edges)>0)
                    for i,cdf in enumerate((q,F)):
                        score=(h*h)@np.diff(edges)-2*h@np.diff(cdf[np.rint(edges*g).astype(int)])
                        np.testing.assert_allclose(score,z[i],atol=1e-11)
print("All 189 reconstruction checks passed.")

# Check pilot selection as well as reconstruction against the batch benchmark.
from recursive import pilots

with tempfile.TemporaryDirectory() as tmp:
    evaluate = compile_fit(tmp)
    for n,g in ((125,40),(500,64),(2000,102)):
        x = np.vstack((rng.random(n),rng.beta(2,1,n),
                       np.mod(rng.normal(.5,.03,n),1)))
        F = np.linspace(0,1,g+1)**2
        p,qs = pilots(x,g,F,np.zeros(1),0,np.zeros(1),np.ones(1))
        for wide,tag in ((False,"SplineCV"),(True,"SplineWide")):
            z = evaluate(p,qs[tag],F,"Triple","Optimal")
            for row,sample in enumerate(x):
                q = qs[tag][row]
                np.testing.assert_allclose(spline_cdf(sample,g,wide=wide),q,atol=1e-12)
                edges,h = fit(sample,grid=g,wide=wide)
                np.testing.assert_allclose(h@np.diff(edges),1.)
                for i,cdf in enumerate((q,F)):
                    score = (h*h)@np.diff(edges)-2*h@np.diff(cdf[np.rint(edges*g).astype(int)])
                    np.testing.assert_allclose(score,z[row,i],atol=1e-11)
print("All 18 pilot and tree comparisons passed.")
