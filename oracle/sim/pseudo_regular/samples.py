"""Compare a small, prespecified candidate list on f(x)=1/2+x."""
import numpy as np
from runs import fit, heights, fit_grid

rng = np.random.default_rng(403)
print("n reps method risk se mean_bins mean_runs diff_from_regular se_diff")
grids = [(4,16),(8,32)]
for n, reps in [(4096,200),(32768,100)]:
    t = np.cbrt(n)
    def summary(edges, y):
        h = np.diff(edges)
        loss = h @ ((y-.5-(edges[1:]+edges[:-1])/2)**2+h*h/12)
        return t*t*loss,len(h),1+np.count_nonzero(abs(np.diff(h))>1e-12)
    data = []
    for _ in range(reps):
        x = np.sqrt(.25+2*rng.random(n))-.5
        d = min(range(1,int(t)+1), key=lambda k: (1-1/n)/(12*k*k)+(k-13/12)/n)
        p = np.linspace(0,1,d+1)
        row = [summary(p, heights(x,p))]
        for rho in [.25,.5,1.]:
            row.append(summary(*fit(x,rho,grids)))
        # A separate estimator assuming a common slope. No validation.
        blocks = int(t//8)
        slope = 12*(x.mean()-.5)
        e = fit_grid(x,blocks,32,int(t/2),np.full(blocks,slope))/(blocks*32)
        row.append(summary(e,heights(x,e)))
        for slopes in [4*blocks**2*np.diff(np.histogram(x,bins=blocks*2,range=(0,1))[0].reshape(-1,2),axis=1).ravel()/n, np.ones(blocks)]:
            e = fit_grid(x,blocks,32,int(t/2),slopes)/(blocks*32)
            row.append(summary(e,heights(x,e)))
        data.append(row)
    a = np.array(data)
    for j,name in enumerate(['regular','rho=.25','rho=.5','rho=1','global-slope-rho=.5','block-slope-rho=.5','known-slope-rho=.5']):
        loss,bins,runs = a[:,j].mean(axis=0)
        diff = a[:,j,0]-a[:,0,0]
        def se(x):
            return x.std(ddof=1)/np.sqrt(reps)
        print(n,reps,name,*[round(v,6) for v in
              [loss,se(a[:,j,0]),bins,runs,diff.mean(),se(diff)]],flush=True)
