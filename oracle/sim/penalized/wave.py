"""Paired wave diagnostics. Run with both solvers built as in README.md."""
from concurrent.futures import ProcessPoolExecutor
import csv
import numpy as np
from rank_one import design, solve
from relaxed import relaxed, solve_width
from relax_study import sample

W = 4*np.pi


def oracle(count, B, mass, width, pins=1):
    """Minimum loss with empirical heights, optional mandatory cuts and width."""
    G = len(count)
    i, j = np.ogrid[:G+1, :G+1]
    p = np.r_[0, np.cumsum(count)]/sum(count)
    delta = p[j]-p[i]
    allowed = (j > i) & (j-i <= width) & (i//(G//pins)==(j-1)//(G//pins))
    cost = np.where(allowed,G*delta*(delta-2*(mass[j]-mass[i]))/np.maximum(j-i,1),np.inf)
    dp = np.full(G+1,np.inf)
    dp[0] = 0
    paths, values = [], []
    for _ in range(B):
        a = dp[:, None]+cost
        paths.append(a.argmin(axis=0))
        dp = a.min(axis=0)
        values.append(dp[-1])
    best = int(np.argmin(values))
    cuts = [G]
    for prev in paths[:best+1][::-1]:
        cuts.append(prev[cuts[-1]])
    assert cuts[-1] == 0 and np.isfinite(values[best])
    return np.array(cuts[::-1])


def trial(arg):
    n, rep, phase, x = arg
    x = (x+phase)%1
    count,k,d,B,K = design(x,1)
    G = len(count)
    t = np.arange(G+1)/G
    mass = t+.8*(np.sin(W*(t-phase))+np.sin(W*phase))/W
    p = np.r_[0,np.cumsum(count)]/n
    b = 2**(min(B,K).bit_length()-1)
    blocks = min(k,b//2)
    q = G//blocks
    m = min(3*q//4,max(G//b,int(1.5*G/d)))
    old = np.arange(0,G+1,G//b) if d>B else np.array(solve(count,k,d,B).cuts)
    free,guard = relaxed(count,k,d,B,K)
    assert not guard
    fits = dict(grid=oracle(count,B,mass,G), original=old,
                pinned_best=old if d>B else oracle(count,B,mass,G,d),
                width_best=oracle(count,B,mass,m), free=free)
    if n==4096:
        for trend in (4,8):
            for width in (6,12):
                fits[f'fixed_{trend}_{width}'] = solve_width(count,trend,B,width)[1]
        assert np.array_equal(fits[f'fixed_{k}_{m}'],free)
    if n==32768 and blocks==16:
        fits['half_blocks'] = solve_width(count,8,B,m)[1]
    # Integrate the true wave and first moment on each block.
    left = t[:-1:q]
    mid = left+.5/blocks
    def prim(z):
        return .8*((z-mid)*np.sin(W*(z-phase))/W+np.cos(W*(z-phase))/W**2)
    f0 = np.diff(mass[::q])
    f1 = prim(left+1/blocks)-prim(left)
    rows = []
    curves = {}
    for method, cuts in fits.items():
        widths = np.diff(t[cuts])
        heights = np.diff(p[cuts])/widths
        truth = np.diff(mass[cuts])/widths
        approx = 1.32 - widths @ truth**2
        counts = widths @ (heights-truth)**2
        cells = np.repeat(heights,np.diff(cuts)).reshape(blocks,q)
        if method in ("fixed_4_6","fixed_8_6"):
            curves[method] = cells.ravel()
        h0 = cells.sum(axis=1)/G
        h1 = cells @ ((np.arange(q)+.5-q/2)/G**2)
        residual = widths @ heights**2 - blocks*(h0@h0)-12*blocks**3*(h1@h1)
        mean_error = blocks*np.sum((h0-f0)**2)
        slope_error = 12*blocks**3*np.sum((h1-f1)**2)
        loss = approx+counts
        assert np.isclose(loss,1.32+heights@np.diff(p[cuts]-2*mass[cuts]))
        rows.append(dict(n=n,rep=rep,shift=phase,k=k,d=d,m=m,method=method,
                         bins=len(widths),slope_ratio=(h1@f1)/(f1@f1),
                         **{key:n**(2/3)*v for key,v in
                         dict(loss=loss,approx=approx,counts=counts,residual=residual,
                              mean_error=mean_error,slope_error=slope_error,
                              remainder=loss-mean_error-slope_error).items()}))
    vals = {r['method']:r for r in rows}
    assert vals['grid']['loss'] <= min(vals['width_best']['loss'],vals['pinned_best']['loss'])+1e-8
    assert vals['width_best']['loss'] <= vals['free']['loss']+1e-8
    assert vals['pinned_best']['loss'] <= vals['original']['loss']+1e-8
    assert vals['free']['residual'] <= vals['width_best']['residual']+1e-8
    return rows, curves


def draws():
    rng = np.random.default_rng(3674)
    for n in (1000,4096,32768):
        for rep in range(100):
            x = sample(rng,n,True)
            for phase in ([0,1/32] if n==32768 else [0]):
                yield n,rep,phase,x


if __name__=='__main__':
    with ProcessPoolExecutor(4) as pool, open('wave.csv','w') as out:
        sums = {}
        for i,(rows, curves) in enumerate(pool.map(trial,draws())):
            if i==0:
                writer = csv.DictWriter(out,fieldnames=list(rows[0]),lineterminator="\n")
                writer.writeheader()
            writer.writerows(rows)
            for name, curve in curves.items():
                sums[name] = sums.get(name,0) + curve
            if i%25==24:
                out.flush()
                print(i+1,flush=True)

    names = sorted(sums)
    np.savetxt('wave_means.csv',np.column_stack([sums[key]/100 for key in names]),
               delimiter=',', header=','.join(names), comments='')
