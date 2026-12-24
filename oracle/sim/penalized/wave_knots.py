"""Try the sister project's knot intensities for the trend in a histogram score."""
from concurrent.futures import ProcessPoolExecutor
import csv
import numpy as np
from scipy.stats import binom
from relaxed import solve_width
from wave import draws, W


def pilot(x, s, sliding=False):
    """Unit-interval polynomial cases s=1,2 of splines/sim/spline_knots.R."""
    n = len(x)
    B = round(n**(1/(2*s+3)))
    k = 2**s
    signs = np.array([-1,1] if s==1 else [1,-1,-1,1])
    scales = (1,2,4,8)
    cells = np.clip(np.ceil(x*k*B*8).astype(int)-1,0,k*B*8-1)
    fine = np.bincount(cells,minlength=k*B*8)
    level = np.ones(B,dtype=int)
    scans = sum(k*B*r-2*k+1 for r in scales[1:])
    a = 4**s
    threshold = ((3*a-1)*n-(a-1))/(a*(n+1))
    total,slope = (112,79) if s==1 else (1984,1789)
    windows = np.lib.stride_tricks.sliding_window_view
    for r in scales[1:]:
        z = fine.reshape(k*B*r,-1).sum(1)
        groups = windows(z,2*k)
        t = groups.sum(1)
        delta = np.abs(groups@np.r_[-signs,signs])
        keep = np.flatnonzero(delta**2 > threshold*t)
        t = t[keep]
        j = (t+delta[keep])//2
        j0 = np.floor((t+np.sqrt(threshold*t))/2)+1
        def weight(v):
            return total*binom.sf(v-1,t,.5)+slope*(v/t)*(2*v-t-1)*binom.pmf(v,t,.5)
        hits = keep[scans*weight(j)<=weight(j0)]
        level[(hits[:,None]+np.arange(2*k))//(k*r)] = r
    eps = 1/(1+np.log(n))
    mult = k if sliding else 1
    q = np.empty(B*8*mult)
    for r in np.unique(level):
        b = B*r
        z = fine.reshape(k*b,-1).sum(1)
        mat = windows(z,k) if sliding else z.reshape(b,k)
        density = mat.sum(1)*b/n
        energy = (2**(s*(s+3)//2)*float(b)**(s+1)*(mat@signs)/n)**2
        if sliding:
            def pool(v):
                return np.convolve(v,np.ones(k))/np.convolve(np.ones(len(v)),np.ones(k))
            density,energy = pool(density),pool(energy)
        v = (energy/((6 if s==1 else 180)*(density+eps)))**(1/(2*s+1))
        use = np.repeat(level==r,8*mult)
        q[use] = np.repeat(np.clip(v,eps,1/eps),8//r)[use]
    return q, max(1,round(n**(1/(2*s+1))*q.mean()))


def periodic(count):
    """Exploratory periodic pilot. Threshold the first eight harmonics."""
    n = sum(count)
    freq = np.arange(1,9)
    def basis(size):
        return np.exp(2j*np.pi*np.outer((np.arange(size)+.5)/size,freq))
    coef = (np.array(count) @ basis(len(count)).conj())/n
    coef[np.abs(coef)<np.sqrt(np.log(n)/n)] = 0
    z = basis(2048)
    density = 1+2*(z@coef).real
    curvature = -2*(z@(coef*(2*np.pi*freq)**2)).real
    return (curvature**2/np.maximum(.05,density))**.2 if coef.any() else np.ones(1)


def quantiles(q,k,G):
    knots = np.interp(np.linspace(0,1,k+1),np.r_[0,np.cumsum(q)]/sum(q),
                      np.linspace(0,1,len(q)+1))
    idx = np.rint(G*knots).astype(int)
    for i in range(1,k):
        idx[i] = np.clip(idx[i],idx[i-1]+1,G-k+i)
    return tuple(idx)


def trial(arg):
    n,rep,shift,x = arg
    x = (x+shift)%1
    G,B = 64,16
    count = np.bincount((x*G).astype(int),minlength=G).tolist()
    t = np.arange(G+1)/G
    mass = t+.8*(np.sin(W*(t-shift))+np.sin(W*shift))/W
    p = np.r_[0,np.cumsum(count)]/n
    theta = W*((np.arange(16384)+.5)/16384-shift)
    f = 1+.8*np.cos(theta)
    rules = {'periodic':(periodic(count),8),'equal4':(np.ones(1),4),'equal8':(np.ones(1),8),
             'population_linear':((np.cos(theta)**2/f)**.2,8),
             'population_hist':((np.sin(theta)**2/f)**(1/3),8)}
    for name,s,sliding in [('linear',2,False),('sliding',2,True),('hist',1,False)]:
        q,k = pilot(x,s,sliding)
        rules[name] = q,8
        if s==2:
            rules[name+'_count'] = q,k
    cache = {}
    rows = []
    for method,(q,k) in rules.items():
        knots = quantiles(q,k,G)
        if knots not in cache:
            _,idx = solve_width(count,k,B,6,knots=knots)
            h = np.diff(p[idx])/np.diff(t[idx])
            loss = (1.32+h@np.diff(p[idx]-2*mass[idx]))*256
            cache[knots] = (loss,len(h))
        rows.append((rep,shift,method,k,' '.join(map(str,knots)),*cache[knots]))
    return rows


if __name__=='__main__':
    args = [(n,i,shift,x) for n,i,_,x in draws() if n==4096 for shift in (0,1/16)]
    with ProcessPoolExecutor(4) as pool,open('wave_knots.csv','w') as out:
        w = csv.writer(out,lineterminator='\n')
        w.writerow(['rep','shift','method','blocks','knots','loss','bins'])
        for i,rows in enumerate(pool.map(trial,args)):
            w.writerows(rows)
            if i%20==19:
                out.flush()
                print(i+1,flush=True)
