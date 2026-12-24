"""Count-selected irregular affine trends for width-limited residual histograms."""
import numpy as np
from rank_one import design
from relaxed import heights, solve_width


def trend(count, k, *, fixed=False, charge=6., steep=16., hidden=None, radius=None, weight=1.):
    """Optimize empirical affine energy on a 4k lattice, using cell midpoints."""
    if isinstance(charge,str) and charge != 'ure':
        raise ValueError("unknown block price")
    if k < 1 or len(count) % (4*k) or (charge != 'ure' and charge < 0) or steep < 0:
        raise ValueError("need 4k dividing grid size and nonnegative penalties")
    G, n = len(count), sum(count)
    L, h = 4*k, G//(4*k)
    mass = np.r_[0., np.cumsum(count)/n]
    moment = np.r_[0., np.cumsum(np.asarray(count)*(np.arange(G)+.5))/(n*G)]
    if charge == 'ure':
        if n < 2:
            raise ValueError("sample variance requires at least two observations")
        second = np.r_[0., np.cumsum(np.asarray(count)*((np.arange(G)+.5)/G)**2)/n]
    if radius is not None and (not isinstance(radius, (int, np.integer)) or radius < 1):
        raise ValueError("radius must be a positive number of cells")
    if weight < 0:
        raise ValueError("negative contrast weight")
    if hidden is not None and not 1 <= hidden <= G:
        raise ValueError("hidden width must be in grid cells")
    # Charge interior knots for an empirical contrast between adjacent windows.
    fee = np.zeros(L+1)
    if hidden is None:
        limit = 2*h if radius is None else min(radius,2*h)
        for i in range(1,L):
            x = i*h
            r = min(limit,x,G-x)
            diff = mass[x+r]-2*mass[x]+mass[x-r]
            fee[i] = min(steep/n,weight*diff**2*G/(2*r))
    # Cost of a segment is minus the integrated squared affine projection
    # plus its block penalty and the fee at its left endpoint.
    edge = np.full((L+1,9), np.inf)
    for j in range(2,L+1):
        for length in range(2,min(8,j)+1):
            i = j-length
            a,b = i*h,j*h
            p = mass[b]-mass[a]
            z = moment[b]-moment[a]-(a+b)*p/(2*G)
            width = length/L
            slope_energy = 12*z*z/width**3
            discount = 0.
            if hidden is not None:
                # Worst fraction of slope energy hidden by aligned binning.
                full,rem = divmod(b-a,hidden)
                discount = ((full*hidden**3+rem**3)/(b-a)**3)**2
            energy = p*p/width+slope_energy
            if charge == 'ure':
                # Twice the estimated variance of the two sample means.
                mid = (a+b)/(2*G)
                q = second[b]-second[a]-2*mid*z-mid**2*p
                diagonal = p/width+12*q/width**3
                price = 2*max(0.,diagonal-energy)/(n-1)
            else:
                price = charge/n
            edge[j,length] = -p*p/width-(1-discount)*slope_energy+fee[i]+price
    layers = k if fixed else 1
    best = np.full((layers+1,L+1),np.inf)
    prev = np.zeros_like(best,dtype=int)
    best[0,0] = 0.
    if not fixed:
        best[1,0] = 0.
    for t in range(1,layers+1):
        for j in range(2,L+1):
            candidates = edge[j,2:min(j,8)+1]+best[t-int(fixed),j-2::-1][:7]
            length = 2+int(np.argmin(candidates))
            best[t,j] = candidates[length-2]
            prev[t,j] = j-length
    knots = [L]
    t = layers
    while knots[-1]:
        knots.append(prev[t,knots[-1]])
        t -= int(fixed)
    return np.array(knots[::-1])*h


def select(params, *, fixed=False, charge=6., steep=16., factor=1.5, geometry=None):
    """Use the original capped fee, or slope, haar or residual geometry.

    Explicit geometry replaces the steep cap. Use charge='ure' for the
    fixed-partition unbiased risk correction or a number for price times n.
    """
    count,k,d,B,K = params
    G,n = len(count),sum(count)
    b = 2**(min(B,K).bit_length()-1)
    ref = np.arange(0,G+1,G//b)
    if B==1:
        return ref,np.array([0,G]),True
    k0 = min(k,b//2)
    q = G//k0
    m = min(3*q//4,max(G//b,int(factor*G/d)))
    if geometry not in (None, 'slope', 'haar', 'residual'):
        raise ValueError("unknown trend geometry")
    hidden = m if geometry == 'slope' else None
    radius = G//b if geometry in ('haar','residual') else None
    weight = .25 if geometry == 'residual' else 1.
    knots = trend(count,k0,fixed=fixed,charge=charge,
                  steep=steep if radius is None else np.inf,
                  hidden=hidden,radius=radius,weight=weight)
    _,cuts = solve_width(count,len(knots)-1,B,m,knots=knots)
    if d>B or k0!=k or 256*m>q or m*d<G:
        delta = (np.repeat(heights(count,cuts),np.diff(cuts))-
                 np.repeat(heights(count,ref),np.diff(ref)))
        if n**(2/3)*np.mean(delta**2)>64:
            return ref,knots,True
    return cuts,knots,False


def fit(x,lam=1,**options):
    params = design(x,lam)
    cuts,knots,_ = select(params,**options)
    G = len(params[0])
    return cuts/G,heights(params[0],cuts),knots/G
