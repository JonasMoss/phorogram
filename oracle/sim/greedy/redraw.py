"""Local refitting of empirical histograms on [0,1]. Requires only NumPy."""
import numpy as np
if __package__:
    from .practical import pilot, integrals, refine
else:
    from practical import pilot, integrals, refine


def _path(prev, end):
    path = [end]
    while path[-1]:
        path.append(prev[path[-1]])
    return np.array(path[::-1], dtype=int)


def _search(p, q, first):
    """Shortest path to every grid point j with legal predecessors first[j]:j."""
    size = len(p)
    best = np.zeros(size)
    prev = np.zeros(size, dtype=int)
    # Batch the score calculation, with no more than about 128k edges per batch.
    width = int(np.max(np.arange(size)-first))
    batch = max(1, 131072//width)
    for start in range(1, size, batch):
        stop = min(start+batch, size)
        j = np.arange(start, stop)
        lengths = j-first[start:stop]
        offsets = np.arange(lengths.max(), 0, -1)
        i = np.maximum(0, j[:,None]-offsets)
        costs = (p[j,None]-p[i])*(q[j,None]-q[i])/offsets
        for end, row, n in zip(j, costs, lengths):
            lo = end-n
            candidate = row[-n:]+best[lo:end]
            step = candidate.argmin()
            best[end] = candidate[step]
            prev[end] = lo+step
    return best, prev


def _verify(p, g, first, best):
    """Check Bellman inequalities on omitted edges, in batches of doubling width."""
    # Adding the squared grid-cell means converts every edge score to
    # a squared error. The variance on a suffix bounds this error below.
    q = p-2*g
    ss = np.r_[0.,np.cumsum(np.diff(g)**2)]
    minimum = best+ss
    j = np.flatnonzero(first)
    right = first[j]-1
    width = 1
    tol = 64*len(p)*np.finfo(float).eps*max(ss[-1],np.max(np.abs(best)))
    while len(j):
        variance = ss[j]-ss[right]-(g[j]-g[right])**2/(j-right)
        check = minimum[right]+variance <= best[j]+ss[j]+tol
        # Directly test the few bands whose lower bounds were inconclusive.
        for b,r in zip(j[check],right[check]):
            a = np.arange(max(0,r-width+1),r+1)
            if np.any(best[a]+(p[b]-p[a])*(q[b]-q[a])/(b-a) < best[b]):
                return False
        keep = right>=width
        j = j[keep]
        right = right[keep]-width
        # minimum[r] is the minimum adjusted prefix cost over the last
        # width entries through r, clipped at zero.
        minimum = np.minimum(minimum,np.r_[np.full(width,np.inf),minimum[:-width]])
        width *= 2
    return True


def partition(p, g, method="span", k=8):
    """Return fitted grid indices. p and g are cumulative masses including 0."""
    if not isinstance(k, (int, np.integer)) or k<1:
        raise ValueError("k must be a positive integer")
    if method not in ("greedy","redraw","span","verified","full"):
        raise ValueError("Use greedy, redraw, span, verified or full")
    n = len(p)-1
    q = p-2*g
    if method == "full":
        return _path(_search(p,q,np.zeros(n+1,dtype=int))[1],n)
    a = refine([0,n],p,g)
    if method == "greedy":
        return a
    m = len(a)-1
    k = min(int(k),m)
    if method in ("span","verified") or k==m:
        # Each end in (a[b-1],a[b]] may start as early as a[b-k].
        first = np.r_[0, np.repeat(a[np.maximum(0,np.arange(1,m+1)-k)],np.diff(a))]
        best, prev = _search(p,q,first)
        if method == "verified" and not _verify(p,g,first,best):
            return partition(p,g,"full")
        return _path(prev,n)
    # Optimize the grouping too. A shortest path from anchor i gives the
    # cost of every block ending at an anchor up to k bins to its right.
    best = np.full(m+1,np.inf)
    best[0] = 0.
    parent = np.zeros(m+1,dtype=int)
    paths = []
    for i in range(m):
        last = min(i+k,m)
        s = slice(a[i],a[last]+1)
        cost, prev = _search(p[s],q[s],np.zeros(a[last]-a[i]+1,dtype=int))
        paths.append(prev)
        for j in range(i+1,last+1):
            score = best[i]+cost[a[j]-a[i]]
            if score<best[j]:
                best[j], parent[j] = score, i
    result = [n]
    j = m
    while j:
        i = parent[j]
        pos = a[j]-a[i]
        while pos:
            pos = paths[i][pos]
            result.append(a[i]+pos)
        j = i
    return np.array(result[::-1],dtype=int)


def prepare(x):
    x = np.asarray(x,dtype=float)
    if x.ndim!=1 or len(x)<2 or not np.all((x>=0)&(x<=1)):
        raise ValueError("Need at least two observations on [0,1]")
    cells = 8*int(np.ceil(8*np.cbrt(len(x))))
    edges = np.arange(cells+1)/cells
    counts = np.histogram(x,bins=edges)[0]
    p = np.r_[0.,np.cumsum(counts)/len(x)]
    g, sq = integrals(pilot(x),edges)
    return edges,p,g,sq


def fit(x, method="span", k=8):
    """Return edges and empirical heights. Data must be on known support [0,1].

    'greedy' recursively splits. 'redraw' optimally groups up to k greedy
    bins at a time and refits inside each group. 'span' limits each new bin
    to intersecting at most k greedy bins. 'verified' checks every omitted
    edge by bounds or direct comparison, falling back to 'full' if needed.
    'full' searches the whole grid.
    No compression is applied. Interior edges belong to the bin on the right.
    """
    edges,p,g,_ = prepare(x)
    indices = partition(p,g,method,k)
    return edges[indices],np.diff(p[indices])/np.diff(edges[indices])
