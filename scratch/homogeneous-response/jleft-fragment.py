S, PI, PI_UP = area["S"], area["PI"], area["PI_UP"]
root, expneg, survival = area["root"], area["expneg"], area["survival"]
H, extent, step = int(h*mesh), 5*mesh, 4
assert H == h*mesh and mesh == 32*step


@lru_cache(None)
def margin(i):
    # Integral of z^(-1/2) times a lower bound on the factors independent of x.
    a, b = Q(i,mesh), Q(i+1,mesh)
    dz = 2*(root(b)-root(a)-1)
    assert dz > 0
    pref = dz*root(h*h/(2*PI_UP))//S
    mean = root(PI*a/8) if b<h else root(PI_UP*b/8)+1
    loss = (b-h)*Q(mean,S)+b*max((a-h)**2,(b-h)**2)/24+b*h*h/12
    return pref*expneg(loss)//S


@lru_cache(None)
def kernel(j):
    # x in [j,j+1]/mesh and z in [i,i+1]/mesh.
    # Apply expneg to z(x+(z-h)/2)^2/2 at its upper bound.
    row = []
    for i in range(extent):
        m = max(abs(2*j+i-H),abs(2*j+i-H+3))
        num = (i+1)*m*m
        f = S+(-num*S//(8*mesh**3*2**24))
        assert f > 0
        for _ in range(24):
            f = f*f//S
        row.append(margin(i)*f//S)
    return row


@lru_cache(None)
def transition(j):
    return [x*survival(2*(i-H+j))//S for i,x in enumerate(kernel(j))]


@lru_cache(None)
def projected(j):
    # Sum over positive plateau lengths r/mesh up to 1.
    row = [0]*(2*mesh)
    for r in range(step,mesh+1,step):
        for i,x in enumerate(kernel(j-r)[:2*mesh]):
            row[i] += x*survival(2*(i-H+j-2*r))//S
    return row


@lru_cache(None)
def directed(d):
    assert 0 < d < 2
    # Enclose w(z)=z(d-z)_+ on each cell.
    def weight(i):
        z = Q(i,mesh)
        return max(0,z*(d-z))
    def upper(i):
        if 2*i <= d*mesh <= 2*(i+1):
            return d*d/4
        return max(weight(i),weight(i+1))
    W = 10**12
    lo = [int(W*min(weight(i),weight(i+1))) for i in range(int(d*mesh))]
    up = [int(W*upper(i))+1 for i in range(extent)]
    order = sorted(range(extent),key=up.__getitem__)
    seq = sorted((v,i) for i,v in enumerate(lo))
    total = proj = 0
    for j in range(-3*mesh,3*mesh):
        right, layers = transition(j), projected(j)
        left = transition(-j-1)
        # The atom at zero and then all left cells with upper cost below v.
        mass = survival(-2*(H+j+1))
        bill = t = 0
        for v,i in seq:
            while t < extent and up[order[t]] < v:
                u = order[t]
                mass += left[u]
                bill += left[u]*up[u]
                t += 1
            total += right[i]*(mass*v-bill)
            proj += layers[i]*(mass*v-bill)
    scale = 2*mesh*W*S**2
    return Q(total,scale), Q(2*step*proj,mesh*scale)/d


