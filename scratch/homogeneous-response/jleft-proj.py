exec(open('/workspace/jleft-check.py').read().split("for x in ['1.16'")[0])
@lru_cache(None)
def kernel(j):
    return [margin(i)*exp_grid(3*(i+1)*max(abs(2*j+i-H),abs(2*j+i-H+3))**2)//S
            for i in range(2*mesh)]


step=4
@lru_cache(None)
def right_v(j):
    values=[0]*(2*mesh)
    for r in range(step,mesh+1,step):
        for i,x in enumerate(kernel(j-r)):
            values[i]+=x*survival(2*(i-H+j-2*r))//S
    return values


def directed_V(d):
    # Weight z(d-z)_+ over each interval.
    def weight(i):
        z=Q(i,mesh)
        return max(0,z*(d-z))
    def hi(i):
        if 2*i<=d*mesh<=2*(i+1):
            return d*d/4
        return max(weight(i),weight(i+1))
    W=10**12
    lo=[int(W*min(weight(i),weight(i+1))) for i in range(int(d*mesh))]
    up=[int(W*hi(i))+1 for i in range(length)]
    order=sorted(range(length),key=up.__getitem__)
    seq=sorted((v,i) for i,v in enumerate(lo))
    total=0
    for j in range(-3*mesh,3*mesh):
        right=right_v(j)
        left=transition(-j-1)
        mass=survival(-2*(H+j+1))
        bill=0
        t=0
        for v,i in seq:
            while t<length and up[order[t]]<v:
                q=order[t]
                mass+=left[q]
                bill+=left[q]*up[q]
                t+=1
            total+=right[i]*(mass*v-bill)
    return Q(total*step,mesh*mesh*W*S**2)/d

for x in ['1.169','1.16','1.165','1.1675','1.17','1.1725','1.175','1.18','1.19','1.2']:
    d=Q(x)
    print(x,'V',float(directed_V(d)),'D',float(directed(d)),flush=True)
