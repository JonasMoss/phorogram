import random,math
# uniform, n fixed: greatest = #{1<=j<=n : exactly j observations <= j/n}, least = 1
def g(n,r):
    c=[0]*n
    for _ in range(n): c[min(n-1,int(r.random()*n))]+=1
    s=k=0
    for j in range(n):
        s+=c[j]
        k+= s==j+1 and True
    return k-1
def two(n,r):
    # f=1/2 on (0,1), 1/4 on (1,3): counts N in (0,1); n/2 not special for flats: gap of the two parts
    N=sum(r.random()<.5 for _ in range(n)); return g(N,r)+g(n-N,r)
r=random.Random(1)
for n,R in((100,20000),(1000,5000),(10000,600)):
    v=[g(n,r)/math.sqrt(n) for _ in range(R)]
    print('uniform',n,sum(v)/R,'->',math.sqrt(math.pi/2),sum(x*x for x in v)/R,'-> 2')
