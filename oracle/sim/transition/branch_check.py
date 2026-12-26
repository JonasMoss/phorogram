"""Check the predicted number of savings against exact full dynamic programming."""
from itertools import product
from math import lcm, exp

def check(g,a,v):
    # z=a/100, U=v/200. Cost multiplied by 12*200^2*lcm(1,...,n).
    L=lcm(*range(1,sum(g)+1))
    def cost(i,j):
        k=j-i
        x=k*(v-a*(i+j))%200
        return 4*a*a*k**3*L+12*min(x,200-x)**2*(L//k)
    dp={0:(0,0)}
    t=0
    inc=[]
    for k in g:
        i,t=t,t+k
        dp[t]=min((c+cost(r,t),m+1) for r,(c,m) in dp.items())
        x=k*(v-a*(i+t))
        assert x%200!=100
        inc.append((x+100)//200)
    savings=0
    def unit(r):
        return 0<=r<len(g) and g[r]==1
    def center(x):
        return (x+100)%200-100
    def survives(x,u,w):
        d=100-2*a
        return not u or x+50<d or (2*(x+50)<3*d and w)
    i=run=0
    for r,k in enumerate(g):
        if a==50:
            run=run+1 if k==1 else 0
            savings+=run>0 and run%2==0
        elif g[r:r+2]==(1,1):
            x=center(v-a*(2*i+2))
            if abs(x)>50:
                savings+=1
                if unit(r+2) and abs(center(x-2*a))>50:
                    savings-=1
            elif survives(x,unit(r-1),unit(r-2)) and survives(-x,unit(r+2),unit(r+3)):
                savings+=1
        elif g[r:r+2] in ((1,2),(2,1)):
            if inc[r]*g[r+1]==inc[r+1]*k and not unit(r-1 if k==1 else r+2):
                savings+=1
        i+=k
    assert len(g)-savings==dp[t][1],(g,a,v,savings,dp[t])

if __name__=='__main__':
    count=0
    for a in [34,38,40,44,48,50]:
        for v in range(1,200,2):
            for g in product([1,2],repeat=7):
                check(g,a,v)
                count+=1
    print(count,'exact cases passed')
    p=exp(-1)
    print('left, value, right:',1-p*p*(1+(1-p)**2)/2,1-p*p/(1+p),1-p*p/2)
