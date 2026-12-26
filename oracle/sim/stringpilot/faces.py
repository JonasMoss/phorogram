"""Check of Lemma 1 in notes/string-pilot-samples.md: for m uniform points X_(i) with heights i-1, the mean number of
edges of the greatest convex minorant whose mean spacing is in A equals sum_j P(mean of j spacings in A)/j."""
import random
random.seed(1)
def edges(X):
    h=[]
    for i,x in enumerate(X):
        while len(h)>1 and (h[-1][1]-h[-2][1])*(x-h[-1][0])>=(i-h[-1][1])*(h[-1][0]-h[-2][0]):h.pop()
        h.append((x,i))
    return [(b[0]-a[0])/(b[1]-a[1]) for a,b in zip(h,h[1:])]
for m,lo,hi in((6,.1,.2),(40,.022,.028),(40,0,1),(200,.0048,.0052)):
    R=20000 if m<100 else 6000;L=[];Q=[]
    for _ in range(R):
        X=sorted(random.random() for _ in range(m));L.append(sum(lo<d<hi for d in edges(X)))
        Q.append(sum(1/j for j in range(1,m) if lo<(X[j]-X[0])/j<hi))
    a,b=sum(L)/R,sum(Q)/R;se=((sum(x*x for x in L)/R-a*a)/R+(sum(x*x for x in Q)/R-b*b)/R)**.5
    print(f"m={m} A=({lo},{hi}) edges {a:.4f} formula {b:.4f} se of difference {se:.4f}")
