from analyze import *
import glob
rows={}
for f in('c_K.txt','c_K16.txt','c_price.txt'):
    for l in open(f):
        x=l.split()
        if len(x)==12: rows[(float(x[0]),float(x[1]),int(x[4]),float(x[3]),int(x[2]))]=(float(x[6])+float(x[3])*float(x[5]),float(x[5])) # loss plus price, the quantity searched
def cmpK(r,T,a,b,p):
    S=[k[4] for k in rows if k[:4]==(r,T,a,p) and (r,T,b,p,k[4]) in rows]
    if len(S)>1:
        y=[rows[(r,T,a,p,s)][0] for s in S];z=[rows[(r,T,b,p,s)][0] for s in S];e=est(np.array(y)-z);print(f'r {r} T {T} price {p}: K={a} {np.mean(y):.5f} K={b} {np.mean(z):.5f} difference {e[0]:.5f} ({e[1]:.5f}) knots',np.mean([rows[(r,T,b,p,s)][1] for s in S]),'n',len(S))
for p in(0.,.1,1.):
    cmpK(8.,100.,40,160,p);cmpK(8.,100.,160,640,p);cmpK(16.,200.,40,160,p)
d=load('c_grid160.txt',False);R=sorted({k[0] for k in d})
for r in R:
    o=f'  r {r:<5g} K120 knots {at(d,(r,0.),None,2,0)[0]:.4f} loss {at(d,(r,0.),None,2,1)[0]:.5f}  gaps '+' '.join('%.4f'%at(d,(r,0.),None,2,j)[0] for j in(3,4,5,6))
    if 2*r in R: D=diff(d,(r,0.),(2*r,0.));o+=f' drop {D[0]:.5f} ({D[1]:.5f})'
    print(o)
