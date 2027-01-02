from analyze import *
d=load('c_price.txt',False);cv=cvs('cv16.txt');print('cont R=16 K=40')
for k in sorted(d):
    c,l=at(d,k,cv,2,0),at(d,k,cv,2,1);e=[at(d,k,None,2,j)[0] for j in(3,4,5,6)]
    print(f'  price {k[1]:<5g} knots {c[0]:.4f} ({c[1]:.4f}) loss {l[0]:.5f} ({l[1]:.5f}) gaps<.05,.1,.2,.5 per unit',*[f'{x:.4f}' for x in e])
d=load('c_grid.txt',False);R=sorted({k[0] for k in d});print('cont grid n',len(d[(R[0],0)]))
for r in R:
    e=[at(d,(r,0.),None,2,j)[0] for j in(3,4,5,6)]
    o=f'  r {r:<5g} knots {at(d,(r,0.),None,2,0)[0]:.4f} loss {at(d,(r,0.),None,2,1)[0]:.5f} gaps '+' '.join(f'{x:.4f}' for x in e)
    if 2*r in R: D=diff(d,(r,0.),(2*r,0.));o+=f' drop {D[0]:.5f} ({D[1]:.5f})'
    print(o)
