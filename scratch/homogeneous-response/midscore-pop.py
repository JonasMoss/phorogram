import sys
s=open('midscore-data.py').read().split("if __name__")[0]
exec(s)
order=8
def normal(r=6):
    nodes=normal_grid(r)
    central=[(g,p) for g,p in nodes if 0<g<3*S]
    tail=[(g,p) for g,p in nodes if g>=3*S]
    total=sum(p for g,p in tail)
    central.append((sum(g*p for g,p in tail)//total,total))
    result=[(s*g,p) for g,p in central for s in [-1,1]]
    result.append((0,S-sum(p for g,p in result)))
    return result
atoms=normal()
print(len(atoms),len(drifts))
for x,p in atoms:print(x/S,p/S)
for b in drifts:
 cells=list(bridge_cells(b,order))
 print(float(b),len(cells))
 for low,prob,m,p,vm,vu,mu,sig in cells:
     print(float(low),prob/S,*((v.lo+v.hi)/(2*S) for v in [m,p,vm,vu,mu]),sig/S)
