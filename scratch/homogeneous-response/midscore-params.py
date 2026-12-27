from pathlib import Path
import sys,ast
s=open('midscore-data.py').read().split("if __name__")[0]
s=s.replace("pl=Q('3.141592653589793238462643383279502884197169399375105820974944')","pl=Q('3.141592653589793238')").replace("10**60","10**18").replace("10**42","10**22")
exec(s)
T = 10**11
def interval(x):
    if not isinstance(x,I):
        x=I(x)
    return x.lo*T//S, -(-x.hi*T//S)

def norm():
    pairs = [(g,p) for g,p in normal_grid(6) if g>0]
    atoms = [(g,p) for g,p in pairs if g<3*S]
    tail = [(g,p) for g,p in pairs if g>=3*S]
    mass=sum(p for g,p in tail)
    atoms.append((sum(g*p for g,p in tail)//mass,mass))
    result=[(s*(g*T//S),p*T//S) for g,p in atoms for s in [-1,1]]
    result.append((0,T-sum(p for g,p in result)))
    assert all(p>0 for g,p in result)
    return result

atoms=norm()
print(T,len(atoms),len(drifts))
for g,p in atoms: print(g,p)
for b in drifts:
    cells=list(bridge_cells(b,8))
    print(*interval(b),len(cells))
    assert sum(p for _,p,*r in cells) <= S
    for low,prob,m,p,vm,vu,mu,sig in cells:
        sigma=I(sig,sig)
        print(prob*T//S,*interval(low),*interval(m),*interval(p),*interval(vm),*interval(vu),*interval(mu),
            *(interval(((sigma*sigma+i)/2).sqrt())[0] for i in [0,1]))
data=ast.literal_eval(Path('midscore8.log').read_text().strip().splitlines()[-1])
data=[v-110*max(i-71,0)**2 for i,v in enumerate(data)]
print(*interval(I('.5').sqrt()),*interval(I(Q('1.16')**3).sqrt()),*interval('2.407'),*interval('.87'))
print(*(x*(T//10**6) for x in data))
