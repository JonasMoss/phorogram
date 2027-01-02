"""Exact product decisions for the direct-risk tessellation."""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from pathlib import Path
import argparse, csv, re, runpy

U=10**12
DEN=2*U+10_000_000
ERR=500_000_000
q=F(13,20)
x=[]
for i in range(7):
    t=F(32+3*i,20)
    x.extend((t,F(j,5)/t) for j in range(6))
faces=[]
for i in range(6):
    for j in range(5):
        a=6*i+j
        faces.extend([(a,a+1,a+7),(a,a+6,a+7)])
def entries(face):
    return combinations_with_replacement(face,2)
pairs=sorted(set(pair for face in faces for pair in entries(face)))
assert len(pairs)==143 and len(faces)==60

def target(t):
    v=9*q**3*U**3/(16*t)
    a,b=0,U
    while b>a+1:
        m=(a+b)//2
        if m**3>=v:b=m
        else:a=m
    assert (b-1)**3<v<=b**3
    return b

def allowances():
    assert F('1.1696')**3<F('1.6')
    assert F('.8254818122')**3<F(9,16)
    h=F(1,64)
    assert F('1.65')*F('2.5')*h*h/12+F('1e-7')<F('.001')
    assert F('1.64')*(1-F(1,640**2))/64-(1+F(1,640**2))/(640*32)>F(1,40)
    a=s=F(1)
    for k in range(1,61):
        a*=(25-F('.625')/4)/k
        s+=a
    u=300*h/40
    assert 8/h/s/(u-u**2/2+u**3/6-u**4/24)<F('1e-7')
    runpy.run_path(str(Path(__file__).with_name('tess-tail-check.py')))['check']()

def read(path,partial):
    lines=path.read_text().splitlines()
    n=len(lines)//42
    if not (len(lines)==42*896 or partial and 0<n<=896):
        raise ValueError('expected 896 complete blocks')
    for r in range(n):
        row=[]
        for j in range(42):
            a,b,*v=lines[42*r+j].split()
            if (int(a),int(b))!=(r,j) or len(v)!=3 or not all(
                    re.fullmatch(r'-?[0-9]+\.[0-9]{12}',y) for y in v):
                raise ValueError((r,j))
            row.append(tuple(int(y.replace('.','')) for y in v))
        yield row

def products(path,partial):
    targets=[target(t) for t,s in x]
    coeff={}
    for i,j in pairs:
        dt=x[i][0]-x[j][0]
        ds=x[i][1]-x[j][1]
        b=dt.denominator*ds.denominator
        coeff[i,j]=int(dt*b),int(ds*b),b
    nums=dict.fromkeys(pairs,1)
    count=0
    for row in read(path,partial):
        count+=1
        for i,j in pairs:
            u,v,b=coeff[i,j]
            A,g,h=row[i]
            B,k,l=row[j]
            m=((A+B-targets[i]-targets[j])*b-(g-k)*u-(h-l)*v)//(2*b)
            f=2*U+m-ERR
            if f<=0:raise SystemExit('nonpositive factor, no rejection')
            nums[i,j]*=f
    return count,nums

def check():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('path',type=Path)
    p.add_argument('--partial',action='store_true')
    p.add_argument('--report',type=Path)
    args=p.parse_args()
    if not __debug__:raise RuntimeError('enable assertions')
    allowances()
    n,nums=products(args.path,args.partial)
    den=DEN**n
    least=min(nums,key=nums.get)
    val=nums[least]
    print('blocks',n,'weakest pair',least,'product',val/den)
    print('triangles above threshold',sum(min(nums[p] for p in entries(f))>=100*den for f in faces))
    if args.report and not args.partial:
        with args.report.open('w') as stream:
            wr=csv.writer(stream,lineterminator='\n')
            wr.writerow(['face','a','b','c','worst_i','worst_j','product','above_100'])
            for i,f in enumerate(faces):
                pair=min(entries(f),key=nums.get)
                w=nums[pair]
                wr.writerow([i,*f,*pair,w/den,int(w>=100*den)])
    if val<100*den:
        print('No 99% rejection for the whole region.')
        return
    lo,hi=0,U
    while lo+1<hi:
        m=(lo+hi)//2
        if 100*(DEN+m)**n<=val:lo=m
        else:hi=m
    assert 100*(DEN+lo)**n<=val<100*(DEN+lo+1)**n
    a=F(lo,U)
    excess=F('1.1696')*a/q
    for k,v in [('raw',a),('excess',excess),('risk',excess+F('.8254818122'))]:
        print(k,'>=',int(v*10**9)/10**9)

if __name__=='__main__':check()
