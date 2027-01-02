"""Integer comparison and exact coverage checks. Run from this directory."""
import argparse, csv, re, runpy
from pathlib import Path
from fractions import Fraction as F
from itertools import combinations_with_replacement as pairs
meshlib=runpy.run_path('global-mesh.py')
U=10**12
scale={'small':19,'outer':F('3.8'),'belt':F('4.1'),'high':F('5.8'),'tip':21,'top':F('7.2'),'right':F('7.2')}

def inputs(name):
    vertices,faces=meshlib['mesh'](name)
    exact=[tuple(map(F,line.split())) for line in Path('global-'+name+'.in').read_text().splitlines()]
    assert vertices==exact
    return vertices,faces

def geometry():
    assert F('4.3')**2>F('2.632')**3
    for name in scale:
        v,f=inputs(name)
        ts=sorted(set(t for t,p,z in v))
        prices=sorted(set(p for t,p,z in v))
        if name=='tip':
            assert ts==[1] and min(prices)==F('13.4') and max(prices)==16
            continue
        if name=='right':
            assert min(ts)==F('4.3') and max(ts)==F('5.65') and min(prices)==0 and max(prices)==16
            continue
        if name=='top':
            assert min(ts)==1 and max(ts)==F('4.3') and max(prices)==16
            assert all(min(prices)*(a+b)**2<=4*a*b*F('13.4') for a,b in zip(ts,ts[1:]))
            continue
        assert min(ts)==1 and max(ts)<=F('4.3')
        if name=='small':
            assert ts==[1] and min(prices)==0 and max(prices)>=F('13.35')
            continue
        assert max(ts)==F('4.3')
        # Along a chord at price p, physical price <= p(a+b)^2/(4ab).
        for a,b in zip(ts,ts[1:]):
            if name=='outer':
                assert min(prices)==0 and max(prices)>=F('1.02')
                assert b<=F('1.6') or a>=F('2.5') or (a,b)==(F('1.6'),F('2.5'))
            else:
                limit=F('3.5') if name=='high' else (F(1) if a>=F('1.6') and b<=F('2.5') else F('1.02'))
                assert min(prices)*(a+b)**2<=4*a*b*limit
                assert max(prices)>=(F('13.35') if name=='high' else F('3.5'))
        if name=='belt':assert {F('1.6'),F('2.5')}<=set(ts)
    assert F('5.65')**2>F('3.156')**3 and F('3.156')**2>12*F('.83')
    assert 16**2>36*12*F('.83')**3
    print('Coverage checks passed')

def target(t):
    y=F('.83')**3*U**3/t
    lo,hi=0,U
    while hi-lo>1:
        m=(lo+hi)//2
        if m**3>=y:hi=m
        else:lo=m
    assert (hi-1)**3<y<=hi**3
    return hi

def products(name,partial):
    v,faces=inputs(name)
    count=len(v)
    edges=sorted({e for face in faces for e in pairs(face,2)})
    coef={}
    c=int(scale[name]*U)
    for i,j in edges:
        t,p,_=v[i];u,r,_=v[j]
        dt=t-u
        ds=p/t-r/u
        b=dt.denominator*ds.denominator
        coef[i,j]=(int(dt*b),int(ds*b),b)
    targets=[target(t) for t,p,z in v]
    nums=dict.fromkeys(edges,1)
    lines=Path('global-'+name+'.txt').read_text().splitlines()
    n=len(lines)//count
    assert n>0 and (partial or len(lines)==n*count)
    for k in range(n):
        row=[]
        for j in range(count):
            a,b,*scores=lines[count*k+j].split()
            assert (int(a),int(b))==(k,j) and len(scores)==3
            assert all(re.fullmatch(r'-?[0-9]+\.[0-9]{12}',s) for s in scores)
            row.append(tuple(int(s.replace('.','')) for s in scores))
        for i,j in edges:
            u,w,b=coef[i,j]
            A,g,h=row[i];B,r,s=row[j]
            num=(A+B-targets[i]-targets[j])*b-(g-r)*u-(h-s)*w
            val=c+num//(2*b)-500_000_000
            assert val>0
            nums[i,j]*=val
    return n,nums,(c+10_000_000)**n,faces

def refined(face,nums,den):
    # Split once at edge midpoints. Each local coefficient of the
    # log quadratic is a mean of four original log coefficients.
    a,b,c=face
    aa,bb,cc=(a,a),(b,b),(c,c)
    ab,bc,ac=(a,b),(b,c),(a,c)
    sub=[(aa,ab,ac),(bb,ab,bc),(cc,ac,bc),(ab,bc,ac)]
    w=min(nums[min(i,k),max(i,k)]*nums[min(i,l),max(i,l)]*
          nums[min(j,k),max(j,k)]*nums[min(j,l),max(j,l)]
          for f in sub for (i,j),(k,l) in pairs(f,2))
    return w>=(100*den)**4

def check(name,partial,report):
    n,nums,den,faces=products(name,partial)
    results=[]
    for face in faces:
        i,j=min(pairs(face,2),key=nums.get)
        passed=nums[i,j]>=100*den
        split=not passed and len(face)==3 and refined(face,nums,den)
        results.append((' '.join(map(str,face)),i,j,nums[i,j]/den,int(split),int(passed or split)))
    weakest=min(nums,key=nums.get)
    passed=sum(r[-1] for r in results)
    print(name,'refined',sum(r[-2] for r in results),'blocks',n,'faces',passed,'/',len(faces),'min',weakest,nums[weakest]/den)
    if report and not partial:
        with open('global-'+name+'-faces.csv','w') as f:
            out=csv.writer(f,lineterminator='\n')
            out.writerow(['vertices','i','j','original_product','used_midpoints','passes'])
            out.writerows(results)
    return passed==len(faces)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    parser=argparse.ArgumentParser()
    parser.add_argument('groups',nargs='*')
    parser.add_argument('--partial',action='store_true')
    parser.add_argument('--report',action='store_true')
    args=parser.parse_args()
    for name in args.groups:
        if name not in scale:
            parser.error('unknown group: '+name)
    geometry()
    runpy.run_path('global-tail.py')['verify'](inputs,scale)
    success=all([check(g,args.partial,args.report) for g in args.groups or scale])
    if not args.groups and not args.partial:
        old=runpy.run_path('tess-check.py')
        old['allowances']()
        n,nums=old['products'](Path('tess-validation.txt'),False)
        assert min(nums.values())>=100*(old['DEN']+3_000_000_000)**n
        assert F('.8254818122')+F('.003')*F('1.1696')/F('.65')>F('.83')
        print('Focus passes at 0.83')
        print('All groups pass' if success else 'No global rejection')
    if not success:
        raise SystemExit(1)
