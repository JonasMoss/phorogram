"""Regression only. Check vectorised upper search against a scalar recurrence.
Use deterministic input in disposable builds, separate from validation.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run, check_output
import random
import os

reference=r"""
 auto upper=[&](long double slope,long double price){
   vector<array<long double,2>> cost(n+1);
   long double best=-1e30L;
   for(int j=0;j<=n;j++){
     if(j>K*R)cost[j].fill(-1e30L);
     for(int i=max(j-K*R,0);i<=j-R;i++){
       long double l=(j-i)*h;
       for(int r=0;r<2;r++)for(int s=0;s<2;s++){
         long double u=r?hi[i]:lo[i],v=s?hi[j]:lo[j];
         long double score=(area[j]-(long double)area[i])-l*(u+v)
           +(1-.225L)*(v-u)*(v-u)/(slope*l)-slope*l*l*l/12
           -price+.225L/slope+.3L*l;
         cost[j][s]=max(cost[j][s],cost[i][r]+score*T/(T-l+h));
       }
     }
     if(j>=n-K*R)best=max({best,cost[j][0],cost[j][1]});
   }
   return best/T;
 };
"""
source=Path('knot-triangle.cpp').read_text().replace('r<1536','r<2')
header=Path('knot-draw.h').read_text().replace('/dev/urandom','bits')
with TemporaryDirectory() as temp:
    os.chdir(temp)
    Path('knot-draw.h').write_text(header)
    Path('bits').write_bytes(random.Random(315711).randbytes(4000000))
    def scores(code,flags):
        Path('check.cpp').write_text(code)
        run(['g++','-std=c++17','-ffp-contract=off',*flags,'check.cpp','-o','check'],check=True)
        data=check_output(['./check'],env=dict(os.environ,OMP_NUM_THREADS='1'))
        return list(map(float,data.split()))
    vec=scores(source,['-O3','-march=native','-mprefer-vector-width=512','-fno-math-errno','-fopenmp'])
    scalar=scores(source[:source.index(' auto upper=')]+reference+
                  source[source.index(' // Lower program'):],['-O2','-fno-tree-vectorize'])
    assert len(vec)==len(scalar)==8
    delta=max(abs(a-b) for a,b in zip(vec,scalar))
    print('maximum absolute discrepancy across two blocks and four corners',delta)
    assert delta<1e-9
