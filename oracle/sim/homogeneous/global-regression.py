"""Compare batched recurrences with scalar long-double recurrences.
The input word stream is deterministic for this regression only.
"""
if not __debug__:
    raise RuntimeError("assertions required")

from pathlib import Path
import tempfile, subprocess, os, random
root=Path.cwd()
source=(root/'global.cpp').read_text()
reference=source[:source.index(' // Evaluate eight')]+'''
 using ld=long double;
 Row out;
 for(Vertex node:nodes){
   ld t=node.t,s=node.price/t,z=node.z;
   vector<ld> cost(n+1,-1e30L);
   ld U=-1e30L;
   for(int j=0;j<=n;j++){
     if(j<=K*R)cost[j]=0;
     for(int i=max(0,j-K*R);i<=j-(loose?1:R);i++){
       ld l=ld(j-i)/R;
       ld e=area[j]-ld(area[i])-l*(lo[i]+ld(lo[j]))-t*l*l*l/6-s;
       cost[j]=max(cost[j],cost[i]+T*(e+z*l)/(T-l+h));
     }
     if(j>=n-K*R)U=max(U,cost[j]);
   }
   vector<ld> a(2*n+1),v(2*n+1),f(2*n+1,-1e30L);
   vector<int> pred(2*n+1,-1);
   for(int i=0;i<=n;i++){
     a[2*i]=ld(i)/R; v[2*i]=w[i];
     if(i<n){a[2*i+1]=x[i];v[2*i+1]=lo[i];}
   }
   f[0]=0;
   for(int j=1;j<=2*n;j++){
     for(int i=j-2*R;i>=0 && j-i<=10*R;i--){
       ld l=a[j]-a[i],dw=v[j]-v[i];
       if((i%2||j%2) && l<=1.0000000001L)continue;
       ld score=f[i]+dw*dw/(l*t)-t*l*l*l/12-l*(v[i]+v[j])-s;
       if(score>f[j]){f[j]=score;pred[j]=i;}
     }
   }
   ld dt=0,ds=0;
   for(int j=2*n;j;){
     int i=pred[j];assert(i>=0);
     ld l=a[j]-a[i],dw=v[j]-v[i];
     dt-=dw*dw/(l*t*t)+l*l*l/12;
     ds--;j=i;
   }
   out.push_back({double((f.back()+area[n]-U)/T+z-t*h*h/6-1e-7L),double(dt/T),double(ds/T)});
 }
 return out;
}
'''+source[source.index('int main'):]
with tempfile.TemporaryDirectory() as tmp:
    os.chdir(tmp)
    Path('bits').write_bytes(random.Random(18317).randbytes(1000000))
    Path('knot-draw.h').write_text((root/'knot-draw.h').read_text().replace('/dev/urandom','bits'))
    def run(code,flags):
        Path('test.cpp').write_text(code)
        subprocess.run(['g++','-std=c++17','-ffp-contract=off',*flags,'test.cpp','-o','test'],check=True)
        results=[]
        for mode,names in [('1',['small','tip']),('0',['outer','belt','right','high','top'])]:
            rows=[]
            for name in names:
                lines=(root/('global-'+name+'.in')).read_text().splitlines()
                rows.extend((lines[0],lines[len(lines)//2],lines[-1]))
            data=subprocess.check_output(['./test','1',mode],env=dict(os.environ,OMP_NUM_THREADS='1'),
                                         input=('\n'.join(rows)+'\n').encode())
            results.extend(map(float,data.split()))
        return results
    a=run(source,['-O3','-march=native','-mprefer-vector-width=512','-fno-math-errno','-fopenmp'])
    b=run(reference,['-O2','-fno-tree-vectorize'])
    assert len(a)==len(b)==105
    delta=max(abs(x-y) for x,y in zip(a,b))
    print('maximum discrepancy',delta)
    assert delta<1e-9
