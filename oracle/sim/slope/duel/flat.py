"""Bounds c n^{-1/3} on the bins, and the guard of the theorem, on densities with flat stretches.
Changes string_slope.cpp, compiles it in a new folder, runs it and prints flat.txt.
Usage: python3 flat.py [folder]. Needs g++. About 20 seconds on four cores."""
import csv,os,subprocess,sys,tempfile
from concurrent.futures import ThreadPoolExecutor
s=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'string_slope.cpp')).read()
def r(a,b):
    global s
    assert s.count(a)==1,(s.count(a),a); s=s.replace(a,b)
r('if(dn=="linear")return 2*x;','''if(dn=="linear")return 2*x;if(dn=="uniform")return 1;
  auto ramp=[&](double a,double b){return x<a?0.:x>b?1.:(x-a)/(b-a);};
  if(dn=="steps")return .4+1.2*ramp(.3,.4)-.8*ramp(.7,.8);if(dn=="plateau")return 1+2*ramp(.8,1);
  if(dn=="bump")return 1+2*exp(-.5*pow((x-.5)/.04,2));if(dn=="gentle")return 1+.1*(x-.5);''')
r('put("oracle",fit(N,F));','cap=1;put("oracle",fit(N,F));for(double c:{1.,2.,4.,12.}){cap=min(1.,c/T);put("oracle c="+to_string((int)c),fit(N,F));}')
r('for(int data:{0,1})for(int z:{0,1,2})put(string(data?"data":"string")+"+"+to_string(z)+tag,fit(N,a.P(kk,data,z)));continue;',
'''V P=a.P(kk,1,1);int m=sqrt((double)floor(T+1e-9));V c(m+1,0.),Q(G+1),sl(G);
    for(int j=1;j<=m;j++){for(int i=0;i<G;i++)c[j]+=k[i]*sqrt(2.)*cos(M_PI*j*(i+.5)*d);c[j]/=n;}
    double D=0;for(int i=0;i<=G;i++){double x=i*d,y=x;for(int j=1;j<=m;j++)y+=c[j]*sqrt(2.)*sin(M_PI*j*x)/(M_PI*j);Q[i]=y;}
    for(int i=0;i+2<=G;i++){double u=(P[i+2]-2*P[i+1]+P[i]-Q[i+2]+2*Q[i+1]-Q[i])/(d*d);D+=u*u*d;}
    out<<dn<<","<<n<<","<<q<<",dist,"<<D<<",0\\n";
    for(double c:{1.,2.,4.,12.,1000.}){cap=min(1.,c/T);put("string c="+to_string((int)c),fit(N,P));put("guarded c="+to_string((int)c),fit(N,D<=1?P:Q));}
    continue;''')
r('for(double rad:{1.,.5})','for(double rad:{.5})')
r('put("cosine pilot"','cap=1;put("cosine pilot"')
r('put("string"+tag,a.e);','')
W=sys.argv[1] if len(sys.argv)>1 else tempfile.mkdtemp()
os.makedirs(W+"/dat",exist_ok=True);os.chdir(W)
open("flat.cpp","w").write(s)
subprocess.run("g++ -O3 -march=native -o flat flat.cpp".split(),check=True)
DS="uniform gentle steps plateau bump linear laplace wave kinks bimodal".split()
with ThreadPoolExecutor(os.cpu_count()) as ex:
  list(ex.map(lambda a:subprocess.run(["./flat",*a.split(),"dat","11"],check=True),
    [d+z for z in(" 10000 2048 60"," 1000 1024 200") for d in DS]))
names=["oracle"]+["oracle c=%d"%c for c in(1,2,4,12)]+["cosine pilot"]+["string c=%d"%c for c in(1,2,4,12,1000)]+["guarded c=%d"%c for c in(1,2,4,12,1000)]
for n in(1000,10000):
  R={}
  for d in DS:
    for r in csv.reader(open(f"dat/{d}_{n}.csv")): R.setdefault((r[3],d),[]).append(float(r[4]))
  m=lambda v:sum(v)/len(v)
  print(n,"n^(2/3) mean loss; samples",[len(R["oracle",d]) for d in DS]); print(" "*16,*["%8s"%d for d in DS])
  for nm in names: print("%-16s"%nm,*["%8.3f"%m(R[nm,d]) for d in DS])
  print("%-16s"%"guard active",*["%8.2f"%m([x>1 for x in R["dist",d]]) for d in DS])
  print("%-16s"%"se of c=2 - c=12",*["%8.3f"%((lambda z:(sum((a-m(z))**2 for a in z))**.5/len(z))([a-b for a,b in zip(R["string c=2",d],R["string c=12",d])])) for d in DS])
