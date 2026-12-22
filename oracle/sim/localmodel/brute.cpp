// Certified solver against enumeration of all rank lists (each a convex problem; with empty bins for the local model below rate 10. For the parabola set FULL=1, which forbids other empty bins).
// brute.exe <0 local | 1 linear | 2 parabola> <n or N> <T> <reps> <threads>
#include <omp.h>
#include "solver.h"
template<class M> void run(M m,int kind,double N,double T,int R,int th){
  long bad=0,worse=0,open=0,fail=0,done=0; double dmax=0;
  #pragma omp parallel for schedule(dynamic) num_threads(th)
  for(int rep=0;rep<R;rep++){ mt19937_64 g(4711+rep*7919ULL+kind); uniform_real_distribution<double> u(0,1); vector<double> x; int n=kind?int(N):poisson_distribution<int>(N*T)(g); bool em=kind==0&&N<10; if(n<1||n>(em?7:12))continue;
    for(int i=0;i<n;i++){ double a=u(g); if(kind==1)a=2*a/(.5+sqrt(.25+2*a)); if(kind==2){double p=-log(u(g))-log(u(g)),q=-log(u(g))-log(u(g));a=p/(p+q);} if(kind==0)a*=T; x.push_back(a);} sort(x.begin(),x.end());
    Solver<M> S(m,x); Result r=S.solve(); auto t=r.t; double ours=r.ok?S.polish(t,r.r):-1; double best=1e300,second=1e300; int cnt=0;
    auto tryit=[&](const vector<int>&k){ int K=k.size(),o=0; vector<double> t(K); // equal ranks in a row: an empty bin
        for(int i=1;i<K;i++)o+=k[i]>k[i-1];
        for(int i=1;i<K-1;i++){ int same=1,pos=1; for(int j=0;j<K;j++)if(j!=i&&k[j]==k[i]){same++;pos+=j<i;} double A=S.X[k[i]],B=S.X[k[i]+1]; t[i]=A+(B-A)*pos/(same+1); }
        t[0]=0;t[K-1]=m.end(); double z=S.polish(t,k); if(z<best){ if(o!=cnt)second=best; best=z;cnt=o; }else if(o!=cnt)second=min(second,z); };
      if(!em)for(int b=0;b<(1<<(n-1));b++){ vector<int> k{0}; for(int i=0;i<n-1;i++)if(b>>i&1)k.push_back(i+1); k.push_back(n); tryit(k); k.push_back(n); tryit(k); } // the solver always allows an empty last bin
      else { long P=1; for(int i=0;i<n-1;i++)P*=3; for(int e=0;e<4;e++)for(long b=0;b<P;b++){ vector<int> k{0}; if(e&1)k.push_back(0); long q=b; for(int i=0;i<n-1;i++,q/=3)for(int j=0;j<q%3;j++)k.push_back(i+1); if(e&2)k.push_back(n); k.push_back(n); tryit(k); } }
    #pragma omp critical
    { done++; if(!r.ok)fail++; else { if(ours<best-1e-9)worse++; dmax=max(dmax,ours-best); if(r.cmin!=r.cmax)open++; else if(r.cmin!=cnt&&second-best>1e-9){bad++; if(bad<4)printf("   rep %d n %d solver %d loss %.10g, enumeration %d loss %.10g\n",rep,n,r.cmin,ours,cnt,best);} } }
  }
  printf("kind %d N %g T %g: %ld samples, wrong count %ld, open %ld, failed %ld, solver below enumeration %ld, largest excess loss %.2g\n",kind,N,T,done,bad,open,fail,worse,dmax);
}
int main(int c,char**v){ int k=atoi(v[1]); double N=atof(v[2]),T=atof(v[3]); int R=atoi(v[4]),th=atoi(v[5]);
  if(k==0)run(Local{N,T},k,N,T,R,th); else if(k==1)run(Linear{N},k,N,T,R,th); else run(Parabola{N},k,N,T,R,th); }
