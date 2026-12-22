// Certified optimum against ../countlaw/countlaw.cpp on the same samples.
//   compare.exe <linear|beta22> <n> <reps> <seed> <threads> [grid|only]
// grid: the samples of ../compact-fine.cpp (linear). only: certified fits without the old solver.
// lo..hi: certified range of the count. Both losses (times n) are minimized over the knots for the given
// ranks. S-m: jumps that cross the fitted curve minus occupied bins (mean-constant.md), zero at an optimum.
#define main countlaw_main
#define Solver OldSolver
#include "../countlaw/countlaw.cpp"
#undef main
#undef Solver
#include "solver.h"
int crossings(const vector<double>&x,const vector<double>&t,const vector<int>&r){
  int up=0; for(size_t i=1;i<t.size();i++){ int k=r[i]-r[i-1]; double H=k/(t[i]-t[i-1]);
    for(int j=0;j<k;j++){double z=j-H*(x[r[i-1]+j]-t[i-1]); up+=z<=1e-7&&z>=-1-1e-7;}} return up; }
template<class M> void run(M m,string name,int n,int R,unsigned long long seed,int th,string mode){
  Density f=make(name); printf("density,n,rep,lo,hi,s1,loss,gap,deficit,sec,old,olds1,oldloss,olddeficit,oldsec\n");
  #pragma omp parallel for schedule(dynamic) num_threads(th)
  for(int rep=1;rep<=R;rep++){
    mt19937_64 rng(mode=="grid"?98563174ULL+rep*1000003ULL+n:seed+rep*1000003ULL+n); vector<double> x(n);
    if(mode=="grid"){for(auto&u:x)u=generate_canonical<double,53>(rng);for(auto&u:x)u=2*u/(.5+sqrt(.25+2*u));} else for(auto&u:x)u=f.draw(rng);
    sort(x.begin(),x.end()); double t0=omp_get_wtime(); Solver<M> S(m,x); Result r=S.solve(); 
    if(!r.ok){Solver<M> S2(m,x);S2.limit=2*S.limit;S2.smooth=20;r=S2.solve();}
    double t1=omp_get_wtime(); int s1=0,o1=0,occ=0; for(size_t i=1;i<r.r.size();i++)s1+=r.r[i]-r.r[i-1]==1;
    for(size_t i=1;i<r.r.size();i++)occ+=r.r[i]>r.r[i-1];
    double ours=S.polish(r.t,r.r); int d=crossings(x,r.t,r.r)-occ;
    int old=0,od=0; double ol=0,t2=t1;
    if(mode!="only"){ OldSolver<Density> O(f,x,cutof(name)); Fit q=O.fit(); t2=omp_get_wtime(); old=q.occ; for(int k:q.size)o1+=k==1;
      vector<double> t;vector<int> k;if(q.knots[0].t>0){t={0};k={0};} // outer empty bins are implicit there
      for(auto&z:q.knots){t.push_back(z.t);k.push_back(z.k);} if(t.back()<1){t.push_back(1);k.push_back(n);} ol=S.polish(t,k); od=crossings(x,t,k)-old; }
    #pragma omp critical
    {printf("%s,%d,%d,%d,%d,%d,%.12g,%.2g,%d,%.3f,%d,%d,%.12g,%d,%.3f\n",name.c_str(),n,rep,r.ok?r.cmin:-1,r.cmax,s1,ours,r.gap,d,t1-t0,old,o1,ol,od,t2-t1);fflush(stdout);}
  }
}
int main(int c,char**v){ string d=v[1],mode=c>6?v[6]:""; int n=atoi(v[2]),R=atoi(v[3]),th=atoi(v[5]); auto seed=strtoull(v[4],0,10);
  if(d=="linear")run(Linear{double(n)},d,n,R,seed,th,mode); else run(Parabola{double(n)},d,n,R,seed,th,mode); }
