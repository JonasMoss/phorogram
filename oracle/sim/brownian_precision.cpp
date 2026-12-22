// Same discretization and Brownian sampler as brownian_range.cpp.
// Compile with g++ -Ofast -march=native -fopenmp -static.
#define BROWNIAN_NO_MAIN
#include "brownian_range.cpp"
#include <omp.h>
#include <chrono>
#include <cstdlib>
#include <utility>
using Clock=chrono::steady_clock;

struct Bound { double p=1e100,f=1e100; };
struct Step { double cube, inv; };
struct Edge { const Cell *s; double a,inv,lo; };
static constexpr int block=16;
static constexpr double pad=1e-9;

// Discard an entire predecessor time if even its smallest cost plus
// the minimum possible displacement cost cannot improve the current
// upper bound for ANY target height. The farthest two endpoints give
// a feasible upper bound from the best state at that time.
pair<double,double> optimized(const vector<Range>& path,double end,int M,double spacing){
 const int N=int(path.size()),last=N+1;
 const double h=1./M;
 vector<Step> step(2*last+1);
 for(int j=1;j<=2*last;j++){
   double t=.5*j*h;
   step[j]={t*t*t/12,1/t};
 }
 vector<Cell> c(last+1);
 vector<Bound> mins(last/block+1);
 vector<Edge> edges;
 double free_end=1e100;
 for(int j=0;j<=last;j++){
   Cell &r=c[j];
   Range range=j==0?Range{0,0}:j==last?Range{end,end}:path[j-1];
   r.low=range.lo; r.high=range.hi;
   int parts=int(ceil((r.high-r.low)/spacing));
   r.step=parts?(r.high-r.low)/parts:0;
   r.n=parts+1; r.p.resize(r.n); r.f.resize(r.n);
   if(!j) {r.pmin=r.fmin=mins[0].p=mins[0].f=0;continue;}
   edges.clear();
   Bound upper;
   const int jj=2*j-int(j==last);
   // The last free edge carries the cubic cost only, including a
   // direct jump from the initial endpoint.
   if(j==last) for(int i=j-1;i>=0;i--){
     double a=step[jj-2*i-int(i==0)].cube;
     if(a>free_end+pad)break;
     free_end=min(free_end,c[i].fmin+a);
   }
   for(int i=j-1;i>=0;){
     int start=i/block*block;
     const auto &b=mins[i/block];
     const double a0=step[jj-2*i].cube;
     if(a0>max(upper.p,upper.f)+pad)break;
     // Block 0 contains the starting endpoint at time 0 rather than
     // a midpoint. Its first edge is also special for the free cost.
     if(start && b.p+a0>upper.p+pad && b.f+a0>upper.f+pad){i=start-1;continue;}
     for(;i>=start;--i){
       auto &s=c[i];
       const auto &t=step[jj-2*i-int(i==0)];
       if(!i)upper.f=min(upper.f,t.cube);
       double d=max({0.,r.low-s.high,s.low-r.high});
       double lo=t.cube+d*d*t.inv;
       if(s.pmin+lo>upper.p+pad && s.fmin+lo>upper.f+pad)continue;
       double far=max(r.high-s.low,s.high-r.low);
       double hi=t.cube+far*far*t.inv;
       upper.p=min(upper.p,s.pmin+hi);
       upper.f=min(upper.f,s.fmin+hi);
       edges.push_back({&s,t.cube,t.inv,lo});
     }
   }
   edges.erase(remove_if(edges.begin(),edges.end(),[&](const Edge &e){
      return e.s->pmin+e.lo>upper.p+pad && e.s->fmin+e.lo>upper.f+pad;
   }),edges.end());
   r.pmin=r.fmin=1e100;
   for(int k=0;k<r.n;k++){
     const double y=r.low+r.step*k;
     double P=1e100,F=step[jj-1].cube;
     for(const auto &e:edges){
       const auto &s=*e.s;
       double d=max({0.,y-s.high,s.low-y});
       double lower=e.a+d*d*e.inv;
       if(s.pmin+lower>P+pad && s.fmin+lower>F+pad)continue;
       for(int l=0;l<s.n;l++){
         double u=y-(s.low+s.step*l),loss=e.a+u*u*e.inv;
         P=min(P,s.p[l]+loss); F=min(F,s.f[l]+loss);
       }
     }
     r.p[k]=P; r.f[k]=F; r.pmin=min(r.pmin,P); r.fmin=min(r.fmin,F);
   }
   auto &b=mins[j/block]; b.p=min(b.p,r.pmin); b.f=min(b.f,r.fmin);
 }
 return {c[last].pmin/(N*h),free_end/(N*h)};
}

// Arguments: first replicate, count, T, inverse time step, level spacing,
// workers and seed offset. Each path has a separate, reproducible seed.
int main(int argc,char **argv){
 if(argc!=8)return 2;
 int first=atoi(argv[1]),R=atoi(argv[2]),T=atoi(argv[3]),M=atoi(argv[4]);
 double spacing=atof(argv[5]);
 int threads=atoi(argv[6]),seed=atoi(argv[7]);
 if(first<1||R<1||T<1||M<1||!isfinite(spacing)||spacing<=0||threads<1||seed<1)return 2;
 const auto start=Clock::now();
 puts("rep,res,spacing,pinned,free");
 fflush(stdout);
 int done=0;
 #pragma omp parallel for schedule(dynamic,1) num_threads(threads)
 for(int rep=first;rep<first+R;++rep){
   mt19937_64 rng(seed+rep);normal_distribution<double> normal;
   vector<Range> w; w.reserve(T*M);
   double y=0,scale=1/sqrt(M);
   for(int i=0;i<T*M;i++){
     double z=normal(rng);auto r=sample(z,rng);
     w.push_back({y+r.lo*scale,y+r.hi*scale});y+=scale*z;
   }
   auto v=optimized(w,y,M,spacing);
   #pragma omp critical
   {
     printf("%d,%d,%.6g,%.12g,%.12g\n",rep,M,spacing,v.first,v.second);
     fflush(stdout);
     ++done;
     if(done%threads==0 || done==R){
       double elapsed=chrono::duration<double>(Clock::now()-start).count();
       fprintf(stderr,"%d/%d in %.2fs\n",done,R,elapsed);fflush(stderr);
     }
   }
 }
}
