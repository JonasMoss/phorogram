#include <algorithm>
#include <cmath>
#include <cstdio>
#include <random>
#include <vector>
using namespace std;
// Brownian range on one unit interval given its displacement x.
// Invert the derivative (in upper barrier) of the two-barrier image sum.
struct Range { double lo,hi; };
Range sample(double z, mt19937_64 &gen){
 auto exp1=[&](){return -log(1-generate_canonical<double,53>(gen));};
 double x=abs(z),m=(x+sqrt(x*x+2*exp1()))/2;
 double target=exp(-exp1())*(2*m-x)*exp(-2*m*(m-x));
 double a=-9,b=0;
 for(int step=0;step<29;step++){
  double l=(a+b)/2,D=m-l,v=0;
  int K=1+int(5/D);
  for(int j=1;j<=K;j++) for(int k:{-j,j}){
    double u=k*D,w=u-l;
    v+=k*((2*w+x)*exp(-2*w*(w+x))-(2*u+x)*exp(-2*u*(u+x)));
  }
  if(v>target) a=l; else b=l;
 }
 return z<0 ? Range{-m,-a} : Range{a,m};
}
struct Cell {
 double low,high,step,pmin,fmin;
 int n;
 vector<double> p,f;
};
void solve(const vector<Range>& path,double end,double h,double spacing,int rep){
 int N=path.size();
 vector<Cell> c(N+2);
 for(int j=0;j<=N+1;j++){
  auto &r=c[j];
  auto bounds=j==0?Range{0,0}:j==N+1?Range{end,end}:path[j-1];
  r.low=bounds.lo;r.high=bounds.hi;
  int parts=int(ceil((r.high-r.low)/spacing));
  r.step=parts?(r.high-r.low)/parts:0;
  r.n=parts+1;
  r.p.resize(r.n);r.f.resize(r.n);
  if(!j) continue;
  r.pmin=r.fmin=1e30;
  double free_end=1e30;
  for(int k=0;k<r.n;k++){
   double y=r.low+r.step*k,P=1e30,F=1e30;
   for(int i=j-1;i>=0;i--){
    auto &s=c[i];
    double t=((j-i)-.5*((j==N+1)+(i==0)))*h;
    double a=t*t*t/12;
    if(a>max(P,F) && (j!=N+1 || a>free_end)) break;
    if(j==N+1) free_end=min(free_end,s.fmin+a);
    if(!i) F=min(F,a);
    double d=max({0.,y-s.high,s.low-y}),base=a+d*d/t;
    if(s.pmin+base>=P && (i==0 || s.fmin+base>=F)) continue;
    double inv=1/t;
    for(int l=0;l<s.n;l++){
      double u=y-(s.low+s.step*l),loss=a+u*u*inv;
      P=min(P,s.p[l]+loss); F=min(F,s.f[l]+loss);
    }
   }
   r.p[k]=P;r.f[k]=F;
   r.pmin=min(r.pmin,P);r.fmin=min(r.fmin,F);
  }
  if(j==N+1) printf("%d,%d,%.6g,%.12g,%.12g\n",rep,int(1/h),spacing,r.pmin/(N*h),free_end/(N*h));
 }
}
void check_ranges(){
 mt19937_64 rng(51714); normal_distribution<double> normal;
 double lo=0,hi=0,sq=0,inside=0;
 const int n=200000;
 for(int i=0;i<n;i++){
  double z=normal(rng); auto a=sample(z,rng);
  if(a.lo>min(0.,z)||a.hi<max(0.,z)) abort();
  lo+=a.lo; hi+=a.hi; sq+=pow(a.hi-a.lo,2);
  inside+=a.lo>=-1 && a.hi<=1;
 }
 printf("min %.6f max %.6f range2 %.6f stays_in_unit_band %.6f\n",lo/n,hi/n,sq/n,inside/n);
}
#ifndef BROWNIAN_NO_MAIN
int main(int argc,char**argv){
 int R=argc>1?atoi(argv[1]):128, M=128;
 if(R==0){check_ranges();return 0;}
 bool extended=argc>2;
 int T=extended?128:64;
 puts("rep,res,spacing,pinned,free");
 #pragma omp parallel for schedule(dynamic) num_threads(8)
 for(int rep=1;rep<=R;rep++){
  mt19937_64 rng((extended?721000:618281)+rep);normal_distribution<double> normal;
  vector<Range> w;
  double y=0,scale=1/sqrt(M);
  for(int i=0;i<T*M;i++){
   double z=normal(rng);auto r=sample(z,rng);
   w.push_back({y+r.lo*scale,y+r.hi*scale});y+=scale*z;
  }
  if(extended){solve(w,y,1./M,.01,rep);continue;}
  for(int k:{32,64,128}){
   vector<Range> path;
   for(int i=0;i<T*M;i+=M/k){
    Range r=w[i];
    for(int j=i+1;j<i+M/k;j++) r={min(r.lo,w[j].lo),max(r.hi,w[j].hi)};
    path.push_back(r);
   }
   solve(path,y,1./k,.02,rep);
   if(k==128) solve(path,y,1./k,.01,rep);
  }
 }
}
#endif
