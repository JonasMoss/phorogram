// Long windows of the local model. Usage: local.exe <N> <T> <reps> <seed> <threads> <out prefix> [first rep]
// Windows with the same T, seed and rep are coupled across N: counts in dyadic intervals are quantiles
// of the same uniform variables, so all rates follow one Brownian path as closely as possible.
// <out>_cells.csv : one row per window, occupied bins by position of the left knot (cells of length 1/2),
//                   then the same for bins with one observation. lo..hi is the certified range of the count.
// <out>_x.csv     : time spent by X=(points-fitted count)/sqrt(N) in cells of width 0.01, away from the ends,
//                   and the size histogram there (margin 4).
#include "solver.h"
#include <omp.h>
#include <string>
struct Path {
  unsigned long long key; double T; vector<double> x;
  double u(unsigned long long node) const { unsigned long long z=key+node*0x9E3779B97F4A7C15ULL; // splitmix64, twice
    for(int i=0;i<2;i++){z+=0x9E3779B97F4A7C15ULL;z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL;z=(z^(z>>27))*0x94D049BB133111EBULL;z^=z>>31;}
    return ((z>>11)+.5)/9007199254740992.; }
  static int binom(int n,double u){ // quantile of Bin(n,1/2)
    int k=max(0,int(n/2.-4.75*sqrt(double(n)))-2); double p=exp(lgamma(n+1.)-lgamma(k+1.)-lgamma(n-k+1.)-n*log(2.)),c=p;
    while(c<u&&k<n){p*=double(n-k)/(k+1);k++;c+=p;} return k; }
  static int poisson(double m,double u){ int k=max(0,int(m-9.5*sqrt(m))-2); double p=exp(k*log(m)-m-lgamma(k+1.)),c=p;
    while(c<u&&k<m+12*sqrt(m)+40){k++;p*=m/k;c+=p;} return k; }
  void split(double a,double b,int n,unsigned long long node,int depth){
    if(!n)return; if(n==1||depth>44){for(int i=0;i<n;i++)x.push_back(a+(b-a)*u(node^((i+1ULL)<<52)));return;}
    int k=binom(n,u(node)); double c=.5*(a+b); split(a,c,k,2*node,depth+1); split(c,b,n-k,2*node+1,depth+1); }
  Path(unsigned long long seed,int rep,double N,double T):T(T){ key=seed*1000003ULL+rep; key=(unsigned long long)(u(77)*9e18); split(0,T,poisson(N*T,u(1ULL<<50)),1,0); sort(x.begin(),x.end()); }
};
int main(int c,char**v){
  double N=atof(v[1]),T=atof(v[2]); int R=atoi(v[3]); unsigned long long seed=strtoull(v[4],0,10); int th=atoi(v[5]); string out=v[6]; int first=c>7?atoi(v[7]):1;
  double margin=4; int nc=int(2*T); const int nx=600,ns=1001; vector<double> hx(nx,0),hs(ns,0),sq(6,0); double time=0; long def=0;
  FILE*f=fopen((out+"_cells.csv").c_str(),"w"); fprintf(f,"rep,n,lo,hi,loss,gap,knots,pinned,empty,deficit,sec");
  for(int k=0;k<2;k++)for(int i=0;i<nc;i++)fprintf(f,",%s%d",k?"s":"c",i); fprintf(f,"\n");
  double t00=omp_get_wtime();
  #pragma omp parallel for schedule(dynamic) num_threads(th)
  for(int rep=first;rep<first+R;rep++){
    vector<double> x=Path(seed,rep,N,T).x;
    double t0=omp_get_wtime(); Solver<Local> S({N,T},x); S.limit=getenv("LIMIT")?atol(getenv("LIMIT")):6000000; Result r=S.solve(getenv("V"));
    if(!r.ok){vector<Edge>().swap(S.E);Solver<Local> S2({N,T},x);S2.limit=2*S.limit;S2.smooth=20;r=S2.solve();} // rare: too many edges, try other prices
    double t1=omp_get_wtime();
    vector<int> cn(nc,0),s1(nc,0); vector<double> px(nx,0),ps(ns,0); int up=0,emp=0; double r2=sqrt(N);
    for(size_t i=1;i<r.t.size();i++){
      int k=r.r[i]-r.r[i-1]; double a=r.t[i-1],b=r.t[i],H=k/(b-a); int cell=min(nc-1,int(a*2)); if(k){cn[cell]++;s1[cell]+=k==1;}else emp++;
      if(k&&a>=margin&&a<T-margin)ps[min(k,ns-1)]++;
      double y=0,t=a; // y = X sqrt(N) after the last event
      for(int j=0;j<=k;j++){ double tn=j<k?x[r.r[i-1]+j]:b, z=y-H*(tn-t);
        if(j<k&&z<=1e-9&&z>=-1-1e-9)up++;
        double lo=max(t,margin),hi=min(tn,T-margin);
        if(hi>lo){ double u=(y-H*(lo-t))/r2,w=(y-H*(hi-t))/r2; // decreasing from u to w
          int iu=int(floor(u*100))+nx/2,iw=int(floor(w*100))+nx/2;
          if(iu==iw||u-w<1e-14){if(iu>=0&&iu<nx)px[iu]+=hi-lo;}
          else for(int m=max(0,iw);m<=min(nx-1,iu);m++){double A=max(w,(m-nx/2)/100.),B=min(u,(m+1-nx/2)/100.);if(B>A)px[m]+=(hi-lo)*(B-A)/(u-w);} }
        y=z+1;t=tn; }
    }
    int occ=0;for(int z:cn)occ+=z;
    #pragma omp critical
    { fprintf(f,"%d,%zu,%d,%d,%.9g,%.2g,%zu,%d,%d,%d,%.3f",rep,x.size(),r.ok?r.cmin:-1,r.cmax,r.ub,r.gap,r.t.size(),int(count(r.pin.begin(),r.pin.end(),1)),emp,up-occ,t1-t0);
      for(int z:cn)fprintf(f,",%d",z); for(int z:s1)fprintf(f,",%d",z); fprintf(f,"\n"); fflush(f);
      if(r.ok){ time+=T-2*margin; def+=up-occ; for(int i=0;i<nx;i++)hx[i]+=px[i]; for(int i=0;i<ns;i++)hs[i]+=ps[i]; } }
  }
  fclose(f); f=fopen((out+"_x.csv").c_str(),"w"); fprintf(f,"kind,index,value\ntime,0,%.10g\n",time);
  for(int i=0;i<nx;i++)fprintf(f,"x,%d,%.8g\n",i-nx/2,hx[i]); for(int i=1;i<ns;i++)if(hs[i])fprintf(f,"size,%d,%.0f\n",i,hs[i]); fclose(f);
  fprintf(stderr,"N %g T %g reps %d: %.1f s, sum of S-m %ld\n",N,T,R,omp_get_wtime()-t00,def);
}
