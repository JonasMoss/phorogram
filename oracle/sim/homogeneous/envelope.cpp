// A pair of finite-block comparisons. No deterministic integration certificate.
#include <algorithm>
#include <array>
#include <cmath>
#include <iostream>
#include <iomanip>
#include <random>
#include <vector>
using namespace std;
#ifndef RATE
#define RATE 16
#endif
#ifndef REPS
#define REPS 96
#endif
constexpr int rate=RATE,T=128,K=12,n=T*rate;
constexpr double h=1./rate;
constexpr array<double,6> prices{0,.5,1,2,4,6};
constexpr array<double,11> slopes{.75,1,1.25,1.5,1.75,2,2.25,2.5,2.75,3,3.5};
constexpr int np=prices.size();
using Row=array<double,np>;
struct Grid {
  vector<double> low,x,w,area;
  Grid(unsigned seed):low(n+1),x(n+1),w(n+2),area(n+1) {
    mt19937_64 gen(seed);
    uniform_real_distribution<double> unif;
    auto rayleigh=[&](){return sqrt(-2*log(1-unif(gen)));};
    for(int j=0;j<=n;j++){
      double u=pow(sin(acos(-1.)*.5*unif(gen)),2);
      low[j]=w[j]-sqrt(u*h)*rayleigh();
      w[j+1]=low[j]+sqrt((1-u)*h)*rayleigh();
      x[j]=(j+u)*h;
      if(j<n)area[j+1]=area[j]+(w[j]+w[j+1])*h;
    }
  }
};
Row run(const Grid &g,double t){
  vector<Row> f(n+2),d(n+1);
  // Lower fit uses actual minimum locations plus fixed endpoints.
  // Tilted upper uses lattice locations and permits free end gaps up to K.
  for(auto &a:f)a.fill(-INFINITY);
  f[0].fill(0);
  for(int j=1;j<=n+1;++j){
    double end=(j==n+1?T:g.x[j-1]),v=(j==n+1?g.w[n]:g.low[j-1]);
    for(int i=max(0,j-7*rate-2);i<j;i++){
      double l=end-(i==0?0:g.x[i-1]);
      if(l<1)break;
      if(l>7)continue;
      double u=(i==0?0:g.low[i-1]);
      double score=(v-u)*(v-u)/l-t*t*l*l*l/12-t*l*(u+v);
      for(int p=0;p<np;p++)f[j][p]=max(f[j][p],f[i][p]+score-prices[p]);
    }
  }
  Row best;best.fill(-INFINITY);
  for(int j=0;j<=n;j++){
    if(j>K*rate)d[j].fill(-INFINITY);
    for(int i=max(0,j-K*rate);i<=j-rate;++i){
      double l=(j-i)*h;
      double score=t*(g.area[j]-g.area[i]-l*(g.low[i]+g.low[j]))-t*t*l*l*l/6;
      double factor=T/(T-l+h);
      for(int p=0;p<np;p++)d[j][p]=max(d[j][p],d[i][p]+(score-prices[p])*factor);
    }
    if(j>=n-K*rate)for(int p=0;p<np;p++)best[p]=max(best[p],d[j][p]);
  }
  Row out;
  for(int p=0;p<np;p++)out[p]=((f[n+1][p]+t*g.area[n]-best[p])/T-t*t*h*h/6)/pow(t,2./3);
  return out;
}
int main(){
  vector<array<Row,slopes.size()>> results(REPS);
  #pragma omp parallel for
  for(int r=0;r<REPS;r++){
    Grid g(169711+r);
    for(size_t k=0;k<slopes.size();k++)results[r][k]=run(g,slopes[k]);
  }
  cout<<setprecision(10)<<"rate,reps,theta,delta,price,estimated_bound_before_tail,se\n";
  for(size_t k=0;k<slopes.size();k++)for(int p=0;p<np;p++){
    double sum=0,sq=0;
    for(auto &r:results){double v=r[k][p];sum+=v;sq+=v*v;}
    cout<<rate<<','<<REPS<<','<<slopes[k]<<','<<pow(slopes[k],2./3)<<','<<prices[p]<<','<<sum/REPS<<','<<sqrt((sq-sum*sum/REPS)/REPS/(REPS-1))<<'\n';
  }
}
