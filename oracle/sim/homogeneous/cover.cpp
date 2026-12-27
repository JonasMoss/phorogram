// Finite-block reduction in (t, price/t) coordinates. Estimates expectations only.
// Compile with -O3 -fopenmp -std=c++17. See homogeneous-gap.md.
#include <algorithm>
#include <array>
#include <cmath>
#include <iomanip>
#include <iostream>
#include <random>
#include <vector>
using namespace std;
#ifndef RATE
#define RATE 64
#endif
#ifndef REPS
#define REPS 128
#endif
#ifndef SEED
#define SEED 173815
#endif
constexpr int rate=RATE,T=128,K=14,n=T*rate;
constexpr double h=1./rate;
#ifdef FOCUS
constexpr array<double,6> prices{0,.2,.4,.6,.8,1};
constexpr array<double,7> slopes{1.6,1.75,1.9,2.05,2.2,2.35,2.5};
constexpr int first=1;
#else
constexpr array<double,15> prices{0,.25,.5,.75,1,1.5,2,3,4,6,9,13,19,28,40};
constexpr array<double,17> slopes{1,1.2,1.4,1.6,1.75,1.9,2.05,2.2,2.35,2.5,2.7,3,3.4,3.85,4.4,5,5.65};
constexpr int first=0;
#endif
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
struct Val {double diff,dt,ds;};
using Values=array<Val,np>;
Values run(const Grid &g,double t,bool loose){
  vector<Row> f(n+2),d(n+1);
  vector<array<int,np>> pred(n+2);
  Row s,shift;
  for(int p=0;p<np;p++){
    s[p]=prices[p]/t;
    shift[p]=pow(prices[p]*t,2./3.)/t;
  }
  for(auto &a:f)a.fill(-INFINITY);
  f[0].fill(0);
  for(int j=1;j<=n+1;++j){
    double end=(j==n+1?T:g.x[j-1]),v=(j==n+1?g.w[n]:g.low[j-1]);
    for(int i=max(0,j-10*rate-2);i<j;i++){
      double l=end-(i==0?0:g.x[i-1]);
      if(l<1)break;
      if(l>10)continue;
      double u=(i==0?0:g.low[i-1]);
      double score=(v-u)*(v-u)/(t*l)-t*l*l*l/12-l*(u+v);
      for(int p=0;p<np;p++){
        double trial=f[i][p]+score-s[p];
        if(trial>f[j][p]){f[j][p]=trial;pred[j][p]=i;}
      }
    }
  }
  Row best;best.fill(-INFINITY);
  for(int j=0;j<=n;j++){
    if(j>K*rate)d[j].fill(-INFINITY);
    for(int i=max(0,j-K*rate);i<=j-(loose?1:rate);++i){
      double l=(j-i)*h;
      double score=(g.area[j]-g.area[i]-l*(g.low[i]+g.low[j]))-t*l*l*l/6;
      double factor=T/(T-l+h);
      for(int p=0;p<np;p++)d[j][p]=max(d[j][p],d[i][p]+(score-s[p]+shift[p]*l)*factor);
    }
    if(j>=n-K*rate)for(int p=0;p<np;p++)best[p]=max(best[p],d[j][p]);
  }
  Values out;
  for(int p=0;p<np;p++){
    double dt=0,ds=0;
    for(int j=n+1;j;){
      int i=pred[j][p];
      double l=(j==n+1?T:g.x[j-1])-(i==0?0:g.x[i-1]);
      double dw=(j==n+1?g.w[n]:g.low[j-1])-(i==0?0:g.low[i-1]);
      dt-=dw*dw/(t*t*l)+l*l*l/12;
      ds-=1;
      j=i;
    }
    out[p]={(f[n+1][p]+g.area[n]-best[p])/T+shift[p]-t*h*h/6,dt/T,ds/T};
  }
  return out;
}
#ifndef HOMOGENEOUS_LIBRARY
int main(){
  vector<array<Values,slopes.size()+1>> results(REPS);
  #pragma omp parallel for
  for(int r=0;r<REPS;r++){
    Grid g(SEED+r);
    for(size_t k=first;k<=slopes.size();k++)results[r][k]=run(g,k?slopes[k-1]:1,k==0);
  }
  cout<<setprecision(12)<<"loose,t,price,rep,gap,dt,ds\n";
  for(size_t k=first;k<=slopes.size();k++)for(int p=0;p<np;p++)for(int r=0;r<REPS;r++){
    auto x=results[r][k][p];
    cout<<(k==0)<<','<<(k?slopes[k-1]:1)<<','<<prices[p]<<','<<r<<','<<x.diff<<','<<x.dt<<','<<x.ds<<'\n';
  }
}
#endif
