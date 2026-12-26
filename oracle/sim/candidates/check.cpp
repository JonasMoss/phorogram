// Trees with M fresh uniform candidate cuts per node on a Brownian path.
// Cost per length: greedy (all M), optimal and blind (M=1). Path values are drawn when first needed.
// g++ -O2 -std=c++17 check.cpp -o check && ./check M length replicates seed
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <map>
#include <random>
#include <vector>
#include <algorithm>
using namespace std;
mt19937_64 rng; normal_distribution<double> N; uniform_real_distribution<double> U;
map<double,double> W;
double at(double x){
  auto r=W.lower_bound(x); if(r->first==x) return r->second;
  auto l=prev(r); double a=l->first,b=r->first,t=(x-a)/(b-a);
  double w=l->second*(1-t)+r->second*t+sqrt((x-a)*(b-x)/(b-a))*N(rng);
  W.emplace_hint(r,x,w); return w; }
double cost(double a,double b){ double l=b-a,d=at(b)-at(a); return l*l*l/12+d*d/l; }
double greedy(double a,double b,int M,long&bins){
  double l=b-a,w=at(b)-at(a),best=0,cut=0;
  for(int j=0;j<M;j++){ double x=a+l*U(rng),p=(x-a)/l,q=1-p,r=at(x)-at(a)-p*w,
      g=l*l*l*p*q/4-r*r/(l*p*q); if(g>best){best=g;cut=x;} }
  if(best<=0){ bins++; return cost(a,b); }
  return greedy(a,cut,M,bins)+greedy(cut,b,M,bins); }
// M=1. Nodes shorter than 0.02 are not cut; a cut there gains at most l^3/16.
double one(double a,double b){ double l=b-a,c=cost(a,b); if(l<.02) return c;
  double x=a+l*U(rng); return min(c,one(a,x)+one(x,b)); }
double blind(double l){ double c=l*l*l/12+1; if(l<1) return c;
  double x=l*U(rng); return min(c,blind(x)+blind(l-x)); }
int main(int c,char**v){
  int M=atoi(v[1]); double L=atof(v[2]); int R=atoi(v[3]); rng.seed(atoi(v[4]));
  double s[3]={},t[3]={}; long bins=0;
  for(int i=0;i<R;i++){ double y[3]={};
    W.clear(); W[0]=0; W[L]=sqrt(L)*N(rng); y[0]=greedy(0,L,M,bins)/L;
    if(M==1){ W.clear(); W[0]=0; W[L]=sqrt(L)*N(rng); y[1]=one(0,L)/L; y[2]=blind(L)/L; }
    for(int k=0;k<3;k++){ s[k]+=y[k]; t[k]+=y[k]*y[k]; } }
  printf("%d,%.4f",M,L);
  for(int k=0;k<3;k++) if(k==0||M==1){ double m=s[k]/R; printf(",%.4f,%.4f",m,sqrt((t[k]/R-m*m)/R)); } else printf(",,");
  printf(",%.3f\n",bins/(R*L)); }
