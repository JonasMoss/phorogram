// Does the local law forget the state? (notes/wip/no-jump.md) Limit problem of ratio-one.md, price 0, free end.
// Same environment, two states at l=0: start at the point z=0, or start at any height for free.
// Prints the mean number of knots per unit of l in 0-1,1-2,2-4,... from the start, for both, and the mean paired difference.
// usage: forget L A reps seed cap      points in |z|<=A L^1.5, jumps cut at L^2/4, pruning as in state.cpp
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <random>
using namespace std;
int main(int c,char**v){ double L=atof(v[1]),A=atof(v[2]); int reps=atoi(v[3]); long seed=atol(v[4]); double cap=atof(v[5]),W=A*pow(L,1.5);
  int K=(int)round(log2(L))+1; vector<double> S(6*K); int R=0;
  for(int rep=0;rep<reps;rep++){ mt19937_64 g(seed+rep); exponential_distribution<double> E(2*W); normal_distribution<double> N; uniform_real_distribution<double> U(-W,W);
    auto inc=[&](double h){ double t; do{double m=N(g); t=h*h/m/m;}while(t>L*L/4); return t; };
    vector<double> z={0},d={0},l={0}; double x=0,tail; while(1){ double h=E(g); if(x+h>L){tail=inc(L-x);break;} x+=h; l.push_back(x);z.push_back(U(g));d.push_back(inc(h)); }
    int n=z.size(); vector<int> cnt[2]; bool ok=true;
    for(int s=0;s<2;s++){ vector<double> F(n,1e18); vector<int> p(n,0); F[0]=0;
      if(s){ double T=0,ex=0; for(int j=1;j<n;j++){ ex+=3*d[j]*T*(T+d[j]); T+=d[j]; F[j]=ex/12; } }
      for(int j=1;j<n;j++){ double T=0,ex=0,dm=0; for(int i=j-1;i>=0;i--){ double a=d[i+1]; ex+=3*a*T*(T+a); T+=a; dm=max(dm,a); double C=cap*(1+sqrt(dm)); if(ex/12>C)break;
          if(s&&i==0)break; double h=z[j]-z[i],q=F[i]+ex/12+h*h/T; if(q<F[j]){F[j]=q;p[j]=i;} } }
      double T=tail,ex=0,b=1e18; int e=0; for(int i=n-1;i>0;i--){ if(F[i]+ex/12<b){b=F[i]+ex/12;e=i;} double a=d[i]; ex+=3*a*T*(T+a); T+=a; }
      if(b>1e17)ok=false; cnt[s].assign(K,0); for(int j=e;j>0;j=p[j]){ int k=l[j]<1?0:1+(int)floor(log2(l[j])); if(k<K)cnt[s][k]++; } }
    if(!ok)continue; R++; for(int k=0;k<K;k++){ double u=k?pow(2,k-1):1; double a=cnt[0][k]/u,b=cnt[1][k]/u,D=a-b; double q[6]={a,a*a,b,b*b,D,D*D}; for(int m=0;m<6;m++)S[6*k+m]+=q[m]; } }
  printf("L=%g samples %d of %d\n",L,R,reps); for(int k=0;k<K;k++){ double*q=&S[6*k]; auto se=[&](int m){ return sqrt((q[m+1]/R-q[m]*q[m]/R/R)/R); };
    printf("l in %g-%g: point %.3f (%.3f) free %.3f (%.3f) difference %.4f (%.4f)\n",k?pow(2,k-1):0.,pow(2,k),q[0]/R,se(0),q[2]/R,se(2),q[4]/R,se(4)); } }
