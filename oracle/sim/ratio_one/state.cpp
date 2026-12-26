// Checks for notes/wip/no-jump.md, in the limit problem of ratio-one.md (price 0, start at z=0, free end).
// (a) Near ties at the middle l0=L/2: with V(w) the least cost of a chain whose polygon has height in cell w
//     (length s^{1.5}) at time tau(l0), the number of cells with V(w)<=min V+u*s, for u=.25,.5,1,2,4.
// (b) Resampling: H'-H when the heights of all points with |l-l0|<s/2 are drawn again, the clock kept, and the largest jump of tau in the window.
// usage: state L A reps seed cap      points in |z|<=A L^1.5, jumps cut at L^2/4, pruning as in limit.cpp
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <set>
#include <map>
#include <random>
using namespace std;
int n; vector<double> z,d; double tail; double cap; // d[j]=tau(l_j)-tau(l_{j-1}), point 0 is the start; tail = time after the last point
typedef vector<double> V;
// d[] holds sums of jumps between points; a sum is treated as one jump, as in limit.cpp
template<class F> void back(int j,F f){ double T=0,ex=0,dm=0; for(int i=j-1;i>=0;i--){ double a=d[i+1]; ex+=3*a*T*(T+a); T+=a; dm=max(dm,a);
  double C=cap*(1+sqrt(dm)); if(ex/12>C)break; double h=z[j]-z[i],c=ex/12+h*h/T; if(c<=C)f(i,c,T);} }
double forward(V&F){ F.assign(n,1e18);F[0]=0; for(int j=1;j<n;j++) back(j,[&](int i,double c,double){ if(F[i]+c<F[j])F[j]=F[i]+c; });
  double T=tail,ex=0,b=1e18; for(int i=n-1;i>=0;i--){ b=min(b,F[i]+ex/12); double a=d[i]; ex+=3*a*T*(T+a); T+=a; if(ex/12>cap*100*(1+sqrt(T)))break; } return b; }
void backward(V&G){ G.assign(n,1e18); double T=tail,ex=0; for(int i=n-1;i>=0;i--){ G[i]=ex/12; double a=d[i]; ex+=3*a*T*(T+a); T+=a; if(ex/12>cap*100*(1+sqrt(T)))break; }
  for(int j=n-1;j>0;j--) back(j,[&](int i,double c,double){ if(G[j]+c<G[i])G[i]=G[j]+c; }); }
int main(int c,char**v){ double L=atof(v[1]),A=atof(v[2]); int reps=atoi(v[3]); long seed=atol(v[4]); cap=atof(v[5]); double W=A*pow(L,1.5);
  for(int rep=0;rep<reps;rep++){ mt19937_64 g(seed+rep); exponential_distribution<double> E(2*W); normal_distribution<double> N; uniform_real_distribution<double> U(-W,W);
    z={0};d={0}; V l={0}; double x=0; auto inc=[&](double h){ double t; do{double m=N(g); t=h*h/m/m;}while(t>L*L/4); return t; };
    while(1){ double h=E(g); if(x+h>L){tail=inc(L-x);break;} x+=h; l.push_back(x);z.push_back(U(g));d.push_back(inc(h)); } n=z.size();
    V F,G; double H=forward(F); if(H>1e17){printf("fail\n");continue;} backward(G); int m=0; while(l[m+1]<L/2)m++;
    vector<pair<double,double>> P; // (crossing height at tau(l_m)+, cost)
    { double T0=0,e0=0; for(int j=m+1;j<n;j++){ double a=d[j]; e0+=3*a*T0*(T0+a);T0+=a; if(e0/12>cap*(1+sqrt(T0)))break; double tj=T0;
        back(j,[&](int i,double k,double T){ if(i<=m){ double h=z[j]+(z[i]-z[j])*tj/T; double q=F[i]+k+G[j]; if(q<H+4*L) P.push_back({h,q}); } }); } }
    printf("H %.3f",H); for(double s=2;s<=L/4;s*=2){ map<long,double> best; for(auto&p:P){ long w=lround(floor(p.first/pow(s,1.5))); auto it=best.find(w); if(it==best.end()||p.second<it->second)best[w]=p.second; }
      printf(" s%g",s); for(double u:{.25,.5,1.,2.,4.}){int k=0; for(auto&b:best)k+=b.second<=H+u*s; printf(" %d",k);} }
    V z0=z; for(double s=2;s<=L/4;s*=2){ z=z0; double J=0; for(int i=1;i<n;i++)if(fabs(l[i]-L/2)<s/2){z[i]=U(g);J=max(J,d[i]);} V F2; double D=forward(F2)-H; printf(" r%g %.4f %.3f",s,D,J); z=z0; }
    printf("\n"); fflush(stdout); } }
