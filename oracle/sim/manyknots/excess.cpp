// E(L_G - L_2G) for the exact best histogram on nested uniform grids.
// Linear densities: dens 0: f = 1/2 + x, dens 1: f = 2x (a zero at 0).
// loss of a partition = sum of beta^2 w^3/12 + (F_n - F)(bin)^2 / w.
// usage: excess dens T levels reps seed   (n = T^3, grids G = T 2^j, j = 0..levels)
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <random>
#include <algorithm>
using namespace std;
int main(int c,char**v){
  int dens=atoi(v[1]); long T=atol(v[2]); int J=atoi(v[3]); int reps=atoi(v[4]); mt19937_64 rng(atol(v[5]));
  long n=T*T*T; double b=dens?2.0:1.0; uniform_real_distribution<double>U(0,1);
  vector<double> m(J),s(J); double maxbin=0; vector<double> L(J+1);
  for(int r=0;r<reps;r++){
    vector<double>x(n); for(auto&z:x){double u=U(rng); z=dens?sqrt(u):(-0.5+sqrt(0.25+2*u));}
    sort(x.begin(),x.end());
    for(int j=0;j<=J;j++){
      long G=T<<j; vector<double>E(G+1); long k=0;
      for(long i=0;i<=G;i++){double t=(double)i/G; while(k<n&&x[k]<=t)k++; if(i==G)k=n; E[i]=(double)k/n-(dens?t*t:0.5*t+0.5*t*t);}
      long W=9L<<j; vector<double>V(G+1,1e300),A(W+1),B(W+1); vector<int>P(G+1);
      for(long w=1;w<=W;w++){double h=(double)w/G;A[w]=b*b*h*h*h/12;B[w]=1/h;}
      V[0]=0;
      for(long i=1;i<=G;i++){double best=1e300;long lo=max(0L,i-W);double e=E[i];
        for(long l=lo;l<i;l++){double d=e-E[l];double q=V[l]+A[i-l]+d*d*B[i-l]; best=q<best?q:best;}
        V[i]=best;}
      L[j]=V[G];
    }
    for(int j=0;j<J;j++){double d=L[j]-L[j+1];m[j]+=d;s[j]+=d*d;}
  }
  for(int j=0;j<J;j++){double a=m[j]/reps,sd=sqrt(max(0.0,s[j]/reps-a*a)/reps);double G=(double)(T<<j),sc=sqrt(n*G);
    printf("%d,%ld,%d,%.0f,%.5g,%.5g,%.4f,%.4f,%.4f\n",dens,n,1<<j,G,a,sd,a*sc,sd*sc,a*G);}
}
