// Control variates with mean exactly 0, from the same paths as disc and cont (same R, T, seed):
// mean over all offsets of |projection of dW on constants (on linear, quadratic part)|^2/h - 1/h, for cells of width h.
// Usage: cv R T seed0 nseeds    Output: R T seed then 3 numbers for each h
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <random>
using namespace std;typedef vector<double> V;
int main(int c,char**v){double R=atof(v[1]),T=atof(v[2]),d=1/R;long N=lround(R*T);int s0=atoi(v[3]),ns=atoi(v[4]);
 for(int sd=s0;sd<s0+ns;sd++){mt19937_64 g(sd);normal_distribution<double>nd;V A0(N+1,0.),A1(N+1,0.),A2(N+1,0.);
  for(long i=0;i<N;i++){double m=(i+.5)*d,a=sqrt(d)*nd(g),b=sqrt(d*d*d/12)*nd(g),q=sqrt(pow(d,5)/180)*nd(g)+d*d/12*a;
   A0[i+1]=A0[i]+a;A1[i+1]=A1[i]+b+m*a;A2[i+1]=A2[i]+q+2*m*b+m*m*a;}
  printf("%g %g %d",R,T,sd);for(double h:{.5,1.,2.,3.5,6.}){long k=lround(h*R);double s[3]={0};
   for(long i=0;i+k<=N;i++){double t=(i+.5*k)*d,u=A0[i+k]-A0[i],r=A1[i+k]-A1[i],z=r-t*u,w=A2[i+k]-A2[i]-2*t*r+t*t*u-h*h/12*u;
    s[0]+=u*u/h;s[1]+=12*z*z/(h*h*h);s[2]+=180*w*w/pow(h,5);}
   for(double x:s)printf(" %.6f",(x/(N-k+1)-1)/h);}puts("");fflush(stdout);}}
