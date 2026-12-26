// Test of the forced-knot lemma: random paths that satisfy (E1)-(E4), exact optimal partition, is 0 a knot?
// Also with a perturbed cost (tilt e' = eta*sin): and a control path without the dip.
#include <cstdio>
#include <cmath>
#include <vector>
#include <random>
#include <cstdlib>
using namespace std;
int main(int c,char**v){ double h=atof(v[1]),D0=atof(v[2]),M0=atof(v[3]),K=atof(v[4]),t1=atof(v[5]),tau=atof(v[6]),eps=atof(v[7]); int reps=atoi(v[8]); double ext=atof(v[9]);
 mt19937_64 g(5); normal_distribution<double> N; uniform_real_distribution<double>U;
 int H=(int)((M0+ext)/h); int ok=0,okp=0,near0=0; 
 for(int r=0;r<reps;r++){ vector<double> Z(2*H+1,0);
  for(int sd=-1;sd<=1;sd+=2){ double w=0; for(int i=1;i<=H;i++){ double t=i*h,z; w+=sqrt(h)*N(g);
    if(t<=t1) z=sqrt(t)*(1+(U(g)<.5?0.:U(g))); else if(t<2*t1) z=sqrt(t)+(K-sqrt(t))*(t-t1)/t1; else if(t<=D0) z=K*(1+U(g));
    else if(t<D0+tau) z=K-(K+1)*(t-D0)/tau; else if(t<=M0){ z=-1+eps*(2*U(g)-1); w=0;} else z=-1+w; Z[H+sd*i]=z; } }
  for(int pert=0;pert<2;pert++){ int n=2*H+1; vector<double>V(n,1e300); vector<int>P(n,-1); V[0]=0; double eta=pert*1e-3;
   for(int j=1;j<n;j++){ for(int i=j-1;i>=0;i--){ double l=(j-i)*h; if(l>3*D0+10)break; double d=Z[j]-Z[i]; double m=((i+j)*.5-H)*h; double x=V[i]+l*l*l/12+d*d/l-2*eta*d*sin(m); if(x<V[j]){V[j]=x;P[j]=i;} } }
   bool f=false; double nr=1e9; for(int j=n-1;j>0;j=P[j]){ if(j==H)f=true; nr=min(nr,fabs((j-H)*h)); } if(pert)okp+=f; else {ok+=f; near0+=(nr>0&&nr<2*t1);} } }
 printf("h=%g D0=%g M0=%g K=%g t1=%g tau=%g eps=%g: 0 is a knot %d/%d, perturbed %d; other dip knots used %d\n",h,D0,M0,K,t1,tau,eps,ok,reps,okp,near0); }
