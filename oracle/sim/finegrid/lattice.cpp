// Lattice problem of grid-law.md, Theorem 0: sites with iid N(0,1) xi, a bin of k sites costs
// theta k^3/12 + (sum xi)^2/k. Exact optimal partition of [0,N) by dynamic programming with
// bins of at most Lmax sites. psi(theta) = density of knots, counted in the middle 80%.
// Prints psi(u^3)/u^{4/5} = phi(u) u^{1/5}.
// usage: lattice u N reps seed [lmaxfac=6]
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <random>
using namespace std;
int main(int argc,char**argv){
  double u=atof(argv[1]); long N=atol(argv[2]); int reps=atoi(argv[3]); unsigned long long seed=atoll(argv[4]);
  double lf=argc>5?atof(argv[5]):6; double th=u*u*u; int Lmax=(int)(lf/u)+10;
  mt19937_64 g(seed); normal_distribution<double> nd(0,1);
  printf("# u=%g theta=%.3e N=%ld Lmax=%d\n",u,th,N,Lmax);
  for(int r=0;r<reps;r++){
    vector<double> S(N+1,0); for(long i=1;i<=N;i++) S[i]=S[i-1]+nd(g);
    vector<double> V(N+1,1e300); vector<int> P(N+1,0); V[0]=0;
    vector<double> c3(Lmax+1); for(int k=1;k<=Lmax;k++) c3[k]=th*k*(double)k*k/12.0;
    int maxlen=0;
    for(long j=1;j<=N;j++){ double b=1e300; long bi=j-1; long i0=j-Lmax; if(i0<0)i0=0;
      double Sj=S[j];
      for(long i=j-1;i>=i0;i--){ int k=j-i; double d=Sj-S[i]; double v=V[i]+c3[k]+d*d/k; if(v<b){b=v;bi=i;} }
      V[j]=b; P[j]=bi; }
    long cnt=0; long lo=N/10, hi=N-N/10; long j=N;
    while(j>0){ long i=P[j]; if(j-i>maxlen)maxlen=j-i; if(i>=lo && i<hi) cnt++; j=i; }
    double psi=(double)cnt/(hi-lo);
    printf("%d psi=%.6f ratio=%.4f maxlen=%d\n",r,psi,psi/pow(u,0.8),maxlen); fflush(stdout);
  }
}
