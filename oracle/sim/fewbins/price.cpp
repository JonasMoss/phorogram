// Brownian model with a price s per bin. Cost of a bin of length L: L^3/12 + (dW)^2/L + s.
// Knots on a mesh with r points per unit length. Exact dynamic program on one path per seed.
// Output per price: bins per unit length, cost without the price, both per unit length.
// The same path is used on the meshes r, r/2, r/4, r/8.
// Usage: price r length seed
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <random>
int main(int c,char**v){
  int r=atoi(v[1]); double len=atof(v[2]); int seed=atoi(v[3]); int M0=(int)(r*len);
  std::mt19937_64 g(seed); std::normal_distribution<double> N;
  std::vector<double> W0(M0+1,0); for(int i=1;i<=M0;i++) W0[i]=W0[i-1]+sqrt(1.0/r)*N(g);
  const double S[]={0,1e-3,3e-3,1e-2,3e-2,0.1,0.3,1,3};
  for(int q=8;q>=1;q/=2){ int R=r/q, M=M0/q; double d=1.0/R;
  std::vector<double> W(M+1); for(int i=0;i<=M;i++) W[i]=W0[i*q];
  for(double s:S){
    int B=(int)(R*(4.5+3*cbrt(s))); if(B>M)B=M;      // longest bin, checked below
    std::vector<double> cube(B+1),inv(B+1); for(int k=1;k<=B;k++){double L=k*d;cube[k]=L*L*L/12+s;inv[k]=1/L;}
    std::vector<double> V(M+1,0); std::vector<int> p(M+1,0);
    for(int j=1;j<=M;j++){ double b=1e300; int a=0; int lo=j>B?j-B:0;
      for(int i=lo;i<j;i++){ double x=W[j]-W[i]; double q=V[i]+cube[j-i]+x*x*inv[j-i]; if(q<b){b=q;a=i;} }
      V[j]=b;p[j]=a; }
    int m=0,mx=0; for(int j=M;j>0;j=p[j]){m++; if(j-p[j]>mx)mx=j-p[j];}
    printf("%d %d %.0e %.5f %.6f %.3f\n",R,seed,s,m/len,(V[M]-s*m)/len,(double)mx/B);
  }}
}
