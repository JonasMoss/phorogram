// Discontinuous piecewise polynomials of order s=1,2,3 in the local model. Exact dynamic program, knots on a mesh.
// Cell cost: b_s L^(2s+1) + |projection of dW|^2 + price. Moments of dW over each mesh step are exact in law,
// so the mesh only restricts the knots. The same path is used on meshes R, R/2, ..., down to Rmin (nested).
// Usage: disc s R Rmin T seed0 nseeds H price1 price2 ...
// Output: s r T seed price cells/T loss/T(without price) maxlen/H share of cells shorter than .05 .1 .2 .5
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <random>
using namespace std; typedef vector<double> V;
int main(int c,char**v){int s=atoi(v[1]);double R=atof(v[2]),Rm=atof(v[3]),T=atof(v[4]);int s0=atoi(v[5]),ns=atoi(v[6]);double H=atof(v[7]);
 const double bs[4]={0,1./12,1./720,1./100800};long N=lround(R*T);double d=1/R;
 for(int sd=s0;sd<s0+ns;sd++){mt19937_64 g(sd);normal_distribution<double>nd;
  V A0(N+1,0.),A1(N+1,0.),A2(N+1,0.);
  for(long i=0;i<N;i++){double m=(i+.5)*d,a=sqrt(d)*nd(g),b=sqrt(d*d*d/12)*nd(g),q=sqrt(pow(d,5)/180)*nd(g)+d*d/12*a; // moments about m
   A0[i+1]=A0[i]+a;A1[i+1]=A1[i]+b+m*a;A2[i+1]=A2[i]+q+2*m*b+m*m*a;}
  for(long q=1;R/q>=Rm-1e-9;q*=2){long M=N/q;double e=d*q;int B=min<long>(M,ceil(H/e));
   V w0(M+1),w1(M+1),w2(M+1);for(long i=0;i<=M;i++){w0[i]=A0[i*q];w1[i]=A1[i*q];w2[i]=A2[i*q];}
   V len(B),bi(B),i1(B),i3(B),i5(B),cc(B); // index k=0..B-1 for L=(B-k)e, so that k runs with i
   for(int k=0;k<B;k++){double L=(B-k)*e;len[k]=L;bi[k]=bs[s]*pow(L,2*s+1);i1[k]=1/L;i3[k]=12/(L*L*L);i5[k]=180/pow(L,5);}
   for(int a=8;a<c;a++){double pr=atof(v[a]);V F(M+1,0.);vector<int>p(M+1,0);
    for(long j=1;j<=M;j++){long lo=max(0L,j-B);int n=j-lo,o=B-n;const double*f=&F[lo],*x0=&w0[lo],*x1=&w1[lo],*x2=&w2[lo];
     const double*ll=&len[o],*b=&bi[o],*q1=&i1[o],*q3=&i3[o],*q5=&i5[o];double y0=w0[j],y1=w1[j],y2=w2[j],t=j*e;double*C=&cc[0];
     if(s==1)for(int k=0;k<n;k++){double u=y0-x0[k];C[k]=f[k]+b[k]+u*u*q1[k];}
     else if(s==2)for(int k=0;k<n;k++){double u=y0-x0[k],m=t-.5*ll[k],z=y1-x1[k]-m*u;C[k]=f[k]+b[k]+u*u*q1[k]+z*z*q3[k];}
     else for(int k=0;k<n;k++){double u=y0-x0[k],m=t-.5*ll[k],r1=y1-x1[k],z=r1-m*u,w=y2-x2[k]-2*m*r1+m*m*u-ll[k]*ll[k]/12*u;
       C[k]=f[k]+b[k]+u*u*q1[k]+z*z*q3[k]+w*w*q5[k];}
     double best=1e300;for(int k=0;k<n;k++)best=C[k]<best?C[k]:best;int k=n-1;while(C[k]>best)k--;F[j]=best+pr;p[j]=lo+k;}
    long m=0,mx=0;int h[4]={0};for(long j=M;j;j=p[j]){long l=j-p[j];m++;mx=max(mx,l);double L=l*e;h[0]+=L<.05;h[1]+=L<.1;h[2]+=L<.2;h[3]+=L<.5;}
    printf("%d %g %g %d %g %.6f %.6f %.3f %.4f %.4f %.4f %.4f\n",s,1/e,T,sd,pr,m/T,(F[M]-pr*m)/T,mx*e/H,h[0]/(double)m,h[1]/(double)m,h[2]/(double)m,h[3]/(double)m);}
   fflush(stdout);}}}
