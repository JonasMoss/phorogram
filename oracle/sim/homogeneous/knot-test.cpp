// Sliding upper and feasible lower. See knot-test.md.
#include <algorithm>
#include <cmath>
#include <cassert>
#include <cstdio>
#include <cstdlib>

#include <vector>
using namespace std;
#include "knot-draw.h"
#ifndef RATE
#define RATE 64
#endif
#ifndef BLOCK
#define BLOCK 512
#endif
constexpr int R=RATE,T=BLOCK,n=T*R,K=14;
constexpr double h=1./R;
static_assert(R==64 && T==512);
double run(Bits& rng){
 double q=.225;
 double t=sqrt(1.58*1.58*1.58),z=.3,p=.24;
 vector<double>w(n+2),lo(n+1),hi(n+1),x(n+1),area(n+1);
 for(int j=0;j<=n;j++){
   bool side;
   double r=rng.small(side);
   double a=sine(r*1.57079632679489662),d=sine((1-r)*1.57079632679489662);
   if(side)swap(a,d);
   double b=a*ray(rng),c=d*ray(rng);
   lo[j]=w[j]-b;w[j+1]=lo[j]+c;x[j]=j*h+h*a*a;
   hi[j]=(w[j]+w[j+1]+sqrt((b-c)*(b-c)+2*h*tail(2*b*c/h)))/2;
   if(!(abs(w[j])<128 && abs(lo[j])<128 && abs(hi[j])<128))abort();
   if(j<n)area[j+1]=area[j]+h*(w[j]+w[j+1]);
 }
 // Two states per cell, transposed storage. Reductions over starts.
 vector<double> dl(n+1),du(n+1),f(K*R+1),b(K*R+1),g(K*R+1),a(K*R+1);
 for(int i=R;i<=K*R;i++){
   double l=i*h;
   f[i]=T/(T-l+h);b[i]=f[i]*(z*l-t*l*l*l/12-(p-q)/t);
   g[i]=f[i]*(1-q)/(t*l);a[i]=f[i]*l;
 }
 double best=-1e30;
 for(int j=0;j<=n;j++){
   double L=j<=K*R?0:-1e30,H=L;
   #pragma omp simd reduction(max:L,H)
   for(int i=max(0,j-K*R);i<=j-R;i++){
     int k=j-i;
     double base=b[k]+f[k]*(area[j]-area[i]);
     double l=dl[i]-a[k]*lo[i],r=du[i]-a[k]*hi[i];
     double ll=lo[j]-lo[i],lr=lo[j]-hi[i],hl=hi[j]-lo[i],hr=hi[j]-hi[i];
     L=max(L,base-a[k]*lo[j]+max(l+g[k]*ll*ll,r+g[k]*lr*lr));
     H=max(H,base-a[k]*hi[j]+max(l+g[k]*hl*hl,r+g[k]*hr*hr));
   }
   dl[j]=L;du[j]=H;
   if(j>=n-K*R)best=max(best,max(L,H));
 }
 // Lower program on true minima and grid, edges up to 4.
 vector<double> y(2*n+1),v(2*n+1),d(2*n+1,-1e30);
 for(int j=0;j<n;j++){y[2*j]=j*h;y[2*j+1]=x[j];v[2*j]=w[j];v[2*j+1]=lo[j];}
 y[2*n]=T;v[2*n]=w[n];d[0]=0;
 for(int j=2*R;j<=2*n;j++){
   double m=-1e30;
   #pragma omp simd reduction(max:m)
   for(int i=max(0,j-8*R);i<=j-2*R;i++){
     double l=y[j]-y[i],dw=v[j]-v[i];
     double r=d[i]+dw*dw/(t*l)-t*l*l*l/12-l*(v[i]+v[j])-p/t;
     if((i%2==0 && j%2==0) || l>1.0000000001)m=max(m,r);
   }
   d[j]=m;
 }
 return (d.back()+area[n]-best)/T+z-t*h*h/12-1e-7;
}
int main(){
 // 2048 observations. No replacement on any failure.
 #pragma omp parallel
 {
   Bits gen;
   #pragma omp for ordered schedule(static,1)
   for(int r=0;r<2048;r++){
     double v=run(gen);
     #pragma omp ordered
     {printf("%.12f\n",v);fflush(stdout);}
   }
 }
}
