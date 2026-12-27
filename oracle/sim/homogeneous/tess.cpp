// Sliding upper and feasible lower. See tessellation.md.
#include <algorithm>
#include <cmath>
#include <cassert>
#include <cstdio>
#include <cstdlib>

#include <array>
#include <vector>
using namespace std;
#include "knot-draw.h"
constexpr int R=64,T=128,K=10,n=T*R;
constexpr double h=1./R,q=.65,z=.45;
constexpr int nt=7,np=6,nv=nt*np;
constexpr double slopes[]={1.6,1.75,1.9,2.05,2.2,2.35,2.5};
struct Result {double gap,dt,ds;};
using Row=array<Result,nv>;
Row run(Bits& rng){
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
 // Evaluate eight vertices at a time. Repeat the last vertex for padding.
 using Lane=array<double,8>;
 Row out;
 vector<double> y(2*n+1),v(2*n+1);
 for(int j=0;j<n;j++){y[2*j]=j*h;y[2*j+1]=x[j];v[2*j]=w[j];v[2*j+1]=lo[j];}
 y[2*n]=T;v[2*n]=w[n];
 vector<Lane> dl(n+1),du(n+1),d(2*n+1);
 for(int off=0;off<nv;off+=8){
   Lane t,s,inv,km,best;
   for(int k=0;k<8;k++){
     int m=min(off+k,nv-1);
     t[k]=slopes[m/np];s[k]=(m%np)*.2/t[k];
     inv[k]=1/t[k];km[k]=(1-q)/t[k];best[k]=-1e30;
   }
   for(int j=0;j<=n;j++){
     Lane L,H; L.fill(j<=K*R?0:-1e30);H=L;
     for(int i=max(0,j-K*R);i<=j-R;i++){
       double l=(j-i)*h,f=T/(T-l+h),a=f*l,b=f*(area[j]-area[i])+z*a,c=(1+q)*a*l*l/12;
       double ll=lo[j]-lo[i],lr=lo[j]-hi[i],hl=hi[j]-lo[i],hr=hi[j]-hi[i];
       double fl=f/l;
       ll=ll*ll*fl;lr=lr*lr*fl;hl=hl*hl*fl;hr=hr*hr*fl;
       double u=a*lo[i],r=a*hi[i],w0=b-a*lo[j],w1=b-a*hi[j];
       #pragma omp simd
       for(int k=0;k<8;k++){
         double m=dl[i][k]-u,o=du[i][k]-r,neg=s[k]*f+c*t[k];
         L[k]=max(L[k],w0-neg+max(m+ll*km[k],o+lr*km[k]));
         H[k]=max(H[k],w1-neg+max(m+hl*km[k],o+hr*km[k]));
       }
     }
     dl[j]=L;du[j]=H;
     if(j>=n-K*R)for(int k=0;k<8;k++)best[k]=max(best[k],max(L[k],H[k]));
   }
   d[0].fill(0);
   for(int j=1;j<=2*n;j++){
     Lane m;m.fill(-1e30);
     for(int i=max(0,j-8*R);i<=j-2*R;i++){
       double l=y[j]-y[i],dw=v[j]-v[i];
       if(!((i%2==0 && j%2==0) || l>1.0000000001))continue;
       double noise=dw*dw/l,bias=l*l*l/12,base=l*(v[i]+v[j]);
       #pragma omp simd
       for(int k=0;k<8;k++)
         m[k]=max(m[k],d[i][k]+noise*inv[k]-bias*t[k]-base-s[k]);
     }
     d[j]=m;
   }
   for(int k=0;k<8 && off+k<nv;k++){
     double B=0,N=0,C=area[n];int count=0;
     for(int j=2*n;j;){
       int a=-1;double high=-1e29;
       for(int i=max(0,j-8*R);i<=j-2*R;i++){
         double l=y[j]-y[i],dw=v[j]-v[i];
         if(!((i%2==0 && j%2==0) || l>1.0000000001))continue;
         double r=d[i][k]+dw*dw/l*inv[k]-l*l*l/12*t[k]-l*(v[i]+v[j])-s[k];
         if(r>high){high=r;a=i;}
       }
       if(a<0)abort();
       double l=y[j]-y[a],dw=v[j]-v[a];
       B+=l*l*l/12;N+=dw*dw/l;C-=l*(v[a]+v[j]);count++;j=a;
     }
     double fit=N/t[k]-t[k]*B+C-s[k]*count;
     if(abs(fit-area[n]-d[2*n][k])>1e-6)abort();
     out[off+k]={(fit-best[k])/T+z-(1+q)*t[k]*h*h/12-1e-7,
                   -(N/t[k]/t[k]+B)/T,-double(count)/T};
   }
 }
 return out;
}
int main(int argc,char** argv){
 if(argc!=2)return 1;
 int reps=atoi(argv[1]);
 #pragma omp parallel
 {
   Bits gen;
   #pragma omp for ordered schedule(static,1)
   for(int r=0;r<reps;r++){
     Row a=run(gen);
     #pragma omp ordered
     {
       for(int m=0;m<nv;m++)printf("%d %d %.12f %.12f %.12f\n",r,m,a[m].gap,a[m].dt,a[m].ds);
       fflush(stdout);
     }
   }
 }
}
