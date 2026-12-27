// Sliding upper and feasible lower. See global-risk.md.
#include <algorithm>
#include <cmath>
#include <cassert>
#include <cstdio>
#include <cstdlib>

#include <array>
#include <vector>
using namespace std;
#include "knot-draw.h"
constexpr int R=64,T=128,K=14,n=T*R;
constexpr double h=1./R;
struct Vertex{double t,price,z;};
vector<Vertex> nodes;
bool loose;
struct Result {double gap,dt,ds;};
using Row=vector<Result>;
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
 int nv=nodes.size(); Row out(nv);
 vector<double> y(2*n+1),v(2*n+1);
 for(int j=0;j<n;j++){y[2*j]=j*h;y[2*j+1]=x[j];v[2*j]=w[j];v[2*j+1]=lo[j];}
 y[2*n]=T;v[2*n]=w[n];
 vector<Lane> dl(n+1),d(2*n+1);
 for(int off=0;off<nv;off+=8){
   Lane t,s,inv,z,best;
   for(int k=0;k<8;k++){
     int m=min(off+k,nv-1);
     t[k]=nodes[m].t;s[k]=nodes[m].price/t[k];
     inv[k]=1/t[k];z[k]=nodes[m].z;best[k]=-1e30;
   }
   for(int j=0;j<=n;j++){
     Lane L; L.fill(j<=K*R?0:-1e30);
     for(int i=max(0,j-K*R);i<=j-(loose?1:R);i++){
       double l=(j-i)*h,f=T/(T-l+h),a=f*l,c=a*l*l/6;
       double b=f*(area[j]-area[i]-l*(lo[i]+lo[j]));
       #pragma omp simd
       for(int k=0;k<8;k++)
         L[k]=max(L[k],dl[i][k]+b+(z[k]*a-s[k]*f)-c*t[k]);
     }
     dl[j]=L;
     if(j>=n-K*R)for(int k=0;k<8;k++)best[k]=max(best[k],L[k]);
   }
   d[0].fill(0);
   for(int j=1;j<=2*n;j++){
     Lane m;m.fill(-1e30);
     for(int i=max(0,j-10*R);i<=j-2*R;i++){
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
       for(int i=max(0,j-10*R);i<=j-2*R;i++){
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
     out[off+k]={(fit-best[k])/T+z[k]-t[k]*h*h/6-1e-7,
                   -(N/t[k]/t[k]+B)/T,-double(count)/T};
   }
 }
 return out;
}
int main(int argc,char** argv){
 if(argc!=3)return 1;
 loose=atoi(argv[2])!=0;
 Vertex v;
 while(scanf("%lf%lf%lf",&v.t,&v.price,&v.z)==3)nodes.push_back(v);
 int nv=nodes.size();
 if(!nv)return 2;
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
