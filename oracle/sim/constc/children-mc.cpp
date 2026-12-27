// Monte Carlo of the rule in sections 3d and 3e of brownian-constant.md, by the AI referee of 3e.
// g++ -O3 -fopenmp children-mc.cpp -o children-mc && ./children-mc 1024 40000   (cells, paths)
// Weighted MC under law (1): excursions = norm of 3 Brownian bridges on n cells, t stratified.
#include <cstdio>
#include <cmath>
#include <vector>
#include <random>
#include <omp.h>
#include <cstdlib>
#include <algorithm>
using namespace std; typedef double D; const D PI=M_PI,h=1.5;
int main(int c,char**av){int n=atoi(av[1]); long P=atol(av[2]); const int K=9; const D TM=10; D S[K]={0},S2[K]={0}; long neg=0,cnt=0;
 #pragma omp parallel reduction(+:S[:K],S2[:K])
 {mt19937_64 g(1000+omp_get_thread_num()+7*n); normal_distribution<D> N; uniform_real_distribution<D> Uu; vector<D> e(n+1),F(n+1),X(n+1);
 #pragma omp for schedule(static)
 for(long i=0;i<P;i++){ fill(e.begin(),e.end(),0.); for(int d=0;d<3;d++){X[0]=0;for(int k=1;k<=n;k++)X[k]=X[k-1]+N(g)/sqrt((D)n); for(int k=0;k<=n;k++){D x=X[k]-X[n]*k/n;e[k]+=x*x;}} for(auto&x:e)x=sqrt(x); e[n]=0;
  D r=(i+Uu(g))/P, t=TM*r*r; // dt/sqrt t = 2 sqrt(TM) dr
  D A=0,V=0; for(int k=0;k<n;k++){A+=e[k]/n;V+=e[k]*e[k]/n;} 
  // I=int e (trapezoid), Dd=int Z, second integral
  D I=0,II=0,Z2=0,Z1=0; vector<D>&Y=F; Y[0]=0; D zprev=-A/2; for(int k=1;k<=n;k++){D In=I+(e[k-1]+e[k])/(2*n); Y[k]=Y[k-1]+(I+In)/(2*n); I=In; D z=I-A/2; Z1+=(z+zprev)/(2*n); Z2+=(z*z+zprev*zprev)/(2*n); zprev=z;}
  D yn=Y[n]; for(int k=0;k<=n;k++)F[k]=e[k]+t*t*(yn*k/n-Y[k]);
  D J=Z2-Z1*Z1; D w=exp(t-t*t*V-t*t*t/2*A*A-pow(t,4)/2*(J+Z1*Z1/(1+t/4)))/sqrt(1+t/4)*2*sqrt(TM)/PI;
  auto phi=[](D s){return 4*s*s*(1-s)*(1-s);};
  int u=1;D zz=1e9;for(int k=1;k<n;k++){D q=e[k]/phi((D)k/n);if(q<zz){zz=q;u=k;}}
  auto sav=[&](int a,int m,int b){D l1=(D)(m-a)/n,l2=(D)(b-m)/n,l=l1+l2; D del=F[m]-(F[a]*l2+F[b]*l1)/l; return (pow(h*t,3)*l1*l2*l*3/12*1. - del*del*l/(l1*l2))/(h*t);}; // noise: del^2*(ht)*(l)/(l1 l2 ht)
  D d1=sav(0,u,n); D lg[2]={0,0},lq[2]={0,0}; for(int s=0;s<2;s++){int a=s?u:0,b=s?n:u; D bz=1e9;int bk=-1; for(int k=a+1;k<b;k++){lg[s]=max(lg[s],sav(a,k,b)); D q=(e[k]-zz*phi((D)k/n))/phi((D)(k-a)/(b-a)); if(q<bz){bz=q;bk=k;}} if(bk>0)lq[s]=max(0.,sav(a,bk,b));}
  D full=max(0.,d1+lg[0]+lg[1]), fq=max(0.,d1+lq[0]+lq[1]);
  D v[K]={1,t*t/12,1/(4+t)+t*t*t*Z1*Z1/pow(1+t/4,2),max(0.,d1),fq,full,full-max(0.,d1),fq-max(0.,d1),d1>0?lg[0]+lg[1]:0};
  for(int k=0;k<K;k++){D x=w*v[k];S[k]+=x;S2[k]+=x*x;}}
 }
 const char*nm[K]={"mass","b","q","S 3d rule","S two-level quartic","S two-level sup","extra sup","extra quartic","sum legs on d1>0"};
 for(int k=0;k<K;k++){D m=S[k]/P;printf("%-20s %.6f +- %.6f\n",nm[k],m,sqrt((S2[k]/P-m*m)/P));}
 printf("implied cost %.5f\n",2.25*S[1]/P+S[2]/P/1.5-S[5]/P);}
