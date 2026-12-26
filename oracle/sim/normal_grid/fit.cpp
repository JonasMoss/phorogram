// Exact least squares fit on a grid, one half line, cells ordered from the tail inwards.
// N counts, q = n*int_cell g. del: tie price per occupied bin, relative to its height.
#include <vector>
#include <cmath>
#include <algorithm>
using namespace std;
static vector<double> solve(long K,double n,double h,const double*N,const double*q,double del,vector<long>&P){
  vector<double> U;const long c=4;                       // cost of the best fit on a grid c times coarser
#ifndef FULL
  if(K>256){long k=K/c;vector<double>N2(k,0),q2(k,0);for(long i=0;i<k*c;i++){N2[i/c]+=N[i];q2[i/c]+=q[i];}
    // int g^2 inside coarse cells is lost by averaging, add it back
    vector<long>p2;U=solve(k,n,h*c,&N2[0],&q2[0],del,p2);double w=0,nh=n*h;
    for(long i=0;i<k;i++){double r=0;for(long j=0;j<c;j++)r+=q[i*c+j]*q[i*c+j];w+=(r-q2[i]*q2[i]/c)/nh;U[i+1]+=w;}}
#endif
  vector<double>S(K+1),Q(K+1),E(K+1),B2(K+1);long double s=0,a=0,b=0,e=0;double nh=n*h;long fo=K,lo=-1;
  for(long i=0;i<K;i++){s+=N[i];a+=q[i];e+=(long double)N[i]-q[i];b+=(long double)q[i]*q[i]/nh;
    S[i+1]=s;Q[i+1]=a;E[i+1]=e;B2[i+1]=b;if(N[i]>0){fo=min(fo,i);lo=i;}}
  vector<double>D(K+1,1e300);P.assign(K+1,-1);
  for(long i=0;i<=fo;i++){D[i]=B2[i];P[i]=0;} P[0]=-1;           // empty bins cost int g^2, cut or not
  for(long i=0;i<K;i++){
    if(i>lo){double c=D[i]+B2[K]-B2[i];if(c<D[K]){D[K]=c;P[K]=i;}continue;}
    double Di=D[i],Si=S[i],Qi=Q[i],Ei=E[i],Bi=B2[i];double*d=&D[0];long*p=&P[0];
    for(long j0=i+1;j0<=K;j0+=64){long j1=min(K,j0+63);
      #pragma GCC ivdep
      for(long j=j0;j<=j1;j++){double x=S[j]-Si,y=Q[j]-Qi,z=E[j]-Ei,L=(double)(j-i)*nh;
        double c=Di+((B2[j]-Bi)-y*y/L)+(z*z+del*x)/L;bool t=c<d[j];d[j]=t?c:d[j];p[j]=t?i:p[j];}
#ifndef FULL
      // Compare the bin [i,j) with the best coarse path to e, half way, and one bin [e,j). The bin loses if its
      // extra bias exceeds the cost of that path plus a margin of 25 for the squared standardized noise of [e,j).
      long e=(i+j1)/2/c*c;if(e>i&&e/c<(long)U.size()){double y=Q[j1]-Qi,z=Q[j1]-Q[e];
        if(Di+(B2[e]-Bi)-y*y/((j1-i)*nh)+z*z/((j1-e)*nh)>U[e/c]+25*(max(q[i],q[j1-1])+1./(j1-e))/nh)break;}
#endif
    }}
  return D;}
extern "C" long fit(long K,double n,double h,const double*N,const double*q,double del,long*knots){
  vector<long>P;solve(K,n,h,N,q,del,P);
  long m=0;for(long j=K;j>=0;j=P[j]){knots[m++]=j;if(j==0)break;}
  reverse(knots,knots+m);return m;}
