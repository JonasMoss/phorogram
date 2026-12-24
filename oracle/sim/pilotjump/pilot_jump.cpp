// Loss of the histogram fitted to a reflected Gaussian kernel estimate, for densities with jumps.
// See oracle/notes/pilot-jumps.md, section 7.
// Usage: pilot_jump type n repetitions beta exponent [seed]. The bandwidth is beta * n^(-exponent).
// type 0: uniform. 1: steps 3/2 and 1/2. 3: 1/2+x. 5: 1/2+2x on each half.
// Knots at the observations (left and right count) and at 0 and 1. Bins are at most max(6h, 3 n^(-1/3)) long.
// Build: g++ -O3 -march=native -o pilot_jump pilot_jump.cpp
#include <bits/stdc++.h>
using namespace std;
struct P{double a,b,l,r;}; vector<P> p;
double F(double x){double s=0;for(auto&q:p){if(x<=q.a)break;double t=min(x,q.b)-q.a;s+=q.l*t+(q.r-q.l)/(q.b-q.a)*t*t/2;}return s;}
float T[12002];double Ph(double z){double y=(z+6)*1000;int i=(int)y;return i<0?0:i>=12000?1:T[i]+(y-i)*(T[i+1]-T[i]);}
int main(int c,char**v){for(int i=0;i<12002;i++)T[i]=.5*erfc(-(i/1000.-6)/sqrt(2.));int typ=atoi(v[1]),n=atoi(v[2]),R=atoi(v[3]);double be=atof(v[4]),ex=c>5?atof(v[5]):.5;double h=be*pow(n,-ex);
 if(typ==0)p={{0,1,1,1}}; if(typ==1)p={{0,.5,1.5,1.5},{.5,1,.5,.5}}; if(typ==3)p={{0,1,.5,1.5}}; if(typ==5)p={{0,.5,.5,1.5},{.5,1,.5,1.5}};
 double f2=0;for(auto&q:p)f2+=(q.b-q.a)*(q.l*q.l+q.l*q.r+q.r*q.r)/3;
 mt19937_64 g(typ*1000+n+(int)(100*be)+(c>6?atoi(v[6])*7919:0));uniform_real_distribution<double>U(0,1);vector<double>L,Z;double cap=max(6*h,3*pow(n,-1./3));
 for(int r=0;r<R;r++){vector<double>X(n);for(auto&x:X){double u=U(g),a=0,b=1;for(int i=0;i<50;i++){double m=(a+b)/2;(F(m)<u?a:b)=m;}x=a;}sort(X.begin(),X.end());
  vector<double>E;for(double x:X){E.push_back(-x);E.push_back(x);E.push_back(2-x);}sort(E.begin(),E.end());
  auto G=[&](double x){size_t i=lower_bound(E.begin(),E.end(),x-5*h)-E.begin();double s=i;for(;i<E.size()&&E[i]<x+5*h;i++)s+=Ph((x-E[i])/h);return s/n;};double G0=G(0);
  vector<array<double,4>>k;k.push_back({0,0,0,0});for(int i=0;i<n;i++){double f=F(X[i]),q=G(X[i])-G0;k.push_back({X[i],(double)i,f,q});k.push_back({X[i],i+1.,f,q});}
  k.push_back({1,(double)n,1,G(1)-G0});
  int m=k.size();vector<double>D(m,1e18),M(m,0);D[0]=0;for(int j=1;j<m;j++){int bi=-1;for(int i=j-1;i>=0;i--){double w=k[j][0]-k[i][0];if(w<=0)continue;if(w>cap)break;double N=(k[j][1]-k[i][1])/n;double d=D[i]+N*(N-2*(k[j][3]-k[i][3]))/w;if(d<D[j]){D[j]=d;bi=i;}}
   if(bi>=0){double w=k[j][0]-k[bi][0],N=(k[j][1]-k[bi][1])/n;M[j]=M[bi]+N*(N-2*(k[j][2]-k[bi][2]))/w;}
  }
  L.push_back(M[m-1]+f2);}
 double s=0,t=0;for(double x:L)s+=x;s/=R;for(double x:L)t+=(x-s)*(x-s);t=sqrt(t/(R-1)/R);
 printf("type %d n %d beta %.2f ex %.2f nh %.1f: n^.5 EL=%.4f (%.4f)  nh*EL=%.4f (%.4f)  n^(2/3)EL=%.4f EL/h=%.4f\n",typ,n,be,ex,n*h,sqrt(n)*s,sqrt(n)*t,n*h*s,n*h*t,pow(n,2./3)*s,s/h);}
