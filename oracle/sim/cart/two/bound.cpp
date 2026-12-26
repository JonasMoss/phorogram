// Upper sums for middle-half CART. Read the proof and rounding notes first.
// Keep assertions on. Binary64, round to nearest, no fast math.
#include <cmath>
#include <algorithm>
#include <cstdio>
#include <vector>
#include <cstdlib>
#include <cassert>
#include "gauss.h"
using namespace std;
constexpr double c=3.464101615137755, norm=.398942280401433;
inline double sq(double x){return x*x;}
// Approximate exp(-x), x >= 0. Cap at 40, use six Taylor terms
// beyond the constant and undo the scaling by twelve squarings.
inline double falloff(double x){
  double y=-min(x,40.)/4096;
  double a=1+y*(1+y*(.5+y*(1./6+y*(1./24+y*(1./120+y/720)))));
  // Spell out all twelve to allow SIMD in the innermost loop.
  a*=a; a*=a; a*=a; a*=a; a*=a; a*=a;
  a*=a; a*=a; a*=a; a*=a; a*=a; a*=a;
  return a;
}
constexpr int n=22;
constexpr double width=3.5,cut=7.0;
struct Rule {
 double point[1024],value[1024];int N;
};
struct Line{double l,r; double avg(){return .5*(l+r);}};
struct Interval{double t;Line up,lo;};
const double inf=1e6;
struct Bound{
 double p,h,m,U,k,tube,ratio=1;
 // p lower, h upper
 Line parent(double x,double y){
   double q=1-h,d=(y-x)/2;
   // Curvature correction above the chord, vanishing at the origin.
   double pad=max(0.,m/(8*(q+x)*sqrt(q+x))-k/((1+y)*(1+y)*(1+y)))*sq(d)/m;
   double l=m*(x/(sqrt(q+x)+sqrt(q))+pad)-k*x/(1+x);
   double r=m*(y/(sqrt(q+y)+sqrt(q))+pad)-k*y/(1+y);
   if(x==0) {l=0;r=m*y/(sqrt(q+y)+sqrt(q))-k*y/(1+y)+pad*m*4;}
   return {l,r};
 }
 Line child(double x,double y,bool lower){
   double v=.5*(x+y),b=sqrt(v),d=.5*(y-x);
   if(lower){
     double j=c*h*sqrt(h)/sqrt(ratio);
     return {-tube*(b-d/(2*b))-j*(v/(1+v)-d/sq(1+v)),
             -tube*(b+d/(2*b))-j*(v/(1+v)+d/sq(1+v))};
   }
   return {tube*(b-d/(2*b))-k*x/(1+x),tube*(b+d/(2*b))-k*y/(1+y)};
 }
 vector<Interval> s;
 void push(double x,double y,bool par,bool ch){
   Line g=par?parent(x,y):Line{inf,inf};
   Line f=ch?child(x,y,0):Line{inf,inf};
   Line l=ch?child(x,y,1):Line{-inf,-inf};
   Line a1=g.avg()<=f.avg()?g:f;
   if(a1.l<inf){if(x>0)a1.l+=1e-8;a1.r+=1e-8;}
   if(ch){l.l-=1e-8;l.r-=1e-8;}
   if(ch) assert(x>=1./(3*ratio)+1e-11 && y<=3);
   if(par) assert(y<=U);
   assert(s.empty()?x==0:s.back().t==x);
   s.push_back({y,a1,l});
 }
 // t < 0 omits the child tube. Return an upper entrance coefficient
 // in the possibly rescaled time units used in the constructor.
 double eval(double t){
   s.clear();tube=t;
   double v=t<0?U:min(U,1./3+1e-10);
   int N=ceil(10*sqrt(v));
   for(int i=0;i<N;i++) push(v*sq(double(i)/N),v*sq(double(i+1)/N),1,0);
   if(t>=0 && ratio>0.13){
     double T=1./(3*ratio)+1e-10;
     if(U>T+.05){
       int n=ceil(2.6*log(U/T));
       for(int j=0;j<n;j++)push(T*pow(U/T,1.*j/n),j+1==n?U:T*pow(U/T,1.*(j+1)/n),1,1);
       T=U;
     }
     if(U<=1./3) {
        if(U<.28)push(U,T,0,0);
        else {assert(T<.46);push(U,.46,0,0);T=.46;}
     }
     int n=ceil(2.6*log(3/T));
     for(int j=0;j<n;j++)push(T*pow(3/T,1.*j/n),j+1==n?3.:T*pow(3/T,1.*(j+1)/n),0,1);
   }
   assert(s.size()<=24);
   Rule q[2];double x=0;
   for(int i=0;i<(int)s.size();i++){
    auto &b=s[i];auto &r=q[i%2],&prev=q[1-i%2];
    double y=b.t,d=y-x,f=1/d;
    assert(d>=1e-6 && d<=3 && y/d<32 && max(abs(b.up.l-b.up.r),abs(b.lo.l-b.lo.r))<=1.6*sqrt(d));
    double up=min(cut*sqrt(y)+1e-11,b.up.r),lo=max(-cut*sqrt(y)-1e-11,b.lo.r),dm=d;
    if(i+1<(int)s.size()){
     up=min(up,s[i+1].up.l);lo=max(lo,s[i+1].lo.l);dm=min(d,s[i+1].t-y);
    }
    assert(dm>0 && y/dm<36 && abs(up)<16 && abs(lo)<16);
    if(up<=lo)return 0.00002/sqrt(s[0].t);
    for (Line l : {b.up,b.lo}) if(abs(l.l)<inf) {
      assert(max(abs(l.l),abs(l.r))<50*sqrt(d));
    }
    assert(s[0].t>=1e-6);
    int K=ceil((up-lo)/(width*sqrt(dm)));
    r.N=K*n;assert(r.N<1024);
    double step=(up-lo)/K;
    for(int j=0;j<r.N;j++){
     double z=lo+step*(j/n+pts[j%n]);r.point[j]=z;
     double weight=step*wts[j%n]*(1+1e-10);
     if(!i) {r.value[j]=weight*norm*(falloff(.5*z*z*f)+1e-10)/sqrt(d)*2*(b.up.r-z+1e-11)*f;continue;}
     double sum=0;const double a=2*(b.up.r-z)*f,h=2*(z-b.lo.r)*f;
     const double l1=b.up.l,l2=b.lo.l;
     #pragma omp simd reduction(+:sum)
     for(int l=0;l<prev.N;l++){
       double w=prev.point[l];
       double v=prev.value[l]*(falloff(.5*sq(w-z)*f)+1e-10);
       if(l1<inf) v*=1.00000001-falloff((l1-w)*a);
       if(l2>-inf)v*=1.00000001-falloff((w-l2)*h);
       sum+=v;
     }
     r.value[j]=weight*norm/sqrt(d)*sum;
    }
    x=y;
   }
   auto &r=q[(s.size()-1)%2];
   double sum=0;for(int j=0;j<r.N;j++)sum+=r.value[j];
   return sum*(1+1e-8)+0.00002/sqrt(s[0].t);
 }
 // Scale small parent horizons to the right end of the parameter cell.
 Bound(double p,double h,double m):p(p),h(h),m(m),U(4*p-1),k(c*p*sqrt(p)){
   if(h<.33333333333){
     ratio=U/(4*h-1);
     U=4*h-1;
     k*=sqrt(ratio);
   }
 }
};
// Upper Darboux weights averaged on a finer partition than the Brownian kernels.
int main(int argc,char**argv){
 if(argc!=5)return 1;
 int N=atoi(argv[1]),M=atoi(argv[2]),K=atoi(argv[3]),B=atoi(argv[4]);
 assert((N==64||N==256)&&(M==128||M==256||M==512)&&B==8&&(K==0||K==16||K==24));
 double first=0,second=0;
 #pragma omp parallel for reduction(+:first,second) schedule(dynamic)
 for(int i=0;i<N;i++){
  double a=double(i)/N,b=double(i+1)/N,p=.25+.25*a*a,h=.25+.25*b*b;
  for(int j=0;j<M;j++){
    double dm=3.25/M,m=.5+j*dm;
    Bound left(p,h,m+dm),right(1-h,1-p,m+dm);
    double scale=left.U==4*h-1?sqrt(left.U):b;
    double H=0,L=0,R=0;
    for(int k=0;k<B;k++)for(int l=0;l<B;l++){
      double u=.25+.25*sq(a+double(k)/(N*B)), v=.25+.25*sq(a+double(k+1)/(N*B));
      double A=c*sqrt(u*(1-u)),D=c*sqrt(v*(1-v)),y=m+l*dm/B;
      double z=max({0.,y-D,A-y-dm/B});
      double den=.5*dm/N/B/B*(norm*falloff(.5*z*z)+1e-10)/sqrt(u*(1-u))*scale;
      H+=den*max(0.,D*D-z*z+1e-10);
      double f=den*clamp((4-z*z)/(4-D*D)+1e-10,0.,1.);
      L+=f*4*v*v*v; R+=f*4*((1-u)*(1-u)*(1-u));
    }
    if(K==0 && H==0)continue;
    if(K>0 && R==0)continue;
    double d=left.eval(-1),e=right.eval(-1);
    first+=H*d*e;
    for(int k=0;k<K;k++){
     double r=c/2+2*sqrt(double(k+1)/K);
     second+=(L*e*left.eval(r*h*sqrt(h))+R*d*right.eval(r*(1-p)*sqrt(1-p)))/K;
    }
  }
 }
 printf("N=%d M=%d K=%d B=%d: stump %.9f child %.9f total %.9f\n",N,M,K,B,first,second,first+second);
}
