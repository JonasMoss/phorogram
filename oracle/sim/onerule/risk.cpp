// Risk of the histogram fitted to a reflected Gaussian pilot on [0,1], relative to the oracle.
// Bandwidth: least squares cross-validation over dyadic values, or 0.34 sd log(en) n^{-1/3} (note-pilot.md).
// Uniform grid of G = 32 n^{1/3} cells. g++ -O3 -march=native -fopenmp risk.cpp -o risk
// ./risk <density 0..3> <n> <reps> <seed>
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <random>
#include <algorithm>
using namespace std; const double PI=acos(-1.0);
struct D{ int id; double A=.9,E=.55,m; D(int i):id(i){m=pow(.5,E)/(E+1);}
 double f(double x)const{ switch(id){case 0:return .5+x;case 1:return 6*x*(1-x);
  case 2:return 1+A*(pow(fabs(x-.5),E)-m)*1.4;
  default:{double s=1;for(int j=1;j<=14;j++)s+=.45*pow(2,-1.02*j)*2*cos(2*PI*ldexp(1,j)*x);return s;}}}
 double F(double x)const{ switch(id){case 0:return .5*x*(1+x);case 1:return x*x*(3-2*x);
  case 2:{double u=x-.5,p=pow(fabs(u),E+1)/(E+1),h=pow(.5,E+1)/(E+1);return x+1.4*A*((u<0?h-p:h+p)-m*x);}
  default:{double s=x;for(int j=1;j<=14;j++){double w=2*PI*ldexp(1,j);s+=.9*pow(2,-1.02*j)*sin(w*x)/w;}return s;}}}
 double inv(double u)const{double a=0,b=1;for(int i=0;i<46;i++){double c=(a+b)/2;(F(c)<u?a:b)=c;}return (a+b)/2;}
};
int main(int c,char**v){ D d(atoi(v[1])); int n=atoi(v[2]),R=atoi(v[3]); long seed=atol(v[4]);
 int G=ceil(32*cbrt(n)); double f2=0;{int N=1<<20;for(int i=0;i<N;i++){double y=d.f((i+.5)/N);f2+=y*y/N;}}
 printf("density,n,rep,b_cv,b_log,ise_cv,ise_log,L_oracle,L_cv,L_log,m_oracle,m_cv,m_log\n");
 #pragma omp parallel for schedule(dynamic)
 for(int r=0;r<R;r++){ mt19937_64 g(seed+1000003L*r+n); uniform_real_distribution<double> U(0,1);
  vector<double> x(n); for(auto&t:x)t=d.inv(U(g));
  double bmin=.25*pow(n,-1/3.); int K=min(40000.,ceil(7/(PI*bmin)));
  vector<double> a(2*K+1,0); for(double t:x){double q=cos(PI*t),c0=1,c1=q;for(int k=1;k<=2*K;k++){a[k]+=c1;double c2=2*q*c1-c0;c0=c1;c1=c2;}} for(auto&t:a)t/=n;
  vector<double> P(G+1,0),FF(G+1); for(double t:x)P[min(G-1,int(t*G))+1]+=1./n; for(int i=0;i<G;i++)P[i+1]+=P[i]; for(int i=0;i<=G;i++)FF[i]=d.F(double(i)/G);
  auto cv=[&](double b){double s=0,u=0,dg=1;for(int k=1;k<=K;k++){double z=PI*k*b,e=exp(-z*z/2);s+=2*a[k]*a[k]*e*e;u+=2*a[k]*a[k]*e;dg+=e*(1+a[2*k]);}
    return 1+s-2*(double(n)*(1+u)-dg)/(n-1);};
  double bb=1,best=1e9; for(double b=1;b>=bmin;b/=2){double q=cv(b);if(q<best){best=q;bb=b;}}
  auto dp=[&](const vector<double>&Q,double&L,int&m){vector<double> D0(G+1,1e9);vector<int> p(G+1);D0[0]=0;
    for(int j=1;j<=G;j++)for(int i=0;i<j;i++){double y=P[j]-P[i],z=D0[i]+y*(y-2*(Q[j]-Q[i]))*G/(j-i);if(z<D0[j]){D0[j]=z;p[j]=i;}}
    L=f2;m=0;for(int j=G;j>0;j=p[j]){double y=P[j]-P[p[j]];L+=y*(y-2*(FF[j]-FF[p[j]]))*G/(j-p[j]);m+=y>0;}};
  double mu=0,sd=0;for(double t:x)mu+=t/n;for(double t:x)sd+=(t-mu)*(t-mu)/(n-1);sd=sqrt(sd);
  double res[3],is[2];int m[3]; dp(FF,res[0],m[0]); double bl=.34*sd*pow(n,-1/3.)*log(exp(1)*n),bs[2]={bb,bl};
  for(int q=0;q<2;q++){vector<double> Q(G+1);double b=bs[q]; double gg=1;
    int KK=min(K,(int)ceil(7/(PI*b))); vector<double> co(KK+1); for(int k=1;k<=KK;k++){double z=PI*k*b;co[k]=2*a[k]*exp(-z*z/2);gg+=co[k]*co[k]/2;}
    for(int i=0;i<=G;i++){double t=double(i)/G,s=t,w=2*cos(PI*t),s0=0,s1=sin(PI*t);for(int k=1;k<=KK;k++){s+=co[k]*s1/(PI*k);double s2=w*s1-s0;s0=s1;s1=s2;}Q[i]=s;}
    double cr=0;int N=20000;for(int i=0;i<N;i++){double t=(i+.5)/N,w=2*cos(PI*t),c0=1,c1=cos(PI*t),s=1;for(int k=1;k<=KK;k++){s+=co[k]*c1;double c2=w*c1-c0;c0=c1;c1=c2;}double e=s-d.f(t);cr+=e*e/N;}
    is[q]=cr; dp(Q,res[1+q],m[1+q]);}
  #pragma omp critical
  {printf("%d,%d,%d,%g,%g,%g,%g,%g,%g,%g,%d,%d,%d\n",d.id,n,r,bb,bl,is[0],is[1],res[0],res[1],res[2],m[0],m[1],m[2]);fflush(stdout);}
 }}
