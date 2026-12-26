// Greedy splitting of real samples with M random candidates per node, against the true density.
// ./samples density M n cells replicates seed. Prints n^(2/3) x mean loss, its s.e., and the fraction with one bin.
// density 0: 1/2+x. density 1: 1+sin(8 pi x) on the outer quarters and 1 in the middle half.
// density 2: 3 exp(3x)/(e^3-1). density 3: 1+0.7 cos(2 pi x+1).
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <random>
#include <vector>
#include <algorithm>
using namespace std;
mt19937_64 rng; uniform_real_distribution<double> U; int D,M,bins; double n; vector<double> X;
const double P8=8*acos(-1.);
const double E3=exp(3.)-1, P2=2*acos(-1.);
double F(double x){ if(D==3) return x+.7*(sin(P2*x+1)-sin(1.))/P2; if(D==2) return (exp(3*x)-1)/E3; if(D==0) return x/2+x*x/2;                       // distribution function
  double y=x<.25?x:x>.75?x-.75:0; return x+(1-cos(P8*y))/P8; }
double S(double x){ if(D==3) return x*1.245+1.4*(sin(P2*x+1)-sin(1.))/P2+.1225*(sin(2*P2*x+2)-sin(2.))/P2; if(D==2) return 1.5*(exp(6*x)-1)/E3/E3; if(D==0) return (pow(.5+x,3)-.125)/3;            // integral of f^2
  auto s=[](double y){ return y+2*(1-cos(P8*y))/P8+y/2-sin(2*P8*y)/(4*P8); };
  return x<.25?s(x):x<.75?s(.25)+x-.25:s(.25)+.5+s(x-.75); }
double cnt(double x){ return lower_bound(X.begin(),X.end(),x)-X.begin(); }
double greedy(double a,double b,double na,double nb){
  double l=b-a,Fa=F(a),Fb=F(b),G=Fb-Fa,N=(nb-na)/n,best=0,cut=0,nc=0;
  for(int j=0;j<M;j++){ double x=a+l*U(rng),p=(x-a)/l,c=cnt(x);
    double g=F(x)-Fa-p*G, r=(c-na)/n-p*N-g, d=l*p*(1-p), h=(g*g-r*r)/d; if(h>best){best=h;cut=x;nc=c;} }
  if(best<=0){ bins++; return S(b)-S(a)-G*G/l+(N-G)*(N-G)/l; }
  return greedy(a,cut,na,nc)+greedy(cut,b,nc,nb); }
int main(int c,char**v){ D=atoi(v[1]); M=atoi(v[2]); n=atof(v[3]); int K=atoi(v[4]),R=atoi(v[5]); rng.seed(atoi(v[6]));
  double s=0,t=0; int one=0; X.resize(n);
  for(int i=0;i<R;i++){ for(double&x:X){ double u=U(rng);
      if(D==0) x=(-1+sqrt(1+8*u))/2; else if(D==2) x=log(1+u*E3)/3; else { double a=0,b=1; for(int k=0;k<40;k++){ x=(a+b)/2; (F(x)<u?a:b)=x; } } }
    sort(X.begin(),X.end()); bins=0; double y=0;
    for(int k=0;k<K;k++){ double a=double(k)/K,b=double(k+1)/K; y+=greedy(a,b,k?cnt(a):0,k+1<K?cnt(b):n); }
    y*=pow(n,2./3); s+=y; t+=y*y; one+=bins==1; }
  s/=R; printf("%d,%d,%g,%d,%.4f,%.4f,%.4f\n",D,M,n,K,s,sqrt((t/R-s*s)/R),double(one)/R); }
