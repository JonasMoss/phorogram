// Separate lines (s=2): the rule that minimizes |ghat_V - g|^2, where g'' = 0 on [0,eta] and g'' = f'' elsewhere,
// with and without a limit on the cells, and with the limit from the data (Theorem 5 of ../cap.md).
// g++ -O2 -o cap cap.cpp && ./cap 100 > cap.txt
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <random>
#include <functional>
using namespace std; typedef vector<double> V; typedef function<double(double)> Fn;
const int G=800; const double h0=1.0/G;
// integrals of g and x g up to each grid point, and of g^2 in total (3-point Gauss)
struct Int{V a,b;double sq;Int(Fn g):a(G+1,0.),b(G+1,0.),sq(0){const double t[3]={-sqrt(.6),0,sqrt(.6)},c[3]={5./18,8./18,5./18};
  for(int i=0;i<G;i++){a[i+1]=a[i];b[i+1]=b[i];for(int k=0;k<3;k++){double x=(i+.5+.5*t[k])*h0,y=g(x);a[i+1]+=c[k]*h0*y;b[i+1]+=c[k]*h0*x*y;sq+=c[k]*h0*y*y;}}}};
struct Data{V N,M;int n;}; // counts and sums of x up to each grid point
double cost(const Data&D,const Int&g,int i,int j){double h=(j-i)*h0,c=(i+j)*.5*h0,N=(D.N[j]-D.N[i])/D.n,m=(D.M[j]-D.M[i])/D.n-c*N;
  double A=g.a[j]-g.a[i],B=g.b[j]-g.b[i]-c*A;return N*N/h+12*m*m/(h*h*h)-2*(N*A/h+12*m*B/(h*h*h));}
vector<int> best(const Data&D,const Int&g,double w){int W=max(1,min(G,(int)floor(w/h0+1e-9)));V c(G+1,1e300);vector<int>p(G+1,0);c[0]=0;
  for(int j=1;j<=G;j++)for(int i=max(0,j-W);i<j;i++){double v=c[i]+cost(D,g,i,j);if(v<c[j]){c[j]=v;p[j]=i;}}
  vector<int>r;for(int j=G;j>0;j=p[j])r.push_back(j);r.push_back(0);return r;}
double loss(const Data&D,const Int&f,const vector<int>&r){double s=f.sq;for(size_t k=0;k+1<r.size();k++)s+=cost(D,f,r[k+1],r[k]);return s;}
// min_u |e-u|^2 + w^4 |u''|^2 on a grid of m points
double kap2(const V&e,double w){int m=e.size();double lam=pow(w*m,4);vector<V>A(m,V(3,0.)); // A[i][k]=entry (i,i-k)
  for(int i=0;i<m;i++)A[i][0]=1;const double d[3]={1,-2,1};
  for(int i=0;i+2<m;i++)for(int a=0;a<3;a++)for(int b=0;b<=a;b++)A[i+a][a-b]+=lam*d[a]*d[b];
  V y=e;for(int i=0;i<m;i++){for(int k=2;k>=0;k--){if(i-k<0)continue;double s=A[i][k];for(int l=k+1;l<=2;l++)if(i-l>=0)s-=A[i][l]*A[i-k][l-k];A[i][k]=k?s/A[i-k][0]:sqrt(s);}
    for(int k=1;k<=2;k++)if(i-k>=0)y[i]-=A[i][k]*y[i-k];y[i]/=A[i][0];}
  for(int i=m-1;i>=0;i--){for(int k=1;k<=2;k++)if(i+k<m)y[i]-=A[i+k][k]*y[i+k];y[i]/=A[i][0];}
  double s=0;for(int i=0;i<m;i++)s+=e[i]*(e[i]-y[i]);return s/m;}
int main(int c,char**v){int R=c>1?atoi(v[1]):20;
 printf("Loss of the rule / loss of the oracle (ratio of means). g''=0 on [0,eta], eta=n^-0.08. Caps in units n^-1/5. In brackets the standard error of the rule, in the same units.\n");
 for(int d=0;d<2;d++){Fn f=d?Fn([](double x){return 1+.5*cos(2*M_PI*x);}):Fn([](double x){return 3*x*x;});
  Fn f1=d?Fn([](double x){return -M_PI*sin(2*M_PI*x);}):Fn([](double x){return 6*x;});
  for(int n:{10000,100000,1000000}){double eta=pow(n,-.08),eps=pow(n,-.2);mt19937_64 rng(7+n+d);uniform_real_distribution<double>U;
   Fn g=[&](double x){return x<eta?f(eta)+f1(eta)*(x-eta):f(x);};Int If(f),Ig(g);
   const double caps[5]={1,2,4,8,1/eps};double S[5]={0},S2[5]={0},L0=0,LD=0,LR=0,bs=0,LT=0;
   for(int r=0;r<R;r++){V X(n);for(double&x:X){if(!d)x=cbrt(U(rng));else do x=U(rng);while(U(rng)*1.5>f(x));}
    Data D;D.n=n;D.N.assign(G+1,0.);D.M=D.N;for(double x:X){int i=min(G-1,(int)(x*G));D.N[i+1]++;D.M[i+1]+=x;}
    for(int i=0;i<G;i++){D.N[i+1]+=D.N[i];D.M[i+1]+=D.M[i];}
    double o=loss(D,If,best(D,If,1));L0+=o;
    for(int k=0;k<5;k++){double l=loss(D,If,best(D,Ig,caps[k]*eps));S[k]+=l;S2[k]+=l*l;}
    // reference pilot: separate quadratics on q equal cells, leave-one-out cross-validation
    double bc=1e300;int bq=1;V bm;for(int q=1;q<=64;q*=2){V m(3*q,0.),s2(3*q,0.);for(double x:X){int i=min(q-1,(int)(x*q));double t=2*(x*q-i)-1,sq=sqrt((double)q);
       double p[3]={sq,sq*sqrt(3.)*t,sq*sqrt(5.)*(1.5*t*t-.5)};for(int k=0;k<3;k++){m[3*i+k]+=p[k];s2[3*i+k]+=p[k]*p[k];}}
      double cv=0;for(int k=0;k<3*q;k++)cv+=m[k]*m[k]/n/n-2*(m[k]*m[k]-s2[k])/n/(n-1.);if(cv<bc){bc=cv;bq=q;bm=m;}}
    Fn g0=[&](double x){int i=min(bq-1,(int)(x*bq));double t=2*(x*bq-i)-1,sq=sqrt((double)bq);return sq*(bm[3*i]+bm[3*i+1]*sqrt(3.)*t+bm[3*i+2]*sqrt(5.)*(1.5*t*t-.5))/n;};
    V e(200);for(int i=0;i<200;i++){double x=(i+.5)/200;e[i]=g(x)-g0(x);}
    double b=1;for(double B=2;2*B*eps<=1;B*=2)if(B*sqrt(kap2(e,2*B*eps))<=eps*eps)b=B;bs+=b; // cap 2*b*eps
    LD+=loss(D,If,best(D,Ig,2*b*eps));Int I0(g0);LR+=loss(D,If,best(D,I0,1));
    // the same cap for the true derivative
    for(int i=0;i<200;i++){double x=(i+.5)/200;e[i]=f(x)-g0(x);}b=1;for(double B=2;2*B*eps<=1;B*=2)if(B*sqrt(kap2(e,2*B*eps))<=eps*eps)b=B;LT+=b;}
   printf("f=%s n=%d eta=%.2f:",d?"1+cos(2 pi x)/2":"3x^2",n,eta);for(int k=0;k<5;k++)printf(k<4?" cap %g: %.2f (%.2f);":" no cap (=%.0f): %.2f (%.2f);",caps[k],S[k]/L0,sqrt((S2[k]/R-S[k]*S[k]/R/R)/R)/(L0/R));
   printf(" cap from data: %.2f (mean beta %.2f; with the true f'' %.2f); reference pilot, no cap: %.2f\n",LD/L0,bs/R,LT/R,LR/L0);fflush(stdout);}}
}
