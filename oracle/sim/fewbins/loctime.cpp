// Modes: price, fixed, ou (first argument). Then as below.
// price: R length seed r1 r2 ...
// fixed: same arguments. Only the curve of price 0, M_s(Z) s^{-5/6} for s = 1e-9..1e-4, and tau down to 4^-9.
// ou: R length seed. X is a stationary Ornstein-Uhlenbeck path (density at 0: pi^{-1/2}) in place of W - curve.
// Price problem and local time on the same Brownian path.
// Bin cost L^3/12 + (dW)^2/L + s. The path has R points per unit. Allowed knots: the places of the maximum and
// the minimum of W in each cell of width 1/r. The extremes are those of the continuous path (bridge maxima, exact law).
// So the first order loss at a kink is absent, and r only limits the clusters.
// Output per r and price s: bins, cost without price, thinning values M_s of the zero sets of W - chord curve,
// for the curve of price 0 (upper bound of Lemma 1) and for the curve of price s (lower bound),
// (both without 3 units at each end) and the kernel density at zero tau^{-1/2} h(X/sqrt tau) for tau = 4^-1..4^-7 for the curve of price s.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <random>
#include <algorithm>
#include <string>
using namespace std; typedef vector<double> V;
static double h(double x){x=fabs(x);return x>8?0:2*(exp(-x*x/2)/sqrt(2*M_PI)-x*0.5*erfc(x/sqrt(2.)));}
static double Mthin(const V&z,double s,double a,double e){ // least sum over bins of |B|^3/12 - sum of gaps^3/12 + s,
  // of the optimal bins the part in [a,e], per unit length (a bin counts in proportion to its length)
  int n=z.size();V G(n,0.),A(n,0.);vector<int>p(n,0);for(int i=1;i<n;i++)G[i]=G[i-1]+pow(z[i]-z[i-1],3)/12;
  for(int j=1;j<n;j++){double b=A[j-1]+s;p[j]=j-1;for(int i=j-2;i>=0;i--){double L=z[j]-z[i],c=L*L*L/12-(G[j]-G[i]);
      if(c>2*s)break;if(A[i]+c+s<b){b=A[i]+c+s;p[j]=i;}}A[j]=b;}
  double t=0;for(int j=n-1;j;j=p[j]){double l=z[j]-z[p[j]],o=min(z[j],e)-max(z[p[j]],a);if(o>0&&l>0)t+=(A[j]-A[p[j]])*o/l;}
  return t/(e-a);}
static int price(int c,char**v){int R=atoi(v[1]),len=atoi(v[2]),seed=atoi(v[3]);long N=(long)R*len;double d=1./R;
  mt19937_64 g(seed);normal_distribution<double>nd;uniform_real_distribution<double>ud;
  V W(N+1),up(N),dn(N);W[0]=0;for(long i=0;i<N;i++){W[i+1]=W[i]+sqrt(d)*nd(g);double a=W[i],b=W[i+1],D=(a-b)*(a-b);
    up[i]=(a+b+sqrt(D-2*d*log(1-ud(g))))/2;dn[i]=(a+b-sqrt(D-2*d*log(1-ud(g))))/2;}
  V S={0,1e-5,1e-4,3e-4,1e-3,3e-3,1e-2,3e-2,1e-1};
  for(int a=4;a<c;a++){int r=atoi(v[a]);long q=R/r;V x{0},y{W[0]};
    for(long k=0;k<(long)r*len;k++){long iu=k*q,il=k*q;for(long i=k*q;i<(k+1)*q;i++){if(up[i]>up[iu])iu=i;if(dn[i]<dn[il])il=i;}
      double tu=(iu+.5)*d,tl=(il+.5)*d;if(iu==il)tl+=.25*d;
      if(tu<tl){x.push_back(tu);y.push_back(up[iu]);x.push_back(tl);y.push_back(dn[il]);}
      else{x.push_back(tl);y.push_back(dn[il]);x.push_back(tu);y.push_back(up[iu]);}}
    x.push_back(len);y.push_back(W[N]);int n=x.size();V Z0;
    for(double s:S){V A(n);vector<int>p(n);A[0]=0;int lo=0;
      for(int j=1;j<n;j++){while(x[j]-x[lo]>4)lo++;double b=1e300,xj=x[j],yj=y[j];const double*X=&x[0],*Y=&y[0],*B=&A[0];
        #pragma omp simd reduction(min:b)
        for(int i=lo;i<j;i++){double L=xj-X[i],D=yj-Y[i];double t=B[i]+L*L*L/12+D*D/L;b=t<b?t:b;}
        int k=j-1;for(int i=j-1;i>=lo;i--){double L=xj-X[i],D=yj-Y[i];if(B[i]+L*L*L/12+D*D/L<=b*(1+1e-14)+1e-300){k=i;break;}}
        A[j]=b+s;p[j]=k;}
      vector<int>K;for(int j=n-1;;j=p[j]){K.push_back(j);if(!j)break;}reverse(K.begin(),K.end());int m=K.size()-1;
      V Z{0};double T[8]={0};size_t e=0;double px=0;
      for(long i=0;i<=N;i++){double t=i*d;while(e+1<K.size()-1&&x[K[e+1]]<=t){e++;Z.push_back(x[K[e]]);px=0;}
        int u=K[e],w=K[e+1];double X=W[i]-(y[u]+(y[w]-y[u])*(t-x[u])/(x[w]-x[u]));
        if(i&&px!=0){if(px*X<=0||exp(-2*px*X/d)>ud(g))Z.push_back(t-.5*d);}px=X;
        if(i%16==0&&t>=3&&t<=len-3)for(int k=1;k<8;k++){double q=pow(2.,k);T[k]+=q*h(X*q);}}
      Z.push_back(len);sort(Z.begin(),Z.end());if(s==0)Z0=Z;
      printf("%d %d %g %.5f %.6f",r,seed,s,m/(double)len,(A[n-1]-m*s)/len);
      if(s>0)printf(" %.6f %.6f",Mthin(Z0,s,3,len-3),Mthin(Z,s,3,len-3));else printf(" 0 0");
      for(int k=1;k<8;k++)printf(" %.4f",T[k]/((len-6.)*R/16+1));puts("");fflush(stdout);}}return 0;}
static int fixedcurve(int c,char**v){int R=atoi(v[1]),len=atoi(v[2]),seed=atoi(v[3]);long N=(long)R*len;double d=1./R;
  mt19937_64 g(seed);normal_distribution<double>nd;uniform_real_distribution<double>ud;
  V W(N+1),up(N),dn(N);W[0]=0;for(long i=0;i<N;i++){W[i+1]=W[i]+sqrt(d)*nd(g);double a=W[i],b=W[i+1],D=(a-b)*(a-b);
    up[i]=(a+b+sqrt(D-2*d*log(1-ud(g))))/2;dn[i]=(a+b-sqrt(D-2*d*log(1-ud(g))))/2;}
  V S={0};
  for(int a=4;a<c;a++){int r=atoi(v[a]);long q=R/r;V x{0},y{W[0]};
    for(long k=0;k<(long)r*len;k++){long iu=k*q,il=k*q;for(long i=k*q;i<(k+1)*q;i++){if(up[i]>up[iu])iu=i;if(dn[i]<dn[il])il=i;}
      double tu=(iu+.5)*d,tl=(il+.5)*d;if(iu==il)tl+=.25*d;
      if(tu<tl){x.push_back(tu);y.push_back(up[iu]);x.push_back(tl);y.push_back(dn[il]);}
      else{x.push_back(tl);y.push_back(dn[il]);x.push_back(tu);y.push_back(up[iu]);}}
    x.push_back(len);y.push_back(W[N]);int n=x.size();V Z0;
    for(double s:S){V A(n);vector<int>p(n);A[0]=0;int lo=0;
      for(int j=1;j<n;j++){while(x[j]-x[lo]>4)lo++;double b=1e300,xj=x[j],yj=y[j];const double*X=&x[0],*Y=&y[0],*B=&A[0];
        #pragma omp simd reduction(min:b)
        for(int i=lo;i<j;i++){double L=xj-X[i],D=yj-Y[i];double t=B[i]+L*L*L/12+D*D/L;b=t<b?t:b;}
        int k=j-1;for(int i=j-1;i>=lo;i--){double L=xj-X[i],D=yj-Y[i];if(B[i]+L*L*L/12+D*D/L<=b*(1+1e-14)+1e-300){k=i;break;}}
        A[j]=b+s;p[j]=k;}
      vector<int>K;for(int j=n-1;;j=p[j]){K.push_back(j);if(!j)break;}reverse(K.begin(),K.end());int m=K.size()-1;
      V Z{0};double T[10]={0};size_t e=0;double px=0;
      for(long i=0;i<=N;i++){double t=i*d;while(e+1<K.size()-1&&x[K[e+1]]<=t){e++;Z.push_back(x[K[e]]);px=0;}
        int u=K[e],w=K[e+1];double X=W[i]-(y[u]+(y[w]-y[u])*(t-x[u])/(x[w]-x[u]));
        if(i&&px!=0){if(px*X<=0||exp(-2*px*X/d)>ud(g))Z.push_back(t-.5*d);}px=X;
        if(i%16==0&&t>=3&&t<=len-3)for(int k=1;k<10;k++){double q=pow(2.,k);T[k]+=q*h(X*q);}}
      Z.push_back(len);sort(Z.begin(),Z.end());if(s==0)Z0=Z;
      printf("%d %d %g %.5f %.6f",r,seed,s,m/(double)len,(A[n-1]-m*s)/len);
      for(double u:{1e-9,1e-8,1e-7,1e-6,1e-5,1e-4})printf(" %.4f",Mthin(Z,u,3,len-3)*pow(u,-5./6));
      for(int k=1;k<10;k++)printf(" %.4f",T[k]/((len-6.)*R/16+1));puts("");fflush(stdout);}}return 0;}
static int ou(int c,char**v){int R=atoi(v[1]),len=atoi(v[2]);long N=(long)R*len;double d=1./R;mt19937_64 g(atoi(v[3]));normal_distribution<double>nd;uniform_real_distribution<double>ud;
 double X=nd(g)*sqrt(.5),T=0;V Z{0};for(long i=0;i<N;i++){double Y=X*(1-d)+sqrt(d)*nd(g);if(X*Y<=0||exp(-2*X*Y/d)>ud(g))Z.push_back((i+.5)*d);X=Y;double t=i*d;if(i%16==0&&t>=3&&t<=len-3)T+=512*h(X*512);}
 Z.push_back(len);printf("%.4f",T/((len-6.)*R/16+1));for(double u:{1e-9,1e-8,1e-7,1e-6,1e-5,1e-4,1e-3,1e-2})printf(" %.4f",Mthin(Z,u,3,len-3)*pow(u,-5./6));puts("");return 0;}
int main(int c,char**v){string m=v[1];v++;c--;return m=="price"?price(c,v):m=="fixed"?fixedcurve(c,v):ou(c,v);}
