// Local model: X(t) = W(t) - t^2/2. The string is the least concave majorant of X.
// A partition costs sum L^3/12 + (dW)^2/L, and a price s per bin. All numbers are per unit length.
// Usage: local R length seed r    (R path points and r cells per unit length, r divides R)
// Allowed edges of the best partition: the places of the maximum and of the minimum of W in each cell of width 1/r.
// Lines, r first:
//         string seed bins bias noise sum(L^2) share of bins shorter than 0.1, 0.3
//         merge  seed s bins bias noise     best partition among the vertices of the string
//         best   seed s bins bias noise     best partition among the allowed edges
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <random>
using namespace std; typedef vector<double> V;
struct Sum{double m=0,b=0,n=0,q=0,a=0,c=0;};
// Edges with index in e. Bins with left end in [3,len-3) are counted.
static Sum total(const V&x,const V&w,const vector<int>&e,double len){Sum S;for(size_t i=0;i+1<e.size();i++){double t=x[e[i]];
  if(t<3||t>=len-3)continue;double L=x[e[i+1]]-t,D=w[e[i+1]]-w[e[i]];S.m++;S.b+=L*L*L/12;S.n+=D*D/L;S.q+=L*L;S.a+=L<.1;S.c+=L<.3;}
  double u=len-6;S.a/=S.m;S.c/=S.m;S.m/=u;S.b/=u;S.n/=u;S.q/=u;return S;}
static vector<int> best(const V&x,const V&w,double s,double B){int n=x.size();V A(n);vector<int>p(n);int lo=0;
  double mx=0;const double*X=&x[0],*Y=&w[0];double*A0=&A[0];static V t;t.resize(n);double*T=&t[0];
  for(int j=1;j<n;j++){while(X[j]-X[lo]>B)lo++;double xj=X[j],yj=Y[j],b=1e300;
    #pragma omp simd reduction(min:b)
    for(int i=lo;i<j;i++){double L=xj-X[i],D=yj-Y[i];T[i]=A0[i]+L*L*L/12+D*D/L;b=T[i]<b?T[i]:b;}
    int k=lo;while(T[k]!=b)k++;A[j]=b+s;p[j]=k;}
  vector<int>e;for(int j=n-1;;j=p[j]){e.push_back(j);if(!j)break;mx=max(mx,x[j]-x[p[j]]);}
  if(mx>.95*B)fprintf(stderr,"longest bin %g near the cap %g\n",mx,B);
  return vector<int>(e.rbegin(),e.rend());}
int main(int c,char**v){int R=atoi(v[1]),len=atoi(v[2]),seed=atoi(v[3]),r=atoi(v[4]);long N=(long)R*len;double d=1./R;
  mt19937_64 g(seed);normal_distribution<double>nd;V W(N+1);W[0]=0;for(long i=0;i<N;i++)W[i+1]=W[i]+sqrt(d)*nd(g);
  vector<long>h;for(long i=0;i<=N;i++){double t=i*d,y=W[i]-t*t/2;while(h.size()>1){long a=h[h.size()-2],b=h.back();
      double ya=W[a]-a*d*a*d/2,yb=W[b]-b*d*b*d/2;if((yb-ya)*(i-b)<=(y-yb)*(b-a))h.pop_back();else break;}h.push_back(i);}
  V x,w;vector<int>e;for(long i:h){e.push_back(x.size());x.push_back(i*d);w.push_back(W[i]);}
  Sum S=total(x,w,e,len);printf("%d string %d %.6f %.6f %.6f %.6f %.5f %.5f\n",r,seed,S.m,S.b,S.n,S.q,S.a,S.c);
  for(double s:{0.,.02,.1,.3}){S=total(x,w,best(x,w,s,15),len);printf("%d merge %d %g %.6f %.6f %.6f\n",r,seed,s,S.m,S.b,S.n);}
  long q=R/r;x={0};w={0};for(long k=0;k<(long)r*len;k++){long a=k*q+1,b=a;for(long i=a;i<=(k+1)*q;i++){if(W[i]>W[a])a=i;if(W[i]<W[b])b=i;}
    if(a>b)swap(a,b);x.push_back(a*d);w.push_back(W[a]);if(b>a){x.push_back(b*d);w.push_back(W[b]);}}
  for(double s:{0.,.003,.01,.02,.03,.04,.1,.3,1.,2.,2.5,3.}){S=total(x,w,best(x,w,s,4.5+3*cbrt(s)),len);printf("%d best %d %g %.6f %.6f %.6f\n",r,seed,s,S.m,S.b,S.n);}
}
