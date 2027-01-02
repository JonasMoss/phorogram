// Separate pieces of order s (s=1 histogram, s=2 lines), cuts on a grid of G places, exact dynamic programs, samples of size n.
// Usage: ./learn s density n G samples seed.  densities: 0 beta(4,4)  1 .7N(.3,.1)+.3N(.75,.03)  2 kink exp(-4|x-.5|)  3 jump, 1+sin(6x)/2 times 1.8 before .4 and .6 after
// One line per sample and estimator: name, loss, cells.  Estimators:
//  fixed   best knots before the data (f known)      oracle  best knots for the sample (f known)
//  smooth  pilot: smooth spline of order s+1 on m equal cells, m by cross-validation         tree  pilot: dyadic tree, order s+1 in each leaf, price 3*(trace)/n per leaf
//  by-smooth, by-tree   the candidate that is closest to the pilot       fit-t  least squares with price t*s/n per cell       var-t  the same with price t*(trace)/n, which follows the local noise
// The trace of a cell is sum e_k(X_i)^2/n over its basis, plus s/(nh), as if there were one more observation.
#include <bits/stdc++.h>
using namespace std; typedef long double D; typedef vector<D> V;
const int q=8;double gx[8]={.0198550717512319,.101666761293187,.237233795041836,.408282678752175,.591717321247825,.762766204958164,.898333238706813,.980144928248768},
 gw[8]={.0506142681451880,.111190517226687,.156853322938944,.181341891689181,.181341891689181,.156853322938944,.111190517226687,.0506142681451880};
int s,G;
struct T{V a0,a1,a2;};                                              // primitives of g, x g, g^2 on the grid
T prim(const function<double(double)>&g,int H=1){  // H: each grid cell is cut in H parts for the quadrature
 T t{V(G+1,0),V(G+1,0),V(G+1,0)};for(int i=0;i<G;i++){D a=0,b=0,c=0;for(int e=0;e<H;e++)for(int j=0;j<q;j++){D x=(i+(e+gx[j])/H)/G,w=gw[j]/G/H,y=g(x);a+=w*y;b+=w*x*y;c+=w*y*y;}
 t.a0[i+1]=t.a0[i]+a;t.a1[i+1]=t.a1[i]+b;t.a2[i+1]=t.a2[i]+c;}return t;}
struct Cell{double f0,f1;};
inline Cell co(const V&a0,const V&a1,int i,int j){D h=(D)(j-i)/G,M=(D)(i+j)/(2*G),F=a0[j]-a0[i];return{(double)(F/sqrtl(h)),s>1?(double)((a1[j]-a1[i]-M*F)*sqrtl(12/(h*h*h))):0};}
// squared distance from the fit on the cell to the target
inline double dist(const T&g,const V&N0,const V&N1,int i,int j){Cell e=co(N0,N1,i,j),a=co(g.a0,g.a1,i,j);double b=max(0.,(double)(g.a2[j]-g.a2[i])-a.f0*a.f0-a.f1*a.f1),u=e.f0-a.f0,v=e.f1-a.f1;return b+u*u+v*v;}
template<class C>vector<int> dp(C cost){vector<double>B(G+1,1e300);vector<int>p(G+1,0);B[0]=0;for(int j=1;j<=G;j++)for(int i=0;i<j;i++){double c=B[i]+cost(i,j);if(c<B[j]){B[j]=c;p[j]=i;}}
 vector<int>k;for(int j=G;j>0;j=p[j])k.push_back(j);k.push_back(0);reverse(k.begin(),k.end());return k;}
double bs(int o,int k,double x){ // cardinal B-spline of order o with support [k,k+o], on the line
 double u=x-k;if(u<0||u>=o)return 0;if(o==1)return 1;if(o==2)return u<1?u:2-u;if(u<1)return u*u/2;if(u<2)return (-2*u*u+6*u-3)/2;return (3-u)*(3-u)/2;}
function<double(double)> smooth(const vector<double>&X){ // cross-validated spline of order o=s+1 on m equal cells
 int o=s+1;long n=X.size();double best=1e300;vector<double>bc;int bm=1;
 for(double mm=1;mm<=pow(n,1./3)*6+4;mm=max(mm+1,floor(mm*1.15))){int m=mm,N=m+o-1;vector<vector<double>>A(N,vector<double>(o,0)),S(N,vector<double>(o,0));vector<double>b(N,0);
  for(int c=0;c<m;c++)for(int j=0;j<q;j++){double x=c+gx[j],v[3];for(int k=0;k<o;k++)v[k]=bs(o,c-o+1+k,x);for(int k=0;k<o;k++)for(int l=k;l<o;l++)A[c+k][l-k]+=gw[j]/m*v[k]*v[l];}
  for(double t:X){double x=t*m;int c=min(m-1,(int)x);double v[3];for(int k=0;k<o;k++)v[k]=bs(o,c-o+1+k,x);for(int k=0;k<o;k++){b[c+k]+=v[k]/n;for(int l=k;l<o;l++)S[c+k][l-k]+=v[k]*v[l]/n;}}
  vector<vector<double>>R(N,vector<double>(N,0));                     // dense Cholesky inverse, N is small
  for(int i=0;i<N;i++)for(int l=0;l<o&&i+l<N;l++)R[i+l][i]=A[i][l];
  for(int i=0;i<N;i++){for(int j=max(0,i-o+1);j<=i;j++){double z=R[i][j];for(int k=max(0,i-o+1);k<j;k++)z-=R[i][k]*R[j][k];R[i][j]=i==j?sqrt(z):z/R[j][j];}}
  auto solve=[&](vector<double>y){for(int i=0;i<N;i++){for(int k=max(0,i-o+1);k<i;k++)y[i]-=R[i][k]*y[k];y[i]/=R[i][i];}for(int i=N-1;i>=0;i--){for(int k=i+1;k<min(N,i+o);k++)y[i]-=R[k][i]*y[k];y[i]/=R[i][i];}return y;};
  vector<double>c=solve(b);double nn=0,tr=0;for(int i=0;i<N;i++)nn+=c[i]*b[i];
  for(int i=0;i<N;i++){vector<double>e(N,0);e[i]=1;e=solve(e);tr+=e[i]*S[i][0];for(int l=1;l<o&&i+l<N;l++)tr+=2*e[i+l]*S[i][l];}
  double cv=nn-2*(n*nn-tr)/(n-1);if(cv<best){best=cv;bc=c;bm=m;}}
 return [=](double x){double y=x*bm;int c=min(bm-1,(int)y);double z=0;for(int k=0;k<o;k++)z+=bc[c+k]*bs(o,c-o+1+k,y);return z;};}
function<double(double)> tree(const vector<double>&X){ // X sorted. pieces of order o=s+1 on a pruned dyadic tree
 int o=s+1;long n=X.size();struct L{double a,b,c[3];};auto out=make_shared<vector<L>>();
 function<double(double,double,long,long,int,vector<L>&)>go=[&](double a,double b,long i,long j,int d,vector<L>&r){double h=b-a,S[3]={0,0,0},Q=0;
  auto ph=[&](double x,int k){double u=2*(x-a)/h-1;return (k==0?1:k==1?sqrt(3)*u:sqrt(5)*(3*u*u-1)/2)/sqrt(h);};
  for(long t=i;t<j;t++)for(int k=0;k<o;k++){double y=ph(X[t],k);S[k]+=y/n;Q+=y*y/n;}
  double sc=3*(Q+o/(n*h))/n;for(int k=0;k<o;k++)sc-=S[k]*S[k];L me{a,b,{S[0],S[1],S[2]}};if(j-i<2*o||d>20){r={me};return sc;}
  double m=(a+b)/2;long z=lower_bound(X.begin()+i,X.begin()+j,m)-X.begin();vector<L>u,v;double w=go(a,m,i,z,d+1,u)+go(m,b,z,j,d+1,v);
  if(w<sc){u.insert(u.end(),v.begin(),v.end());r=u;return w;}r={me};return sc;};
 go(0,1,0,n,0,*out);
 return [out,o](double x){auto&r=*out;size_t i=upper_bound(r.begin(),r.end(),x,[](double x,const L&l){return x<l.a;})-r.begin();L&l=r[i?i-1:0];double h=l.b-l.a,u=2*(x-l.a)/h-1;
  return (l.c[0]+(o>1?l.c[1]*sqrt(3)*u:0)+(o>2?l.c[2]*sqrt(5)*(3*u*u-1)/2:0))/sqrt(h);};}
int main(int c,char**v){s=atoi(v[1]);int k=atoi(v[2]);long n=atol(v[3]);G=atoi(v[4]);int R=atoi(v[5]);mt19937_64 r(atoi(v[6])+1000*k);
 auto N=[](double x,double m,double d){return exp(-(x-m)*(x-m)/(2*d*d))/d/sqrt(2*M_PI);};
 function<double(double)>f0=[&](double x){return k==0?140*pow(x*(1-x),3):k==1?.7*N(x,.3,.1)+.3*N(x,.75,.03):k==2?exp(-4*fabs(x-.5)):(x<.4?1.8:.6)*(1+.5*sin(6*x));};
 double z=1,top=0;{double a=0;for(int i=0;i<10000;i++)for(int j=0;j<q;j++){double y=f0((i+gx[j])/1e4);a+=gw[j]/1e4*y;top=max(top,y);}z=1/a;top*=1.01*z;}
 auto f=[&](double x){return z*f0(x);};T F=prim(f);V P2(G+1,0);for(int i=0;i<G;i++){D a=0;for(int j=0;j<q;j++){D x=(i+gx[j])/G;a+=gw[j]/G*f(x)*x*x;}P2[i+1]=P2[i]+a;}
 auto fixed=dp([&](int i,int j){Cell a=co(F.a0,F.a1,i,j);double b=a.f0*a.f0+a.f1*a.f1,h=(double)(j-i)/G,M=(i+j)/(2.*G),m0=F.a0[j]-F.a0[i],m1=F.a1[j]-F.a1[i],m2=P2[j]-P2[i];
  double tr=m0/h+(s>1?12/(h*h*h)*(m2-2*M*m1+M*M*m0):0);return max(0.,(double)(F.a2[j]-F.a2[i])-b)+(tr-b)/n;});
 uniform_real_distribution<double>U(0,1);
 for(int t=0;t<R;t++){vector<double>X;while((long)X.size()<n){double x=U(r);if(U(r)*top<f(x))X.push_back(x);}sort(X.begin(),X.end());
  V N0(G+1,0),N1(G+1,0),N2(G+1,0);for(double x:X){int g=min(G-1,(int)(x*G));N0[g+1]+=1.L/n;N1[g+1]+=(D)x/n;N2[g+1]+=(D)x*x/n;}for(int i=0;i<G;i++){N0[i+1]+=N0[i];N1[i+1]+=N1[i];N2[i+1]+=N2[i];}
  auto say=[&](string w,const vector<int>&p){double L=0;for(size_t i=1;i<p.size();i++)L+=dist(F,N0,N1,p[i-1],p[i]);printf("%d %d %ld %s %.6e %d\n",s,k,n,w.c_str(),L,(int)p.size()-1);};
  auto near=[&](const T&g){return dp([&](int i,int j){return dist(g,N0,N1,i,j);});};
  say("fixed",fixed);say("oracle",near(F));
  for(int w=0;w<2;w++){auto g=w?tree(X):smooth(X);string a=w?"tree":"smooth";int H=w?100:1;T Q=prim(g,H);double L=0;  // leaves can be much shorter than a grid cell
   for(int i=0;i<G*H;i++)for(int j=0;j<q;j++){double x=(i+gx[j])/G/H,d=g(x)-f(x);L+=gw[j]/G/H*d*d;}
   printf("%d %d %ld %s %.6e 0\n",s,k,n,a.c_str(),L);say("by-"+a,near(Q));}
  for(double t:{8.,11.,15.,20.,28.,40.,60.}){auto p=dp([&](int i,int j){Cell e=co(N0,N1,i,j);return t*s/n-e.f0*e.f0-e.f1*e.f1;});say("fit-"+to_string((int)t),p);}
  for(double t:{3.,5.,7.,10.,14.,20.,30.}){auto p=dp([&](int i,int j){Cell e=co(N0,N1,i,j);double h=(double)(j-i)/G,M=(i+j)/(2.*G),m0=N0[j]-N0[i],m1=N1[j]-N1[i],m2=N2[j]-N2[i];
   double tr=m0/h+(s>1?12/(h*h*h)*max(0.,m2-2*M*m1+M*M*m0):0)+s/(n*h);return t*tr/n-e.f0*e.f0-e.f1*e.f1;});say("var-"+to_string((int)t),p);}
  fflush(stdout);}}
