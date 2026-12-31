// Bayes risk per unit of length for dY = g dt + dW when g is a random increasing staircase with mean slope 1.
// g(t) = (1-c)t + a*floor(n(t)/s), n a counting process that steps with probability r = c*s/(a*m) in each mesh cell.
// So jumps have size a, and gaps are sums of s geometric times with total mean a/c. s=1 is nearly Poisson.
// "any" = posterior variance of g: no estimator at all can have a smaller mean loss under this prior.
// "hist" = the same plus the squared distance from the posterior mean to the best histogram of the data,
//          with cuts on the mesh: no histogram of the data with cuts on the mesh can have a smaller mean loss.
// "string" = the increasing least squares fit on the same data.
// Usage: ./bayes m L runs seed a s c
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>
using namespace std; typedef vector<double> V;
int main(int n,char**A){int M=atoi(A[1]);double L=atof(A[2]);int runs=atoi(A[3]);mt19937_64 g(atoi(A[4]));double a=atof(A[5]);int s=atoi(A[6]);double c=atof(A[7]);
  double h=1./M,r=c*s/(a*M); int N=int(L*M),D=int(ceil(8*s/a))+2*s,K=2*D+1,LM=9*M; normal_distribution<double> z;uniform_real_distribution<double> u; int B0=10*M,B1=N-10*M;
  double T[3][2]={{0}};
  for(int q=0;q<runs;q++){ vector<int> st(N); V y(N),mu(N),vr(N); int k=int(u(g)*s); int k0=k;
    for(int i=0;i<N;i++){ st[i]=k; y[i]=a*(k/s)+z(g)/sqrt(h); if(u(g)<r)k++; } // y = cell mean of dY without the known line
    auto lev=[&](int i,int d){int x=st[i]+d-D; return a*(x>=0?x/s:-((-x+s-1)/s));};
    vector<float> F((size_t)N*K); V f(K,0.),b(K),e(K); for(int d=0;d<K;d++){int x=k0+d-D; if(x>=0&&x<s)f[d]=1./s;} // the first level is known
    for(int i=0;i<N;i++){ double S=0; for(int d=0;d<K;d++){double x=y[i]-lev(i,d);e[d]=f[d]*exp(-.5*h*x*x);S+=e[d];} for(int d=0;d<K;d++)F[(size_t)i*K+d]=e[d]/=S;
      if(i+1<N){int j=st[i+1]-st[i]; for(int d=0;d<K;d++){int o=d+j; f[d]=(o<K?(1-r)*e[o]:0)+(o>=1&&o-1<K?r*e[o-1]:0);}}}
    fill(b.begin(),b.end(),1.); double any=0;
    for(int i=N-1;i>=0;i--){ double S=0,m=0,v=0; for(int d=0;d<K;d++){double w=F[(size_t)i*K+d]*b[d],x=lev(i,d)-lev(i,D);S+=w;m+=w*x;v+=w*x*x;} m/=S;v=v/S-m*m; mu[i]=m+lev(i,D);vr[i]=v; if(i>=B0&&i<B1)any+=h*v;
      if(i){int j=st[i]-st[i-1]; double Q=0; for(int d=0;d<K;d++){double x=y[i]-lev(i,d);e[d]=b[d]*exp(-.5*h*x*x);} for(int d=0;d<K;d++){int o=d-j; b[d]=(o>=0&&o<K?(1-r)*e[o]:0)+(o+1>=0&&o+1<K?r*e[o+1]:0);Q=max(Q,b[d]);} for(auto&x:b)x/=Q;}}
    // histograms: data including the line
    V Y(N+1,0.),P(N+1,0.),P2(N+1,0.),G(N+1,0.),G2(N+1,0.); for(int i=0;i<N;i++){double t=(1-c)*(i+.5)*h,m=mu[i]+t,tr=a*(st[i]/s)+t,w=(1-c)*(1-c)*h*h/12;Y[i+1]=Y[i]+h*(y[i]+t);P[i+1]=P[i]+h*m;P2[i+1]=P2[i]+h*(m*m+w);G[i+1]=G[i]+h*tr;G2[i+1]=G2[i]+h*(tr*tr+w);}
    V v(N+1,1e300);v[0]=0;vector<int> pr(N+1,0); for(int j=1;j<=N;j++)for(int i=max(0,j-LM);i<j;i++){double E=Y[j]-Y[i],l=(j-i)*h,x=v[i]+(E*E-2*E*(P[j]-P[i]))/l;if(x<v[j]){v[j]=x;pr[j]=i;}}
    auto loss=[&](const vector<int>&C,const V&p,const V&p2){double o=0;for(size_t x=1;x<C.size();x++){double H=(Y[C[x]]-Y[C[x-1]])/((C[x]-C[x-1])*h);int U=max(C[x-1],B0),W=min(C[x],B1);if(W>U)o+=(W-U)*h*H*H-2*H*(p[W]-p[U])+p2[W]-p2[U];}return o;};
    vector<int> C;for(int j=N;j>0;j=pr[j])C.push_back(j);C.push_back(0);reverse(C.begin(),C.end()); double hi=any+loss(C,P,P2);
    vector<int> H;for(int j=0;j<=N;j++){while(H.size()>1){int p=H[H.size()-2],b=H.back();if((Y[b]-Y[p])*(j-b)>=(Y[j]-Y[b])*(b-p))H.pop_back();else break;}H.push_back(j);} double x[3]={any,hi,loss(H,G,G2)};
    for(int i=0;i<3;i++){x[i]/=(B1-B0)*h;T[i][0]+=x[i];T[i][1]+=x[i]*x[i];}}
  printf("%d,%g,%d,%g,%d,%g",M,L,runs,a,s,c);for(auto&t:T){double m=t[0]/runs;printf(",%.4f,%.4f",m,sqrt((t[1]/runs-m*m)/max(1,runs-1)));}puts("");}
