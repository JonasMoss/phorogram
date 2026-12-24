// Idealised local model: rate-1 Poisson on [0,KM], W=N-y, target profile phi (small), cost of a bin
// (dW)^2/len + int (phi-mean)^2. Count = observations at which W jumps across the optimal curve.
// Knots: observations (left or right count) and plateau ends. Knots elsewhere in gaps are left out.
// Usage: profiles type M K t R lmax. Plateaus of M expected observations, K of them, step del with
// t = M del^2, R samples, bins of length at most lmax. Used in notes/cantor-densities.md, section 4.
// Build: g++ -O3 -march=native -ffast-math -pthread profiles.cpp -o profiles
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <random>
#include <thread>
#include <algorithm>
using namespace std; typedef double D; typedef vector<D> V;
int type;D del,M;int K; // type 0 stairs, 1 wave, 2 linear with same mean slope, 3 flat pinned at plateau ends
D ph(int j){return type==0? del*(j-K/2.0+.5): type==1? (j%2?del/2:-del/2):0;}
struct P{D y,w,F,G;}; 
void FG(D y,D&F,D&G){ if(type==2){D b=del/M,z=y-K*M/2; F=b*z*z/2; G=b*b*z*z*z/3; return;}
  static thread_local V f,g; static thread_local D key=-1; if(key!=del+1000*type+K*1e6){key=del+1000*type+K*1e6;f.assign(K+1,0);g=f;for(int j=0;j<K;j++){f[j+1]=f[j]+M*ph(j);g[j+1]=g[j]+M*ph(j)*ph(j);}}
  int j=min(K-1,(int)(y/M)); F=f[j]+(y-j*M)*ph(j); G=g[j]+(y-j*M)*ph(j)*ph(j);}
int one(mt19937_64&r,D lmax,D&halfcount){ D T=K*M; exponential_distribution<D> e(1); V o; for(D y=e(r);y<T;y+=e(r))o.push_back(y);
  vector<P> q; int c=0,j=1; auto add=[&](D y,D w){P p;p.y=y;p.w=w;FG(y,p.F,p.G);q.push_back(p);};
  add(0,0); for(D y:o){ while(j<K&&j*M<y){add(j*M,c-j*M);j++;} add(y,c-y);c++;add(y,c-y);} while(j<K){add(j*M,c-j*M);j++;} add(T,c-T);
  int n=q.size(); V Y(n),W(n),F(n),G(n),C(n,1e300); vector<int> pr(n,0); for(int i=0;i<n;i++){Y[i]=q[i].y;W[i]=q[i].w;F[i]=q[i].F;G[i]=q[i].G;}
  C[0]=0; int lo=0; vector<D> buf(n);
  for(int i=1;i<n;i++){ while(Y[i]-Y[lo]>lmax)lo++; D yi=Y[i],wi=W[i],fi=F[i],gi=G[i]; 
    #pragma GCC ivdep
    for(int k=lo;k<i;k++){D h=yi-Y[k];D dw=wi-W[k],df=fi-F[k]; D inv=1/(h+1e-300); D cst=(dw*dw-df*df)*inv+gi-G[k]; buf[k]=C[k]+(h<=0?1e200:cst);}
    D b=1e300;int a=lo; for(int k=lo;k<i;k++) if(buf[k]<b){b=buf[k];a=k;} C[i]=b;pr[i]=a;}
  vector<int> kn; for(int i=n-1;i>0;i=pr[i])kn.push_back(i); kn.push_back(0); reverse(kn.begin(),kn.end());
  int cnt=0; halfcount=0; size_t b=0; int N=0; for(D y:o){ while(b+2<kn.size()&&Y[kn[b+1]]<y)b++; int l=kn[b],u=kn[b+1]; D f,g;FG(y,f,g); D s=(y-Y[l])/(Y[u]-Y[l]); D cur=W[l]+s*(W[u]-W[l])-(f-F[l]-s*(F[u]-F[l])); D w=N-y; if(w<=cur+1e-9&&w+1>=cur-1e-9){ cnt++;} N++; }
  return cnt;}
int main(int c,char**a){type=atoi(a[1]);M=atof(a[2]);K=atoi(a[3]);D t=atof(a[4]);int R=atoi(a[5]);D lm=atof(a[6]);del=sqrt(t/M);int nt=thread::hardware_concurrency();V x(R);
 vector<thread> th; for(int k=0;k<nt;k++)th.emplace_back([&,k]{mt19937_64 r(1234567+k*7919+type*31+(long)(t*1e5)+K);for(int i=k;i<R;i+=nt){D h;
   if(type==3){int s=0;int KK=K; for(int j=0;j<KK;j++){ /* pinned pieces */ exponential_distribution<D> e(1);V o;for(D y=e(r);y<M;y+=e(r))o.push_back(y);D NN=o.size();int N=0;for(D y:o){D cur=y/M*(NN-M),w=N-y;if(w<=cur&&w+1>=cur)s++;N++;}} x[i]=s;}
   else x[i]=one(r,lm,h);}});for(auto&q:th)q.join();
 D m=0,v=0,m4=0;for(D z:x)m+=z/R;for(D z:x){v+=(z-m)*(z-m)/(R-1);} D m3=0;for(D z:x){m4+=pow(z-m,4)/R;m3+=pow(z-m,3)/R;} D T=K*M; printf("type %d M %g K %d t %g: mean/T %.4f var/T %.4f (%.4f) skew %.2f\n",type,M,K,t,m/T,v/T,sqrt((m4-v*v)/R)/T,m3/pow(v,1.5));}
