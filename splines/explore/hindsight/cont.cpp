// Continuous linear splines in the local model g''=1. Loss = |(1-P)g|^2 + |P dW|^2, P = projection on the spline space.
// Eliminating the hat functions from the left gives a state (D, zW, zg) at the last knot and an accumulated cost c:
// with w = (integral of hat dW) and the interpolation error -(x-a)(b-x)/2 of g, whose inner product with a hat is -L^3/24.
// Beam search: at each mesh point keep K states, at most one per box of (fitted noise, fitted bias, D). Every state is the
// exact loss of a real knot set, so the result is an UPPER BOUND for the best loss. mode x: K=all states (exact, tiny problems).
// States are ranked by the expected loss if one more cell of length LF=2 (env LF) followed: this only steers the search.
// Usage: cont R Rmin T seed0 nseeds H K margin box price...   (K=0: keep everything, exact)
// Output: r T seed price K knots/T loss/T maxlen/H, shares of gaps <.05 .1 .2 .5, and optional list of knots with env KN=1
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <random>
#include <algorithm>
#include <cstdint>
using namespace std; typedef vector<double> V;
int main(int c,char**v){double R=atof(v[1]),Rm=atof(v[2]),T=atof(v[3]);int s0=atoi(v[4]),ns=atoi(v[5]);double H=atof(v[6]);int K=atoi(v[7]);
 double mar=atof(v[8]),box=atof(v[9]);double LF=getenv("LF")?atof(getenv("LF")):2,S=.2887*LF,gS=-.789*LF*LF*LF/24;bool kn=getenv("KN");long N=lround(R*T);double d=1/R;
 for(int sd=s0;sd<s0+ns;sd++){mt19937_64 g(sd);normal_distribution<double>nd;V A0(N+1,0.),A1(N+1,0.);
  for(long i=0;i<N;i++){double m=(i+.5)*d,a=sqrt(d)*nd(g),b=sqrt(d*d*d/12)*nd(g);nd(g);A0[i+1]=A0[i]+a;A1[i+1]=A1[i]+b+m*a;if(getenv("PATHOUT"))printf("path %.12g %.12g\n",A0[i+1],A1[i+1]);} // same paths as disc
  for(long q=1;R/q>=Rm-1e-9;q*=2){long M=N/q;double e=d*q;int B=min<long>(M,ceil(H/e));
   for(int a=10;a<c;a++){double pr=atof(v[a]);
    V D{0},Zw{0},Zg{0},C{0};vector<int>par{-1},pos{0};vector<long>st(M+2);st[0]=0;st[1]=1;V f,nD,nw,ng,nC;vector<int>id;
    for(long j=1;j<=M;j++){long lo=max(0L,j-B),a0=st[lo],a1=st[j];long n=a1-a0;
     if((long)f.size()<n){f.resize(2*n);nD.resize(2*n);nw.resize(2*n);ng.resize(2*n);nC.resize(2*n);}
     for(long i=lo;i<j;i++){double L=(j-i)*e,u=A0[j*q]-A0[i*q],wB=(A1[j*q]-A1[i*q]-i*e*u)/L,wA=u-wB,L3=L*L*L/24,L5=pow(L,5)/120+pr;
      for(long k=st[i];k<st[i+1];k++){double Df=D[k]+L/3,zw=Zw[k]+wA,zg=Zg[k]-L3,iD=1/Df,m=L/6*iD;long o=k-a0;
       double cn=C[k]+L5+(zw*zw-zg*zg)*iD,dn=L/3-m*L/6,w=wB-m*zw,h=-L3-m*zg;nC[o]=cn;nD[o]=dn;nw[o]=w;ng[o]=h;f[o]=j==M?cn+(w*w-h*h)/dn:cn+(w*w+S-(h+gS)*(h+gS))/(dn+S);}}
     double best=1e300;for(long o=0;o<n;o++)best=f[o]<best?f[o]:best;
     id.clear();double th=(K&&j<M)?best+mar:(j<M?1e300:best);for(long o=0;o<n;o++)if(f[o]<=th)id.push_back(o);
     if(j==M)id.resize(1);
     else if(K){ // best first, one state per box
      size_t lim=(size_t)K*40;if(id.size()>lim){nth_element(id.begin(),id.begin()+lim,id.end(),[&](int x,int y){return f[x]<f[y];});id.resize(lim);}
      sort(id.begin(),id.end(),[&](int x,int y){return f[x]<f[y];});
      static vector<int64_t>key;key.clear();size_t t=0;for(size_t x=0;x<id.size()&&(int)t<K;x++){int o=id[x];double rD=1/sqrt(nD[o]);
       int64_t h=llround(nw[o]*rD/box)*4000037LL+llround(ng[o]*rD/box)*2003LL+llround(2*log(nD[o])/box/4);
       bool dup=false;for(auto y:key)if(y==h){dup=true;break;}if(dup)continue;key.push_back(h);id[t++]=o;}
      id.resize(t);}
     for(int o:id){D.push_back(nD[o]);Zw.push_back(nw[o]);Zg.push_back(ng[o]);C.push_back(nC[o]+0);par.push_back(a0+o);pos.push_back(j);}
     st[j+1]=D.size();if(j==M){long m=-1,mx=0;int h[4]={0};double F=best;long x=D.size()-1;
      if(kn)printf("knots %g %d %g:",1/e,sd,pr);
      for(;par[x]>=0;x=par[x]){long l=pos[x]-pos[par[x]];m++;mx=max(mx,l);double L=l*e;h[0]+=L<.05;h[1]+=L<.1;h[2]+=L<.2;h[3]+=L<.5;if(kn)printf(" %g",pos[x]*e);}
      if(kn)puts("");double G=m+1;
      printf("%g %g %d %g %d %.6f %.6f %.3f %.4f %.4f %.4f %.4f\n",1/e,T,sd,pr,K,m/T,(F-pr*(m+1))/T,mx*e/H,h[0]/G,h[1]/G,h[2]/G,h[3]/G);}
    }}
   fflush(stdout);}}}
