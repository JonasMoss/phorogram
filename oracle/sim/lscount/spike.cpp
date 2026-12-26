// By an AI agent, for drop-cuts.md. fit(), penB() and package() are those of penalty.cpp.
// DYADIC=1 in the environment: the dyadic tree only, on the same samples.
// ./spike n reps seed density     density: 0 = 1/2+x, 2 = .95(1/2+x)+.05 N(.4,.005^2), 3 = .98(1/2+x)+.02 U[.3717,.3767]
// Least bin width 1/n (1/half in a half sample). Prints loss / (n^(-2/3) int (f|f'|)^(2/3)), its standard error (R-1), mean number of bins, samples. For density 3 the jumps do not count in the integral.
#include <bits/stdc++.h>
using namespace std;typedef double D;int den;const D PI=acos(-1.);
const D mu=.4,sg=.005,ua=.3717,ub=.3767;
D p(){return den==2?.05:den==3?.02:0;}
D sF(D x){return den==2?.5*erfc((mu-x)/sg/sqrt(2.)):den==3?min(1.,max(0.,(x-ua)/(ub-ua))):0;}
D F(D x){return (1-p())*(.5*x+.5*x*x)+p()*sF(x);}
D FF(){D q=p(),s=(1-q)*(1-q)*13/12;if(den==2)s+=q*q/(2*sg*sqrt(PI))+2*q*(1-q)*(.5+mu);if(den==3)s+=q*q/(ub-ua)+2*q*(1-q)*(.5+(ua+ub)/2);return s;}
int n;vector<D>c;vector<int>cnt;
D lgc(D N,D k){return lgamma(N+1.)-lgamma(k+1.)-lgamma(N-k+1.);}
D br(int d){return (d-1)+pow(log((D)d),2.5);}
D penM(D M,int d){return lgc(M-1,d-1)+br(d);} // M: number of finest cells
struct R{vector<int>k;D ll;};
R fit(D lam,D w){int K=c.size()-1;vector<D>V(K+1,1e18);vector<int>P(K+1,-1);V[0]=0;vector<int>al;vector<D>val;
 vector<int>kill(K+1,INT_MAX);int nxt=0;
 for(int j=1;j<=K;j++){while(nxt<j&&c[j]-c[nxt]>=w)al.push_back(nxt++);
  D b=1e18;int p=-1;int q=al.size();val.resize(q);for(int a=0;a<q;a++){int i=al[a];D m=cnt[j]-cnt[i];val[a]=V[i]+(m>0?-m*log(m/(n*(c[j]-c[i]))):0);if(val[a]<b)b=val[a],p=i;}
  V[j]=b+lam/2;P[j]=p;
  int s=0;for(int a=0;a<q;a++){int i=al[a];if(kill[i]==INT_MAX&&val[a]>V[j])kill[i]=lower_bound(c.begin(),c.end(),c[j]+w)-c.begin();if(kill[i]>j+1)al[s++]=i;}al.resize(s);}
 R r;for(int j=K;j>0;j=P[j])r.k.push_back(j);r.k.push_back(0);reverse(r.k.begin(),r.k.end());r.ll=-(V[K]-lam/2*(r.k.size()-1));return r;}
R package(D w){int K=c.size()-1;auto g=[&](int i,int j)->D{D m=cnt[j]-cnt[i];return m>0?m*log(m/(n*(c[j]-c[i]))):0;};vector<int>b={0,K};vector<D>inc(K+1,-1e18);auto up=[&](int i,int j){for(int k=i+1;k<j;k++)inc[k]=g(i,k)+g(k,j)-g(i,j);};up(0,K);
 while((int)b.size()<min(100,K)+1){int m=max_element(inc.begin(),inc.end())-inc.begin();if(inc[m]<=0)break;auto it=lower_bound(b.begin(),b.end(),m);int j=*it,i=*(it-1);b.insert(it,m);inc[m]=-1e18;up(i,m);up(m,j);}
 int G=b.size()-1;vector<vector<D>>V(G+1,vector<D>(G+1,-1e18));vector<vector<int>>P(G+1,vector<int>(G+1,-1));V[0][0]=0;for(int d=1;d<=G;d++)for(int j=d;j<=G;j++)for(int i=d-1;i<j;i++)if(c[b[j]]-c[b[i]]>=w&&V[d-1][i]>-1e17){D v=V[d-1][i]+g(b[i],b[j]);if(v>V[d][j])V[d][j]=v,P[d][j]=i;}
 int bd=1;for(int d=1;d<=G;d++)if(V[d][G]-penM(n,d)>V[bd][G]-penM(n,bd))bd=d;R r;r.ll=V[bd][G];for(int d=bd,j=G;d>=0;d--){r.k.push_back(b[j]);if(d)j=P[d][j];}reverse(r.k.begin(),r.k.end());return r;}
vector<D>y,Y1,Y2;
int upto(const vector<D>&v,D t){return t>=1?v.size():t<=0?0:upper_bound(v.begin(),v.end(),t)-v.begin();}
D loss(const vector<D>&t,const vector<D>&v){D s=FF();int a=0;for(size_t i=1;i<t.size();i++){int b=upto(v,t[i]);D w=t[i]-t[i-1],h=(b-a)/((D)v.size()*w);a=b;s+=h*h*w-2*h*(F(t[i])-F(t[i-1]));}return s;}
void use(const vector<D>&v){n=v.size();c={0};cnt={0};for(int i=0;i<n-1;i++)c.push_back(v[i]),cnt.push_back(i+1);c.push_back(1);cnt.push_back(n);}
vector<D> pos(const vector<int>&k){vector<D>t;for(int i:k)t.push_back(c[i]);return t;}
// generic additive dynamic program over given cuts
template<class G>vector<D> dp(const vector<D>&t,G f,D*val=0){int m=t.size();vector<D>V(m,1e18);vector<int>P(m);V[0]=0;for(int j=1;j<m;j++)for(int i=0;i<j;i++){D v=V[i]+f(i,j);if(v<V[j])V[j]=v,P[j]=i;}vector<D>r;for(int j=m-1;j>0;j=P[j])r.push_back(t[j]);r.push_back(0);reverse(r.begin(),r.end());if(val)*val=V[m-1];return r;}
vector<D> pilot(){int G=2048,K=min(4600,8*(int)y.size());vector<D>a(2*K+1,0);int N=y.size();const int B=512;for(int s=0;s<N;s+=B){int m=min(B,N-s);D q[B],c0[B],c1[B];for(int i=0;i<m;i++)q[i]=cos(PI*y[s+i]),c0[i]=1,c1[i]=q[i];for(int k=1;k<=2*K;k++){D z=0;for(int i=0;i<m;i++){z+=c1[i];D c2=2*q[i]*c1[i]-c0[i];c0[i]=c1[i];c1[i]=c2;}a[k]+=z;}}for(auto&t:a)t/=N;
 D bb=1,best=1e18;for(D b=1;b>=max(1./2048,1./N);b/=2){D s=0,u=0,dg=1;for(int k=1;k<=K;k++){D z=PI*k*b,e=exp(-z*z/2);if(e<1e-14)break;s+=2*a[k]*a[k]*e*e;u+=2*a[k]*a[k]*e;dg+=e*(1+a[2*k]);}D q=1+s-2*((D)N*(1+u)-dg)/(N-1);if(q<best)best=q,bb=b;}
 vector<D>t(G+1),Q(G+1),P(G+1);for(int i=0;i<=G;i++){D x=t[i]=(D)i/G;Q[i]=x;P[i]=(D)upto(y,x)/N;for(int k=1;k<=K;k++){D z=PI*k*bb,e=exp(-z*z/2);if(e<1e-14)break;Q[i]+=2*a[k]*e*sin(PI*k*x)/(PI*k);}}
 return dp(t,[&](int i,int j){D m=P[j]-P[i];return m*(m-2*(Q[j]-Q[i]))/(t[j]-t[i]);});}
int main(int a,char**v){int N=atoi(v[1]),reps=atoi(v[2]);mt19937_64 g(atoi(v[3]));den=atoi(v[4]);uniform_real_distribution<D>U;normal_distribution<D>Z;
 D I=0;for(int i=0;i<1000000;i++){D x=(i+.5)/1e6,q=p(),f=(1-q)*(.5+x),d=1-q;if(den==2){D e=q*exp(-(x-mu)*(x-mu)/2/sg/sg)/sg/sqrt(2*PI);f+=e;d-=e*(x-mu)/sg/sg;}I+=pow(f*fabs(d),2./3)/1e6;}D unit=I*pow(N,-2./3);
 map<string,vector<D>>A,Mb;auto add=[&](string s,const vector<D>&t,const vector<D>&w){A[s].push_back(loss(t,w)/unit);Mb[s].push_back(t.size()-1);};
 for(int r=0;r<reps;r++){y.assign(N,0);for(D&x:y){if(U(g)<p())x=den==2?mu+sg*Z(g):ua+(ub-ua)*U(g);else x=(-1+sqrt(1+8*U(g)))/2;}
  Y1.assign(y.begin(),y.begin()+N/2);Y2.assign(y.begin()+N/2,y.end());sort(y.begin(),y.end());sort(Y1.begin(),Y1.end());sort(Y2.begin(),Y2.end());
  // dyadic tree, likelihood, price 6
  {int J=floor(log2(N));int M=1<<J;vector<int>e(M+1);for(int i=0;i<=M;i++)e[i]=upto(y,(D)i/M);vector<D>t={0};
   vector<vector<D>>V(J+1);for(int s=0;s<=J;s++){int w=1<<s;V[s].resize(M/w);for(int i=0;i<M/w;i++){D m=e[(i+1)*w]-e[i*w],o=3-(m>0?m*log(m*M/w/N):0);V[s][i]=s?min(o,V[s-1][2*i]+V[s-1][2*i+1]):o;}}
   function<void(int,int)>w=[&](int s,int i){int q=1<<s;D m=e[(i+1)*q]-e[i*q],o=3-(m>0?m*log(m*M/q/N):0);if(!s||V[s][i]>=o-1e-9*(1+fabs(o)))t.push_back((D)(i+1)*q/M);else w(s-1,2*i),w(s-1,2*i+1);};w(J,0);add("dyadic tree, price 6",t,y);}
  if(getenv("DYADIC"))continue;
  use(y);D ln=log(N),bp=-1e18,ol=1e18;vector<D>bt,ot;for(D m:{1.,1.25,1.375,1.5,1.625,1.75,1.875,2.,2.25,2.5,3.,4.}){R f=fit(m*ln,1./N);auto t=pos(f.k);D q=f.ll-penM(N,t.size()-1),l=loss(t,y);if(q>bp)bp=q,bt=t;if(l<ol)ol=l,ot=t;}
  add("RMG irregular",bt,y);add("oracle over prices",ot,y);R pk=package(1./N);auto pt=pos(pk.k);D pv=pk.ll-penM(N,pt.size()-1);add("RMG irregular, package search",pt,y);
  D eo=1e18,bb=-1e18;vector<D>eq,et;for(int m=1;m<=min(1500.,N/ln);m++){vector<D>t(m+1);for(int i=0;i<=m;i++)t[i]=(D)i/m;D L=0;int q=0;for(int i=1;i<=m;i++){int b=upto(y,t[i]);if(b>q)L+=(b-q)*log((D)(b-q)*m/N);q=b;}D l=loss(t,y);if(l<eo)eo=l,et=t;if(L-br(m)>bb)bb=L-br(m),eq=t;}
  add("equal bins, oracle",et,y);add("equal bins, Birge-Rozenholc",eq,y);add("RMG combined, package search",bb>=pv?eq:pt,y);add("RMG combined, full search",bb>=bp?eq:bt,y);
  // oracle: best partition, cuts at every k-th observation, at most about 10^4
  {int k=max(1,N/10000);vector<D>t={0};for(int i=0;i<N-1;i+=k)t.push_back(y[i]);t.push_back(1);int m=t.size();vector<D>u(m),e(m);for(int i=0;i<m;i++)u[i]=F(t[i]),e[i]=(D)upto(y,t[i])/N;add("oracle, best partition",dp(t,[&](int i,int j){D q=e[j]-e[i];return q*(q-2*(u[j]-u[i]))/(t[j]-t[i]);}),y);}
  add("pilot rule",pilot(),y);
  // two halves
  use(Y1);int H=N/2;D lh=log(H);D gb=-1e18;vector<D>gt;for(D m:{.5,2./3,.8,1.,4./3,2.}){if(m<.6&&N>20000)continue;R f=fit(m*lh,1./H);auto t=pos(f.k);int M=t.size()-1;vector<int>e(M+1),e1(M+1);for(int i=0;i<=M;i++)e[i]=upto(Y2,t[i]),e1[i]=upto(Y1,t[i]);
   D sb=-1e18;vector<D>st;for(D q:{0.,1.,2.,3.,4.,5.,6.,7.,8.,9.,10.,11.,12.,14.,16.,18.,20.,24.,30.}){D val;auto z=dp(t,[&](int i,int j){D k=e[j]-e[i];return q/2-(k>0?k*log(k/(H*(t[j]-t[i]))):0);},&val);int d=z.size()-1;D ll=-(val-q/2*d)-penM(M,d);if(ll>sb)sb=ll,st=z;}
   if(sb>gb)gb=sb,gt=st;
   if(fabs(m-2./3)<.01){add("split, first price 2/3 log n, all cuts",t,Y2);add("split, first price 2/3 log n, penalty",st,Y2);add("split, first price 2/3 log n, penalty, heights from all",st,y);
    auto z=dp(t,[&](int i,int j){D k=(D)(e1[j]-e1[i])/H,u=(D)(e[j]-e[i])/H;return k*(k-2*u)/(t[j]-t[i]);});add("split, first price 2/3 log n, no penalty, heights from all",z,y);
    auto o=dp(t,[&](int i,int j){D k=(D)(upto(y,t[j])-upto(y,t[i]))/N,u=F(t[j])-F(t[i]);return k*(k-2*u)/(t[j]-t[i]);});add("split, first price 2/3 log n, perfect dropping, heights from all",o,y);}}
  add("split, all prices, penalty",gt,Y2);add("split, all prices, penalty, heights from all",gt,y);}
 for(auto&x:A){D m=0,s=0,b=0;for(D z:x.second)m+=z/reps;for(D z:x.second)s+=(z-m)*(z-m);for(D z:Mb[x.first])b+=z/reps;printf("%d,%d,\"%s\",%.3f,%.3f,%.1f,%d\n",N,den,x.first.c_str(),m,sqrt(s/max(1,reps-1)/reps),b,reps);}}
