// Checks for oracle/explore/varying-slope.md. Everything lives in cell means on a mesh:
// H_P = projection on step functions, noise xi_i = dW_i/dl, base function g = u + d, d' = e.
// Score of P: |H_P(xi-d)|^2 + kap*( |g-H_P g|^2 + om*|P| ).
#include <bits/stdc++.h>
using namespace std; typedef vector<double> V; typedef vector<int> P;
mt19937_64 R(1); normal_distribution<double> Z;
struct Pr{int M;double dl;V A,G,GG;            // prefix integrals of xi-d, g, g^2
 Pr(const V&x,const V&g,double dl_):M(x.size()),dl(dl_),A(M+1),G(M+1),GG(M+1){for(int i=0;i<M;i++){A[i+1]=A[i]+x[i]*dl;G[i+1]=G[i]+g[i]*dl;GG[i+1]=GG[i]+g[i]*g[i]*dl;}}
 double N(int i,int j)const{double a=A[j]-A[i];return a*a/((j-i)*dl);}
 double B(int i,int j)const{double a=G[j]-G[i];return GG[j]-GG[i]-a*a/((j-i)*dl);}
 double sN(const P&p)const{double s=0;for(size_t k=1;k<p.size();k++)s+=N(p[k-1],p[k]);return s;}
 double sB(const P&p)const{double s=0;for(size_t k=1;k<p.size();k++)s+=B(p[k-1],p[k]);return s;}
 P best(double kap,double om,double hmax=7)const{V f(M+1,1e300);P b(M+1);f[0]=0;int w=hmax/dl;
  for(int j=1;j<=M;j++)for(int i=max(0,j-w);i<j;i++){double c=f[i]+N(i,j)+kap*(B(i,j)+om);if(c<f[j]){f[j]=c;b[j]=i;}}
  P p;for(int j=M;j;j=b[j])p.push_back(j);p.push_back(0);reverse(p.begin(),p.end());return p;}
};
V proj(const P&p,const V&x){V y(x.size());for(size_t k=1;k<p.size();k++){double s=0;for(int i=p[k-1];i<p[k];i++)s+=x[i];for(int i=p[k-1];i<p[k];i++)y[i]=s/(p[k]-p[k-1]);}return y;}
double ip(const V&a,const V&b,double dl){double s=0;for(size_t i=0;i<a.size();i++)s+=a[i]*b[i];return s*dl;}
double d2(const V&a,const V&b,double dl){double s=0;for(size_t i=0;i<a.size();i++)s+=(a[i]-b[i])*(a[i]-b[i]);return s*dl;}
V line(int M,double dl){V u(M);for(int i=0;i<M;i++)u[i]=(i+.5)*dl;return u;}
V prim(const V&e,double dl){V d(e.size());double s=0;for(size_t i=0;i<e.size();i++){d[i]=s+e[i]*dl/2;s+=e[i]*dl;}return d;}
V noise(int M,double dl){V x(M);for(auto&v:x)v=Z(R)/sqrt(dl);return x;}
V add(const V&a,const V&b,double t){V c(a);for(size_t i=0;i<a.size();i++)c[i]+=t*b[i];return c;}
// slope error: kind 0 constant, 1 square wave of period per, 2 independent signs on cells of length per
V slope(int kind,double per,int M,double dl,double ph){V e(M);map<int,int>s;for(int i=0;i<M;i++){double u=(i+.5)*dl+ph*per;int k=floor(u/per);
  if(kind==0)e[i]=1;else if(kind==1)e[i]=fmod(u,per)<per/2?1:-1;else{if(!s.count(k))s[k]=R()%2?1:-1;e[i]=s[k];}}return e;}
int main(int c,char**v){string m=v[1];uniform_real_distribution<double>U;
 if(m=="shrink"){ // Lemma 2: the map keeps the best partition, with the margin
  int bad=0,n=0;double worst=1e9;double dl=1/16.;int M=128;
  for(int r=0;r<400;r++){V e=slope(2,.5,M,dl,U(R));for(auto&x:e)x*=.25*U(R);V d=prim(e,dl),g=add(line(M,dl),d,1),x=noise(M,dl);double th=.5*U(R),om=.02*U(R);
   Pr a(add(x,d,-1),g,dl);P p=a.best(1/(1-th),om);V q=proj(p,add(x,d,-1));V y=add(x,q,-th);Pr b(add(y,d,-1),g,dl);P p2=b.best(1,om);if(p!=p2)bad++;
   V z=add(y,d,-1);double s0=b.sN(p)+b.sB(p)+om*p.size();V q0=proj(p,z);
   for(int k=0;k<60;k++){P t;if(k<30){V e2=slope(2,.5,M,dl,U(R));for(auto&w:e2)w*=.3*U(R);V dd=prim(e2,dl);Pr h(add(z,dd,-1),add(g,dd,1),dl);t=h.best(1,om);}
    else{t=p;int i=R()%(M-1)+1;auto it=lower_bound(t.begin(),t.end(),i);if(it!=t.end()&&*it==i)t.erase(it);else t.insert(it,i);}
    if(t==p)continue;double D=b.sN(t)+b.sB(t)+om*t.size()-s0,E=d2(q0,proj(t,z),dl);n++;worst=min(worst,D-th/5*E);}}
  printf("shrink: best partition changed %d of 400; %d competitors, least D-theta/5*eps^2 = %.3g\n",bad,n,worst);}
 if(m=="edge"){ // Lemma 5: |Q_psi(P)-Q_psi(P')| against l^{3/2} eps
  double dl=1/32.;int M=256;double l=8,mx=0,mb=0,mr=0;int n=0;
  for(int r=0;r<3000;r++){V e=slope(2,.5,M,dl,U(R)),e1=slope(2,pow(2,-2+5*U(R)),M,dl,U(R));double s=.12*pow(U(R),3);for(auto&x:e)x*=.12*U(R);e1=add(e,e1,s);
   V d=prim(e,dl),d1=prim(e1,dl),u=line(M,dl),g=add(u,d,1),x=noise(M,dl),z=add(x,d,-1);
   Pr a(z,g,dl),b(add(x,d1,-1),add(u,d1,1),dl);P p=a.best(1,0),p1=b.best(1,0);if(p==p1)continue;n++;
   double ep=sqrt(d2(proj(p,z),proj(p1,z),dl));P t;set_union(p.begin(),p.end(),p1.begin(),p1.end(),back_inserter(t));double rf=a.sB(t);
   double bb=max(a.sB(p),a.sB(p1))-rf;mb=max(mb,bb/(pow(l,1.5)*ep));
   for(int k=0;k<5;k++){V ps=prim(slope(2,pow(2,-2+5*U(R)),M,dl,U(R)),dl);V gq=add(add(proj(p,g),proj(p1,g),-1),add(proj(p,z),proj(p1,z),-1),1);
     double dq=fabs(ip(ps,gq,dl));mx=max(mx,dq/(pow(l,1.5)*ep));V gt=proj(t,g);mr=max(mr,fabs(ip(ps,add(gt,proj(p,g),-1),dl))/max(1e-12,a.sB(p)-rf));}}
  printf("edge: %d pairs; max b/(l^1.5 eps)=%.3f (proof 52); max |dQ|/(l^1.5 eps)=%.3f; max |dB_psi|/dB=%.3f (proof 1.333)\n",n,mb,mx,mr);}
 if(m=="count"){ // number of bins per length, and short ones, as the mesh gets finer
  double T=16;for(int k=3;k<=9;k++){double dl=pow(2,-k);int M=T/dl,rep=k<8?400:(k==8?120:40);double n=0,n2=0;map<int,double>h;
   for(int r=0;r<rep;r++){V u=line(M,dl);Pr a(noise(M,dl),u,dl);P p=a.best(1,0,5);double q=p.size()-1;n+=q;n2+=q*q;for(size_t i=1;i<p.size();i++)h[(int)floor(log2((p[i]-p[i-1])*dl)+1e-9)]++;}
   n/=rep;n2=sqrt((n2/rep-n*n)/rep);printf("count: mesh 1/%d bins per length %.3f (%.3f); by length 2^j:",1<<k,n/T,n2/T);for(auto&x:h)printf(" %d:%.4f",x.first,x.second/rep/T);puts("");fflush(stdout);}}
 if(m=="excess"){ // X/(eta^2 T), P0 and Pe on the same noise; and E eps / eta
  double dl=1/32.,T=32;int M=T/dl,rep=atoi(v[2]);
  struct S{int k;double per;};vector<S> ss={{0,1},{1,16},{1,8},{1,4},{1,2},{1,1},{1,.5},{2,8},{2,4},{2,2},{2,1},{2,.25}};
  for(double eta:{.1,.05,.025})for(auto s:ss){double a=0,a2=0,ee=0;for(int r=0;r<rep;r++){V e=slope(s.k,s.per,M,dl,U(R));double sg=r%2?eta:-eta;for(auto&x:e)x*=sg;
    V u=line(M,dl),x=noise(M,dl),d=prim(e,dl);Pr A(x,u,dl),B(add(x,d,-1),add(u,d,1),dl);P p=A.best(1,0,6),q=B.best(1,0,6);
    double X=(A.sN(q)+A.sB(q)-A.sN(p)-A.sB(p))/(eta*eta*T);a+=X;a2+=X*X;ee+=sqrt(d2(proj(p,x),proj(q,x),dl))/eta;}
    a/=rep;printf("excess: eta %.3f kind %d period %5.2f  X/(eta^2 T)=%.3f (%.3f)  E eps/eta=%.2f\n",eta,s.k,s.per,a,sqrt((a2/rep-a*a)/rep),ee/rep);fflush(stdout);}}
 if(m=="tie"){ // P(least 5D/eps^2 over one-edge changes and perturbed optima < theta)/theta
  double dl=1/32.;int M=256;vector<double> th={.2,.1,.05,.025};map<double,int>h;int rep=3000;double cnt=0;
  for(int r=0;r<rep;r++){V u=line(M,dl),x=noise(M,dl);Pr a(x,u,dl);P p=a.best(1,0);cnt+=p.size()-1;double s0=a.sN(p)+a.sB(p),mn=9;
   auto go=[&](const P&t){if(t==p)return;double D=a.sN(t)+a.sB(t)-s0,E=d2(proj(p,x),proj(t,x),dl);mn=min(mn,5*D/E);};
   for(int i=1;i<M;i++){P t=p;auto it=lower_bound(t.begin(),t.end(),i);if(*it==i)t.erase(it);else t.insert(it,i);go(t);}
   for(size_t k=1;k+1<p.size();k++)for(int i=p[k-1]+1;i<p[k+1];i++){P t=p;t[k]=i;go(t);}
   for(int k=0;k<20;k++){V e=slope(2,2,M,dl,U(R));for(auto&w:e)w*=.1*U(R);V d=prim(e,dl);go(Pr(add(x,d,-1),add(u,d,1),dl).best(1,0));}
   for(double t:th)if(mn<t)h[t]++;}
  for(double t:th)printf("tie: theta %.3f  P/theta = %.3f  (bound: bins at larger kappa, about %.1f at kappa 1)\n",t,h[t]/double(rep)/t,cnt/rep);}
}
