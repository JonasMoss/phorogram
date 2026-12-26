// By an AI agent, for practical-first-estimate.md. Exponential weights over dyadic trees whose pieces are constants or lines, averaged over shifts of the grid.
// The support is [0,1]. The sample is counted in 2^J cells. The root of a tree covers two units, so a shifted tree is cut off at 0 and 1.
#pragma once
#include <bits/stdc++.h>
using namespace std;typedef double D;
struct Opt{bool bayes=1,mix=1,line=1,exact=0;D al=.9,price=3;int S=16,dm=5;D ps=.5,pl=.25;};
// Prior of a parameter t in [-1,1]: P(|t|<=x) = (1-1/(1+log(1+x/tau)))/Z, symmetric. tau = (n * width)^(-1/2).
struct Prior{D tau,Z;Prior(D t):tau(t){Z=1-1/(1+log1p(1/t));}D cdf(D x)const{D y=.5*(1-1/(1+log1p(fabs(x)/tau)))/Z;return x<0?.5-y:.5+y;}};
const int NG=21;struct Tab{D t[NG],lg[6][32][NG];Tab(){for(int j=0;j<NG;j++)t[j]=-1+(2*j+1.)/NG;for(int d=0;d<6;d++){int m=1<<d;for(int b=0;b<m;b++)for(int j=0;j<NG;j++)lg[d][b][j]=log(1+t[j]*((2*b+1.)/m-1));}}};
static const Tab TB;
// log of the integral of prod (1+t u_b)^(al c_b) over the prior, and the mean of t. u in [-1/hi.., ..], t in [lo,hi]=[-1,1]. d>=0: u_b are the 2^d regular midpoints
inline pair<D,D> integ(const int*c,const D*u,int m,int d,int k,D al,const Prior&pr,bool bayes){
 if(bayes&&k<=40){D v[NG];if(d>=0){fill(v,v+NG,0.);for(int b=0;b<m;b++)if(c[b]){D f=al*c[b];const D*l=TB.lg[d][b];for(int j=0;j<NG;j++)v[j]+=f*l[j];}}else for(int j=0;j<NG;j++){v[j]=0;for(int b=0;b<m;b++)if(c[b])v[j]+=al*c[b]*log(max(1e-12,1+TB.t[j]*u[b]));}
  D mx=*max_element(v,v+NG),s=0,e=0,p0=0;for(int j=0;j<NG;j++){D p1=pr.cdf(-1+2.*(j+1)/NG),w=(p1-p0)*exp(v[j]-mx);p0=p1;s+=w;e+=w*TB.t[j];}return{mx+log(s),e/s};}
 D t=0,h=0;for(int it=0;it<25;it++){D g=0;h=0;for(int b=0;b<m;b++)if(c[b]){D z=u[b]/max(1e-9,1+t*u[b]);g+=c[b]*z;h+=c[b]*z*z;}if(h<=0)break;D s=g/h,nt=min(1.,max(-1.,t+s));if(fabs(nt-t)<1e-7){t=nt;break;}// keep positive
   while(true){bool ok=1;for(int b=0;b<m;b++)if(c[b]&&1+nt*u[b]<=1e-9)ok=0;if(ok)break;nt=(nt+t)/2;}t=nt;}
 D l=0;h=0;for(int b=0;b<m;b++)if(c[b]){D y=1+t*u[b];l+=c[b]*log(y);h+=c[b]*u[b]*u[b]/(y*y);}l*=al;if(!bayes)return{l,t};if(h<=0)return{l,0};
 D sd=1/sqrt(al*h),s=0,e=0;for(int j=-6;j<=6;j++){D a=t+sd*.6*(j-.5),b=t+sd*.6*(j+.5);a=max(a,-1.);b=min(b,1.);if(b<=a)continue;D x=(a+b)/2,z=-l;for(int i=0;i<m;i++)if(c[i])z+=al*c[i]*log(max(1e-12,1+x*u[i]));D w=(pr.cdf(b)-pr.cdf(a))*exp(z);s+=w;e+=w*x;}
 return{l+log(s+1e-300),e/s};}
// A node that is cut off by 0 or 1, with parts r1 and 1-r1: the left share x has density (1-r1)/r1 on [0,r1] and r1/(1-r1) on [r1,1], which has mean r1.
// log of the integral of (x/r1)^(al a) ((1-x)/(1-r1))^(al b), and the mean of x
inline pair<D,D> share(int a,int b,D r1,D al){D A=al*a,B=al*b,h=(A+1)/(A+B+2),sd=sqrt((A+1)*(B+1)/(A+B+3))/(A+B+2),lo=max(0.,h-8*sd),hi=min(1.,h+8*sd),mx=-1e300,s=0,e=0;const int G=48;D v[2*G],x[2*G],w[2*G];int m=0;
 for(int p=0;p<2;p++){D l=max(lo,p?r1:0),r=min(hi,p?1:r1);if(r<=l)continue;for(int i=0;i<G;i++){x[m]=l+(r-l)*(i+.5)/G;w[m]=(r-l)/G*(p?r1/(1-r1):(1-r1)/r1);v[m]=A*log(x[m]/r1)+B*log((1-x[m])/(1-r1));mx=max(mx,v[m++]);}}
 for(int i=0;i<m;i++){D z=w[i]*exp(v[i]-mx);s+=z;e+=z*x[i];}return{mx+log(s),e/s};}
struct Node{float pc,pl,th,dd,lw;};
// q on the 2^J cells (mean heights), averaged over the shifts. cell: counts
inline vector<D> treePilot(const vector<int>&cell,int J,long n,const Opt&o,D*split=0){int M=1<<J,L=J+1;vector<D>q(M,0);vector<vector<int>>C(L+1);vector<vector<Node>>T(L+1);for(int l=0;l<=L;l++)C[l].resize(1<<l),T[l].resize(1<<l);if(split)*split=0;
 D lpc=log(1-o.ps-(o.line?o.pl:0)),lpl=log(o.pl),lps=log(o.ps);if(!o.bayes)lpc=0,lpl=lps=-o.price;else if(!o.line)lpl=-1e300;
 for(int s=0;s<o.S;s++){D fr=o.S==1?0:fmod(s*.6180339887498949+.0,1.);int of=(int)(fr*M);
  fill(C[L].begin(),C[L].end(),0);for(int i=0;i<M;i++)C[L][i+of]=cell[i];for(int l=L-1;l>=0;l--)for(int i=0;i<1<<l;i++)C[l][i]=C[l+1][2*i]+C[l+1][2*i+1];
  auto eff=[&](int l,int i,int&a,int&b){int w=1<<(L-l);a=max(i*w,of);b=min((i+1)*w,of+M);};
  for(int l=L;l>=0;l--)for(int i=0;i<1<<l;i++){Node&N=T[l][i];int a,b;eff(l,i,a,b);if(b<=a){N={0,0,0,0,0};continue;}int k=C[l][i];if(l==L||k<=(o.exact?0:1)||b-a==1){N={1,0,0,0,0};if(l<L){ // one cell or at most one observation: stop, unless a child is off the support
     }continue;}
   int a1,b1,a2,b2;eff(l+1,2*i,a1,b1);eff(l+1,2*i+1,a2,b2);if(b1<=a1){N={0,0,0,-1,T[l+1][2*i+1].lw};continue;}if(b2<=a2){N={0,0,0,1,T[l+1][2*i].lw};continue;}
   bool full=b-a==1<<(L-l);Prior pr(1/sqrt((D)n*(b-a)/M+1));D r1=(D)(b1-a1)/(b-a),r2=1-r1;int cc[2]={C[l+1][2*i],C[l+1][2*i+1]};D uu[2]={2*r2,-2*r1};D dl=1;
   if(!full){D g=max(r1,r2)*2;uu[0]/=g;uu[1]/=g;dl=g;}auto S=integ(cc,uu,2,-1,k,o.al,pr,o.bayes);
   if(!full&&o.bayes){auto Q=share(cc[0],cc[1],r1,o.al);D d2=(Q.second/r1-1)/(2*r2)*dl,mx=max(S.first,Q.first),e1=exp(S.first-mx),e2=exp(Q.first-mx);S={mx+log((e1+e2)/2),(e1*S.second+e2*d2)/(e1+e2)};}
   D x=lps+S.first+T[l+1][2*i].lw+T[l+1][2*i+1].lw,y=-1e300,th=0;
   if(o.line&&b-a>=4&&(k>=3||o.exact)){int d=min(o.dm,L-l),m=1<<d,sh=i<<d;const int*c=&C[l+d][sh];D u[256];int cn[256],mm=0;int dd=d>5?-1:d;if(full){for(int j=0;j<m;j++)cn[j]=c[j],u[j]=(2*j+1.)/m-1;mm=m;}else{dd=-1;for(int j=0;j<m;j++){int p,r;eff(l+d,sh+j,p,r);if(r>p)cn[mm]=c[j],u[mm++]=((D)(p+r)-(a+b))/(b-a);}}
    auto Z=integ(cn,u,mm,dd,k,o.al,pr,o.bayes);y=lpl+Z.first;th=Z.second;}
   D z=lpc,mx=max(x,max(y,z));if(o.mix){D ex=exp(x-mx),ey=exp(y-mx),ez=exp(z-mx),t=ex+ey+ez;N={(float)(ez/t),(float)(ey/t),(float)th,(float)(S.second/dl),(float)(mx+log(t))};}else N={z>=mx?1.f:0.f,z<mx&&y>=mx?1.f:0.f,(float)th,(float)(S.second/dl),(float)mx};}
  if(split)*split+=1-T[0][0].pc-0.;
  // top down: Y = reach times mean mass; A+B*x accumulated line, x in cells
  function<void(int,int,D,D,D)>go=[&](int l,int i,D Y,D A,D B){int a,b;eff(l,i,a,b);if(b<=a)return;Node&N=T[l][i];D w=b-a,H=Y*M/w;A+=H*(N.pc+N.pl);if(N.pl>0){D e=H*N.pl*N.th*2/w;B+=e;A-=e*(a+b)/2;}
   D ps=1-N.pc-N.pl;if(N.dd==1&&N.pc==0&&N.pl==0){int p,r;eff(l+1,2*i+1,p,r);if(r<=p){go(l+1,2*i,Y,A,B);return;}}if(N.dd==-1&&N.pc==0&&N.pl==0){int p,r;eff(l+1,2*i,p,r);if(r<=p){go(l+1,2*i+1,Y,A,B);return;}}
   if(l==L||ps<1e-9){for(int j=a;j<b;j++)q[j-of]+=(A+B*(j+.5))/o.S;return;}
   int a1,b1;eff(l+1,2*i,a1,b1);D r1=(b1-a1)/w,m1=r1*(1+2*(1-r1)*N.dd);go(l+1,2*i,Y*ps*m1,A,B);go(l+1,2*i+1,Y*ps*(1-m1),A,B);};
  go(0,0,1,0,0);}
 if(split)*split/=o.S;return q;}
