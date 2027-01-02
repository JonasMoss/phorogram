// By an AI agent. The first estimate of practical-first-estimate.md: exponential weights over dyadic trees whose pieces are constants or lines, averaged over shifts of the grid.
// The support is [0,1]. The sample is counted in 2^J cells. The root of a tree covers two units, so a shifted tree is cut off at 0 and 1.
#pragma once
#include <bits/stdc++.h>
using namespace std;typedef double D;
// theta0: share of the pseudo-counts. weights: mean over the trees, else the tree with the largest integrated weight. exact: no shortcut for nodes with few observations.
// bayes=0 is another method, maximum likelihood with a price per number. It is used for the dyadic histogram only.
struct Opt{D al=.9,theta0=.01;int S=16;bool weights=1,exact=0,line=1,bayes=1;D price=3;};
// Prior of a number t in [-1,1]: P(|t|<=x) = (1-1/(1+log(1+x/tau)))/Z, symmetric
struct Prior{D tau,Z;Prior(D t=1):tau(t){Z=1-1/(1+log1p(1/t));}D cdf(D x)const{D y=.5*(1-1/(1+log1p(fabs(x)/tau)))/Z;return x<0?.5-y:.5+y;}};
const int NG=61;typedef array<D,NG> Vec;
// lg[d][b]: log(1+t u) for the midpoints u of 2^d blocks, ls[d]: the sum over b, lo and hi: log(1-t) and log(1+t)
struct Tab{Vec t,lg[6][32],ls[6],lo,hi;Tab(){for(int j=0;j<NG;j++){t[j]=-1+(2*j+1.)/NG;lo[j]=log(1-t[j]);hi[j]=log(1+t[j]);for(int d=0;d<6;d++){int m=1<<d;ls[d][j]=0;for(int b=0;b<m;b++)ls[d][j]+=lg[d][b][j]=log(1+t[j]*((2*b+1.)/m-1));}}}Vec prior(const Prior&p)const{Vec w;D a=0;for(int j=0;j<NG;j++){D b=p.cdf(-1+2.*(j+1)/NG);w[j]=b-a;a=b;}return w;}};
static const Tab TB;
inline pair<D,D> sum(const Vec&v,const Vec&w){D mx=*max_element(v.begin(),v.end()),s=0,e=0;for(int j=0;j<NG;j++){D z=w[j]*exp(v[j]-mx);s+=z;e+=z*TB.t[j];}return{mx+log(s),e/s};}
// log of the integral of prod (1+t u_b)^(al c_b) over the prior, and the mean of t. If !bayes: the maximum and its place
inline pair<D,D> integ(const D*c,const D*u,int m,D al,const Prior&pr,bool bayes){D k=0;for(int b=0;b<m;b++)k+=c[b];
 if(bayes&&k<=40){Vec v;for(int j=0;j<NG;j++){v[j]=0;for(int b=0;b<m;b++)if(c[b])v[j]+=al*c[b]*log(max(1e-12,1+TB.t[j]*u[b]));}return sum(v,TB.prior(pr));}
 D t=0,h=0;for(int it=0;it<25;it++){D g=0;h=0;for(int b=0;b<m;b++)if(c[b]){D z=u[b]/max(1e-9,1+t*u[b]);g+=c[b]*z;h+=c[b]*z*z;}if(h<=0)break;D s=g/h,nt=min(1.,max(-1.,t+s));if(fabs(nt-t)<1e-7){t=nt;break;}
   while(true){bool ok=1;for(int b=0;b<m;b++)if(c[b]&&1+nt*u[b]<=1e-9)ok=0;if(ok)break;nt=(nt+t)/2;}t=nt;}
 D l=0;h=0;for(int b=0;b<m;b++)if(c[b]){D y=1+t*u[b];l+=c[b]*log(y);h+=c[b]*u[b]*u[b]/(y*y);}l*=al;if(!bayes)return{l,t};if(h<=0)return{l,0};
 const D st=.35;const int K=14;D sd=1/sqrt(al*h),s=0,e=0;for(int j=-K;j<=K;j++){D a=max(t+sd*st*(j-.5),-1.),b=min(t+sd*st*(j+.5),1.);if(b<=a)continue;D x=(a+b)/2,z=-l;for(int i=0;i<m;i++)if(c[i])z+=al*c[i]*log(max(1e-12,1+x*u[i]));D w=(pr.cdf(b)-pr.cdf(a))*exp(z);s+=w;e+=w*x;}
 return{l+log(s+1e-300),e/s};}
// A node that is cut off by 0 or 1, with parts r1 and 1-r1: the left share x has density (1-r1)/r1 on [0,r1] and r1/(1-r1) on [r1,1], which has mean r1.
// log of the integral of (x/r1)^(al a) ((1-x)/(1-r1))^(al b), and the mean of x
inline pair<D,D> share(D a,D b,D r1,D al){D A=al*a,B=al*b,h=(A+1)/(A+B+2),sd=sqrt((A+1)*(B+1)/(A+B+3))/(A+B+2),lo=max(0.,h-8*sd),hi=min(1.,h+8*sd),mx=-1e300,s=0,e=0;const int G=200;D v[2*G],x[2*G],w[2*G];int m=0;
 for(int p=0;p<2;p++){D l=max(lo,p?r1:0),r=min(hi,p?1:r1);if(r<=l)continue;for(int i=0;i<G;i++){x[m]=l+(r-l)*(i+.5)/G;w[m]=(r-l)/G*(p?r1/(1-r1):(1-r1)/r1);v[m]=A*log(x[m]/r1)+B*log((1-x[m])/(1-r1));mx=max(mx,v[m++]);}}
 for(int i=0;i<m;i++){D z=w[i]*exp(v[i]-mx);s+=z;e+=z*x[i];}return{mx+log(s),e/s};}
// pc, pl: weights of a constant and a line, th: slope of the line, r: share of the left half (0 or 1 if only one half is on the support), lw: log weight of the node
struct Node{float pc,pl,th;double r,lw;};
// Mean of the density under the weights, on the 2^J cells, averaged over the shifts. cell: counts of the n observations. m pseudo-counts are spread evenly over the cells. This estimates f_1.
inline vector<D> mixture(const vector<int>&cell,int J,long n,D m,const Opt&o){int M=1<<J,L=J+1;vector<D>q(M,0);vector<vector<int>>C(L+1);vector<vector<Node>>T(L+1);for(int l=0;l<=L;l++)C[l].resize(1<<l),T[l].resize(1<<l);D N=n+m,pc=m/M;
 D lpc=log(o.line?.25:.5),lpl=o.line?log(.25):-1e300,lps=log(.5);if(!o.bayes)lpc=0,lps=-o.price,lpl=o.line?-o.price:-1e300;
 for(int s=0;s<o.S;s++){int of=(int)(fmod(s*.6180339887498949,1.)*M);
  fill(C[L].begin(),C[L].end(),0);for(int i=0;i<M;i++)C[L][i+of]=cell[i];for(int l=L-1;l>=0;l--)for(int i=0;i<1<<l;i++)C[l][i]=C[l+1][2*i]+C[l+1][2*i+1];
  auto eff=[&](int l,int i,int&a,int&b){int w=1<<(L-l);a=max(i*w,of);b=min((i+1)*w,of+M);return max(0,b-a);};
  for(int l=L;l>=0;l--){int W=1<<(L-l);Prior pf(1/sqrt(N*W/M+1));Vec wf=TB.prior(pf);
   for(int i=0;i<1<<l;i++){Node&A=T[l][i];int a,b,w=eff(l,i,a,b);A={1,0,0,.5,0};if(w<=1)continue;int k=C[l][i];if(!o.exact&&k<=1&&pc*w<=1)continue;int a1,b1,a2,b2,w1=eff(l+1,2*i,a1,b1),w2=eff(l+1,2*i+1,a2,b2);const Node&A1=T[l+1][2*i],&A2=T[l+1][2*i+1];if(!w1){A={0,0,0,0,A2.lw};continue;}if(!w2){A={0,0,0,1,A1.lw};continue;}
    bool full=w==W,grid=full&&o.bayes&&k+pc*w<=40;Prior pr=full?pf:Prior(1/sqrt(N*w/M+1));D c1=C[l+1][2*i]+pc*w1,c2=C[l+1][2*i+1]+pc*w2,r1=(D)w1/w,r2=1-r1;pair<D,D>S;D r;
    if(grid){Vec v;for(int j=0;j<NG;j++)v[j]=o.al*(c1*TB.hi[j]+c2*TB.lo[j]);S=sum(v,wf);r=(1+S.second)/2;}
    else{D g=max(r1,r2),c[2]={c1,c2},u[2]={r2/g,-r1/g};S=integ(c,u,2,o.al,pr,o.bayes);r=r1*(1+S.second*u[0]);if(!full&&o.bayes){auto Q=share(c1,c2,r1,o.al);D mx=max(S.first,Q.first),e1=exp(S.first-mx),e2=exp(Q.first-mx);S.first=mx+log((e1+e2)/2);r=(e1*r+e2*Q.second)/(e1+e2);}}
    D x=lps+S.first+A1.lw+A2.lw,y=-1e300,z=lpc,th=0;
    if(o.line&&w>=4&&(k>=3||pc*w>1||o.exact)){int d=min(5,L-l),B=1<<d,sh=i<<d;const int*c=&C[l+d][sh];pair<D,D>Z;
     if(grid){Vec v;D mu=pc*w/B;for(int j=0;j<NG;j++)v[j]=mu*TB.ls[d][j];for(int e=0;e<B;e++)if(c[e])for(int j=0;j<NG;j++)v[j]+=c[e]*TB.lg[d][e][j];for(D&e:v)e*=o.al;Z=sum(v,wf);}
     else{D u[32],cn[32];int mm=0;for(int e=0;e<B;e++){int p,q;int h=eff(l+d,sh+e,p,q);if(h)cn[mm]=c[e]+pc*h,u[mm++]=((D)(p+q)-(a+b))/w;}Z=integ(cn,u,mm,o.al,pr,o.bayes);}
     y=lpl+Z.first;th=Z.second;}
    D mx=max(x,max(y,z));if(o.weights){D ex=exp(x-mx),ey=exp(y-mx),ez=exp(z-mx),t=ex+ey+ez;A={(float)(ez/t),(float)(ey/t),(float)th,r,mx+log(t)};}else{bool cz=z>=mx,cy=!cz&&y>=mx;A={cz?1.f:0.f,cy?1.f:0.f,(float)th,r,mx};}}}
  // top down: Y = weight of reaching the node times its mean mass. A+B*x is the sum of the pieces above, x in cells
  function<void(int,int,D,D,D)>go=[&](int l,int i,D Y,D A,D B){int a,b,w=eff(l,i,a,b);if(!w)return;const Node&V=T[l][i];D H=Y*M/w;A+=H*(V.pc+V.pl);if(V.pl>0){D e=H*V.pl*V.th*2/w;B+=e;A-=e*(a+b)/2;}
   D ps=max(0.,1-(D)V.pc-V.pl);if(ps<1e-9||w==1){for(int j=a;j<b;j++)q[j-of]+=(A+B*(j+.5))/o.S;return;}
   if(V.r>0)go(l+1,2*i,Y*ps*V.r,A,B);if(V.r<1)go(l+1,2*i+1,Y*ps*(1-V.r),A,B);};
  go(0,0,1,0,0);}
 return q;}
// The first estimate of f: subtract the pseudo-density and clip to [0,cap], cap = twice the largest height with ceil(n^(3/4)) equal bins. y: the sorted sample. clipped: number of cells above the cap
inline vector<D> firstEstimate(const vector<D>&y,const Opt&o,int*clipped=0){long n=y.size();int J=min(20,(int)ceil(log2(n))+1),M=1<<J;vector<int>c(M,0);for(D x:y)c[min(M-1,(int)(x*M))]++;D m=n*o.theta0/(1-o.theta0),th=m/(n+m);auto q=mixture(c,J,n,m,o);
 int k=ceil(pow(n,.75));vector<int>h(k,0);for(D x:y)h[min(k-1,(int)(x*k))]++;D cap=2.*k*(*max_element(h.begin(),h.end()))/n;int z=0;for(D&v:q){v=(v-th)/(1-th);if(v>cap)z++;v=min(cap,max(0.,v));}if(clipped)*clipped=z;return q;}
