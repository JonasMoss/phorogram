// By an AI agent, for the referee report. Independent of local.cpp.
// Independent exact solver: minimise -sum S(I)^2/|I| + lam*#bins, bins >= d mesh cells. Functional pruning over the level mu, O(N * pieces).
// ./fp L log2(1/delta) q paths seed lam...   mesh = delta/q
// out: per lam: cost, se, B, N, long bins/L, short bins/L (<sig), share of cuts-between-long-bins with r=0,1,>=2 short bins, best pruning of the partition
#include <bits/stdc++.h>
using namespace std; typedef double D;
struct Seg{D lo,hi,v,s,x;int i;};
int main(int c,char**a){D L=atof(a[1]);int b=atoi(a[2]),q=atoi(a[3]),R=atoi(a[4]);mt19937_64 g(atoi(a[5]));normal_distribution<D>z;
 D delta=pow(2.,-b),h=delta/q;int N=lround(L/h),d=q;vector<D>S(N+1),W(N+1);vector<int>P(N+1);int K=c-6;vector<array<D,12>>acc(K);D sig=getenv("SIG")?atof(getenv("SIG")):.1;bool brute=getenv("BRUTE");
 for(int r=0;r<R;r++){D sh=sqrt(h);W[0]=S[0]=0;for(int i=1;i<=N;i++){W[i]=W[i-1]+sh*z(g);D x=i*h;S[i]=x*x/2+W[i];}
  for(int k=0;k<K;k++){D lam=atof(a[6+k]);vector<D>V(d+1);vector<Seg>F,G;D segs=0;V[0]=0; // V ring of d+1
   const D inf=1e300;
   for(int j=1;j<=N;j++){D vj=1e18;int pj=-1;
    if(j>=d){int kk=j-d;D vk=V[kk%(d+1)];
     if(vk<1e17){vk+=lam;D sk=S[kk],xk=kk*h;
      if(F.empty())F.push_back({-1e9,1e9,vk,sk,xk,kk});
      else{bool ch=false;for(auto&f:F){D A=f.v-vk,B=2*(f.s-sk),C=xk-f.x;if(A+f.lo*(B+f.lo*C)>0||A+f.hi*(B+f.hi*C)>0){ch=true;break;}}
       if(ch){G.clear();auto addk=[&](D lo,D hi){if(hi<=lo)return;if(!G.empty()&&G.back().i==kk)G.back().hi=hi;else G.push_back({lo,hi,vk,sk,xk,kk});};
        for(auto&f:F){D A=f.v-vk,B=2*(f.s-sk),C=xk-f.x;D dl=A+f.lo*(B+f.lo*C),dh=A+f.hi*(B+f.hi*C);if(dl<=0&&dh<=0){G.push_back(f);continue;}
         D di=B*B-4*A*C;if(di<=0){addk(f.lo,f.hi);continue;}D s=sqrt(di);D r1=(-B-s)/(2*C),r2=(-B+s)/(2*C);D lo=max(f.lo,r1),hi=min(f.hi,r2);if(hi<=lo){addk(f.lo,f.hi);continue;}
         addk(f.lo,lo);Seg e=f;e.lo=lo;e.hi=hi;G.push_back(e);addk(hi,f.hi);}
        swap(F,G);}}}
     D xj=j*h,sj=S[j];for(auto&f:F){D l=xj-f.x,t=sj-f.s;if(t>=f.lo*l&&t<=f.hi*l){D e=f.v-t*t/l;if(e<vj)vj=e,pj=f.i;}}segs+=F.size();}
    V[j%(d+1)]=vj;P[j]=pj;}
   D val=V[N%(d+1)];
   if(brute){vector<D>U(N+1,1e18);U[0]=0;for(int j=d;j<=N;j++)for(int i=0;i<=j-d;i++){D t=S[j]-S[i];U[j]=min(U[j],U[i]+lam-t*t/((j-i)*h));}fprintf(stderr,"check %.9f %.9f\n",val,U[N]);}
   vector<int>cu;for(int j=N;j>0;j=P[j])cu.push_back(j);cu.push_back(0);reverse(cu.begin(),cu.end());
   auto tc=[&](int i,int j){D l=(j-i)*h,w=W[j]-W[i];return l*l*l/12+w*w/l;};
   D B=0,No=0,nl=0,ns=0;vector<int>run;int cur=0;D Nl=0;for(size_t t=1;t<cu.size();t++){D l=(cu[t]-cu[t-1])*h,w=W[cu[t]]-W[cu[t-1]];B+=l*l*l/12;No+=w*w/l;if(l<sig)ns++,cur++;else{Nl+=w*w/l;if(nl>0)run.push_back(cur);cur=0;nl++;}}
   D r0=0,r1=0,r2=0;for(int x:run)(x==0?r0:x==1?r1:r2)++;
   D pr=NAN;if(cu.size()<20000){vector<D>U(cu.size(),1e18);U[0]=0;for(size_t j=1;j<cu.size();j++)for(int i=j-1;i>=0;i--){if((cu[j]-cu[i])*h>30)break;U[j]=min(U[j],U[i]+tc(cu[i],cu[j]));}pr=U.back()/L;}
   D t=(B+No)/L;auto&x=acc[k];x[0]+=t;x[1]+=t*t;x[2]+=B/L;x[3]+=No/L;x[4]+=nl/L;x[5]+=ns/L;x[6]+=r0;x[7]+=r1;x[8]+=r2;x[9]+=pr;x[10]+=segs/N;x[11]+=Nl/L;}}
 D La=2*log(1/delta);for(int k=0;k<K;k++){auto&x=acc[k];D m=x[0]/R,T=x[6]+x[7]+x[8];printf("b=%d q=%d lam=%s rho=%.2f cost %.3f (%.3f) B %.3f N %.3f (long %.3f) long/L %.3f short/L %.3f r0 %.2f r1 %.2f r2+ %.2f pruned %.3f segs %.1f\n",b,q,a[6+k],atof(a[6+k])/La,m,sqrt(max(0.,x[1]/R-m*m)/max(1,R-1)),x[2]/R,x[3]/R,x[11]/R,x[4]/R,x[5]/R,x[6]/T,x[7]/T,x[8]/T,x[9]/R,x[10]/R);}}
