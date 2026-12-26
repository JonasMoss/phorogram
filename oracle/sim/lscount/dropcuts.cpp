// By an AI agent, for drop-cuts.md. The solver for the first stage is the one of referee.cpp.
// Local model dS = x dx + dW on [0,L], bins >= delta, cuts on a mesh delta/q. First stage: least squares partition with price rho*Lambda.
// ./dropcuts L log2(1/delta) paths seed rho...     MESH=q in the environment: cuts on a mesh delta/q (default 1)
// Per rho: cuts per length K, groups of cuts per length (cuts closer than .02 are one group), bias;
//  drop: least cost of a sub-partition, f and noise known; rand, grid: the same for uniform random cuts and for equally spaced cuts, as many as there are groups;
//  refit: all cuts kept, heights from a second independent path; second: sub-partition with the best fit to the second path at the best price mu per bin (one mu for all paths), cost of the second path.
// First lines: best dyadic partition (top bin 16) with a price per bin, on the first path of S only, and the best partition of all with cuts at multiples of 1/64.
#include <bits/stdc++.h>
using namespace std; typedef double D;
struct Seg{D lo,hi,v,s,x;int i;};
int N,d=1;D h;
vector<int> solve(const vector<D>&S,D lam){vector<D>V(d+1);vector<int>P(N+1);vector<Seg>F,G;V[0]=0;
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
   D xj=j*h,sj=S[j];for(auto&f:F){D l=xj-f.x,t=sj-f.s;if(t>=f.lo*l&&t<=f.hi*l){D e=f.v-t*t/l;if(e<vj)vj=e,pj=f.i;}}}
  V[j%(d+1)]=vj;P[j]=pj;}
 vector<int>cu;for(int j=N;j>0;j=P[j])cu.push_back(j);cu.push_back(0);reverse(cu.begin(),cu.end());return cu;}
D cost(const vector<int>&c,const vector<D>&W,D*b=0){D B=0,No=0;for(size_t t=1;t<c.size();t++){D l=(c[t]-c[t-1])*h,w=W[c[t]]-W[c[t-1]];B+=l*l*l/12;No+=w*w/l;}if(b)*b=B;return B+No;}
D drop(const vector<int>&c,const vector<D>&W){vector<D>U(c.size(),1e18);U[0]=0;for(size_t j=1;j<c.size();j++)for(int i=j-1;i>=0;i--){D l=(c[j]-c[i])*h,w=W[c[j]]-W[c[i]];if(l>30&&i<(int)j-1)break;U[j]=min(U[j],U[i]+l*l*l/12+w*w/l);}return U.back();}
vector<int> second(const vector<int>&c,const vector<D>&S,D mu){int m=c.size();vector<D>U(m,1e18);vector<int>P(m);U[0]=0;for(int j=1;j<m;j++)for(int i=j-1;i>=0;i--){D l=(c[j]-c[i])*h,s=S[c[j]]-S[c[i]];if(l>30&&i<j-1)break;D v=U[i]+mu-s*s/l;if(v<U[j])U[j]=v,P[j]=i;}
 vector<int>r;for(int j=m-1;j>0;j=P[j])r.push_back(c[j]);r.push_back(0);reverse(r.begin(),r.end());return r;}
int main(int c,char**a){D L=atof(a[1]);int b=atoi(a[2]),R=atoi(a[3]);mt19937_64 g(atoi(a[4]));normal_distribution<D>z;uniform_real_distribution<D>U;
 D delta=pow(2.,-b),La=2*log(1/delta);d=getenv("MESH")?atoi(getenv("MESH")):1;h=delta/d;N=lround(L/h);int K=c-5;vector<D>mus={0,.5,1,2,3,4,5,6,7,8,10,12,14,16,18,20,24};int Q=mus.size();
 vector<vector<vector<D>>>T(K,vector<vector<D>>(6+Q));vector<vector<D>>dy(Q);vector<D>be;
 for(int r=0;r<R;r++){vector<D>S(N+1),W(N+1),S2(N+1),W2(N+1);D sh=sqrt(h);W[0]=S[0]=W2[0]=S2[0]=0;for(int i=1;i<=N;i++){W[i]=W[i-1]+sh*z(g);W2[i]=W2[i-1]+sh*z(g);D x=i*h;S[i]=x*x/2+W[i];S2[i]=x*x/2+W2[i];}
  for(int q=0;q<Q;q++){if(mus[q]<2)continue;D tot=0;function<array<D,2>(int,int)>f=[&](int i,int l)->array<D,2>{D x=l*h,s=S[i+l]-S[i],w=W[i+l]-W[i];array<D,2>o={mus[q]-s*s/x,x*x*x/12+w*w/x};if(l<2||x<=max(delta,1./256))return o;auto u=f(i,l/2),v=f(i+l/2,l/2);if(u[0]+v[0]<o[0])return{u[0]+v[0],u[1]+v[1]};return o;};
   int t=lround(16/h);for(int i=0;i+t<=N;i+=t)tot+=f(i,t)[1];dy[q].push_back(tot/L);}
  {vector<int>e;int G=64*L;for(int i=0;i<=G;i++)e.push_back(lround((D)N*i/G));be.push_back(drop(e,W)/L);}
  for(int k=0;k<K;k++){D lam=atof(a[5+k])*La;auto cu=solve(S,lam);D B;cost(cu,W,&B);int gr=1;for(size_t t=1;t<cu.size();t++)if((cu[t]-cu[t-1])*h>.02)gr++;
   auto&x=T[k];x[0].push_back((cu.size()-1)/L);x[1].push_back(gr/L);x[2].push_back(B/L);x[3].push_back(drop(cu,W)/L);
   D s=0;for(int q=0;q<4;q++){vector<int>e={0,N};for(int i=0;i<gr-1;i++)e.push_back(1+(int)(U(g)*(N-1)));sort(e.begin(),e.end());e.erase(unique(e.begin(),e.end()),e.end());s+=drop(e,W)/L/4;}x[4].push_back(s);
   vector<int>e;for(int i=0;i<=gr;i++)e.push_back(lround((D)N*i/gr));x[5].push_back(drop(e,W)/L);
   for(int q=0;q<Q;q++)x[6+q].push_back((q?cost(second(cu,S2,mus[q]),W2):cost(cu,W2))/L);}}
 auto ms=[&](vector<D>&v){D m=0,s=0;for(D x:v)m+=x/v.size();for(D x:v)s+=(x-m)*(x-m);char o[60];sprintf(o,"%.3f (%.3f)",m,sqrt(s/max<size_t>(1,v.size()-1)/v.size()));return make_pair(m,string(o));};
 printf("log2(1/delta)=%d L=%g paths=%d dyadic:",b,L,R);for(int q=0;q<Q;q++)if(mus[q]>=2)printf(" mu=%g %s",mus[q],ms(dy[q]).second.c_str());printf(" best, cuts at multiples of 1/64: %s\n",ms(be).second.c_str());
 for(int k=0;k<K;k++){auto&x=T[k];int bq=1;for(int q=1;q<Q;q++)if(ms(x[6+q]).first<ms(x[6+bq]).first)bq=q;
  printf("log2(1/delta)=%d mesh=1/%d rho=%s K %s groups %s bias %s drop %s rand %s grid %s refit %s second %s mu=%g\n",b,d,a[5+k],ms(x[0]).second.c_str(),ms(x[1]).second.c_str(),ms(x[2]).second.c_str(),ms(x[3]).second.c_str(),ms(x[4]).second.c_str(),ms(x[5]).second.c_str(),ms(x[6]).second.c_str(),ms(x[6+bq]).second.c_str(),mus[bq]);}}
