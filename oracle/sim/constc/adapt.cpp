// Optimal chains on the meshes 2^-j, j = J0..J1, of ONE Brownian path, by adaptive refinement.
// Bin cost L^3/12 + (dW)^2/L. The path is sampled only near places that a nearly optimal chain can use.
// usage: adapt J0 J1 length seed paths [T A test PF]      (window = [3,length-3])
//   T, A: tolerances (defaults 4, 1; T is halved from level 10 on). A point k is kept if the best chain through k costs at most T 2^{-j/2} more than
//   the optimum, and if k would not be dropped from that chain even after a gain of A 2^{-j/2} in its height.
//   PF: a bin [x,y] is allowed on finer levels if the best chain through it costs at most PF T 2^{-j/2} more (by blocks, default 0.5).
//   test=2: as test=1, and prints the path (for check_small.py).
//   test=1: the whole path is sampled first and every level is also solved with all mesh points (slow, small J1 only).
// output, one line per path and level: see README.md
#include <bits/stdc++.h>
using namespace std; typedef vector<double> V; typedef long long ll;
static const double INF=1e300; static const int BS=16,NW=256;
struct Out{double B=0,Q=0,m=0,tv=0,n=0;double tr[13]={0},len[13]={0},tw=0,sg=0;};
static double cost(double L,double D){return L*L*L/12+D*D/L;}
int main(int c,char**v){int J0=atoi(v[1]),J1=atoi(v[2]),len=atoi(v[3]);ll seed=atoll(v[4]);int paths=atoi(v[5]);
 double T4=c>6?atof(v[6]):4,Aa=c>7?atof(v[7]):1;int test=c>8?atoi(v[8]):0;double PF=c>9?atof(v[9]):.5;
 const double RNG=6; // no bin is longer than this (measured maximum far below)
 for(int pa=0;pa<paths;pa++){mt19937_64 g(seed*1000003ULL+pa);normal_distribution<double>nd;
  double u=ldexp(1.,-J1);ll N=(ll)len<<J1;vector<double>full;
  if(test){full.resize(N+1);full[0]=0;for(ll i=0;i<N;i++)full[i+1]=full[i]+sqrt(u)*nd(g);if(test==2){printf("path");for(double x:full)printf(" %.17g",x);puts("");}}
  vector<ll>P;V W;ll st=1LL<<(J1-J0);
  for(ll i=0;i<=N;i+=st){P.push_back(i);W.push_back(i?(test?full[i]:W.back()+sqrt(st*u)*nd(g)):0);}
  // blocks of BS consecutive points; al[b] = sorted list of the earlier blocks (and b) from which a bin into b may start
  vector<vector<int>>al;vector<int>s;
  auto cut=[&](int n){s.clear();for(int i=0;i<n;i+=BS)s.push_back(i);s.push_back(n);};
  cut(P.size());al.resize(s.size()-1);for(int b=0;b+1<(int)s.size();b++)for(int a=0;a<=b;a++)if((P[s[b]]-P[s[a+1]-1])*u<=RNG)al[b].push_back(a);
 for(int j=J0;j<=J1;j++){double h=ldexp(1.,-j),T=j<10?T4:T4/2;st=1LL<<(J1-j);
   auto solve=[&](const vector<ll>&P,const V&W,vector<vector<int>>&al,const vector<int>&s,bool two,V&A,V&Z,vector<int>&pl,vector<int>&pr){int NB=(int)s.size()-2;
    int n=P.size();V X(n);for(int i=0;i<n;i++)X[i]=P[i]*u;
    A.assign(n,INF);pl.assign(n,-1);A[0]=0;const double*x=X.data(),*w=W.data();double*a=A.data();
    for(int b=0;b<=NB;b++)for(int k=s[b];k<s[b+1];k++){if(!k)continue;double xk=x[k],wk=w[k],best=INF;int bl=0,bh=0;
      for(size_t e=0;e<al[b].size();){int lo=s[al[b][e]],z=al[b][e];while(e<al[b].size()&&al[b][e]==z){z++;e++;}int hi=min(k,s[z]);if(lo>=hi)continue;
       double m=INF;
       #pragma omp simd reduction(min:m)
       for(int i=lo;i<hi;i++){double L=xk-x[i],D=wk-w[i];double t=a[i]+L*L*L*(1./12)+D*D/L;m=t<m?t:m;}
       if(m<best){best=m;bl=lo;bh=hi;}}
      if(best<INF/2){A[k]=best;int q=bh-1;double bb=INF;for(int i=bl;i<bh;i++){double t=a[i]+cost(xk-x[i],wk-w[i]);if(t<bb){bb=t;q=i;}}pl[k]=q;}}
    if(!two)return X;
    Z.assign(n,INF);pr.assign(n,-1);Z[n-1]=0;double*zz=Z.data();vector<vector<int>>ar(NB+1);for(int b=0;b<=NB;b++)for(int q:al[b])ar[q].push_back(b);
    for(int b=NB;b>=0;b--)for(int k=s[b+1]-1;k>=s[b];k--){if(k==n-1)continue;double xk=x[k],wk=w[k],best=INF;int bl=0,bh=0;
      for(size_t e=0;e<ar[b].size();){int lo=max(k+1,s[ar[b][e]]),z=ar[b][e];while(e<ar[b].size()&&ar[b][e]==z){z++;e++;}int hi=s[z];if(lo>=hi)continue;
       double m=INF;
       #pragma omp simd reduction(min:m)
       for(int i=lo;i<hi;i++){double L=x[i]-xk,D=w[i]-wk;double t=zz[i]+L*L*L*(1./12)+D*D/L;m=t<m?t:m;}
       if(m<best){best=m;bl=lo;bh=hi;}}
      if(best<INF/2){Z[k]=best;int q=bl;double bb=INF;for(int i=bl;i<bh;i++){double t=zz[i]+cost(x[i]-xk,w[i]-wk);if(t<bb){bb=t;q=i;}}pr[k]=q;}}
    if(j==J1)return X;
    double O=A[n-1],tol=PF*T*sqrt(h);vector<vector<int>>nw(NB+1);
    // block pairs that a chain with loss <= PF T sqrt(h) can use
    for(int b=0;b<=NB;b++)if(s[b]<s[b+1])for(int q:al[b])if(s[q]<s[q+1]){double m=INF;
      for(int k=s[b];k<s[b+1]&&m>O+tol;k++){double xk=x[k],wk=w[k],zk=zz[k],mm=INF;int hi=min(k,s[q+1]);if(zk>INF/2)continue;
       #pragma omp simd reduction(min:mm)
       for(int i=s[q];i<hi;i++){double L=xk-x[i],D=wk-w[i];double t=a[i]+L*L*L*(1./12)+D*D/L;mm=t<mm?t:mm;}
       m=min(m,mm+zk);}
      if(m<=O+tol||q==b||q==b-1)nw[b].push_back(q);}
    al.swap(nw);return X;};
   V A,Z;vector<int>pl,pr;V X=solve(P,W,al,s,true,A,Z,pl,pr);int n=P.size();
   double ref=-1;if(test){vector<ll>P2;V W2;for(ll i=0;i<=N;i+=st){P2.push_back(i);W2.push_back(full[i]);}vector<int>s2;for(int i=0;i<(int)P2.size();i+=BS)s2.push_back(i);s2.push_back(P2.size());vector<vector<int>>al2(s2.size()-1);
     for(size_t b=0;b+1<s2.size();b++)for(size_t a=0;a<=b;a++)if((P2[s2[b]]-P2[s2[a+1]-1])*u<=RNG)al2[b].push_back(a);V A2,Z2;vector<int>p1,p2;solve(P2,W2,al2,s2,false,A2,Z2,p1,p2);ref=A2.back();}
   vector<int>K;for(int i=n-1;;i=pl[i]){K.push_back(i);if(!i)break;}reverse(K.begin(),K.end());
   Out o;double a=3,e=len-3;double T0=e-a;double ps=0;double lastL[13],has[13]={0};double mxL=0;int prevsg=0;
   for(size_t i=1;i<K.size();i++){double x0=X[K[i-1]],x1=X[K[i]],L=x1-x0,D=W[K[i]]-W[K[i-1]],s=D/L,ov=max(0.,min(x1,e)-max(x0,a))/L;mxL=max(mxL,L);
     o.B+=ov*L*L*L/12;o.Q+=ov*D*s;o.m+=ov;bool in=x0>=a&&x0<e;
     if(i>1&&in){double k=s-ps;o.tv+=fabs(k);int sg=k>0?1:-1;if(prevsg&&sg!=prevsg)o.sg+=1;prevsg=sg;}
     for(int q=0;q<13;q++){double rho=ldexp(1.,-q);if(L>=rho){if(has[q]&&in)o.tr[q]+=fabs(s-lastL[q]);has[q]=1;lastL[q]=s;}else o.len[q]+=ov*L;}
     ps=s;}
   printf("%lld %d %d %d %.12g %.12g %.6g %.10g %.6g",seed,pa,j,n,o.B/T0,o.Q/T0,o.m/T0,o.tv/T0,o.sg/T0);
   for(int q=0;q<13;q++)printf(" %.8g",o.tr[q]/T0);for(int q=0;q<13;q++)printf(" %.6g",o.len[q]/T0);printf(" %.3g",mxL);
   if(test)printf(" | opt %.12g ref %.12g diff %.2g",A[n-1],ref,A[n-1]-ref);puts("");fflush(stdout);
   if(j==J1)break;
   vector<char>kp(n,0);double O=A[n-1],sq=sqrt(h);
   for(int k=0;k<n;k++){if(!k||k==n-1){kp[k]=1;continue;}if(A[k]+Z[k]>O+T*sq)continue;int i=pl[k],q=pr[k];double l=X[k]-X[i],r=X[q]-X[k];
     double D=fabs((W[q]-W[k])/r-(W[k]-W[i])/l)*l*r/(l+r);if(D>l*r/2+Aa*sq)continue;
     // k must not lose, after a gain of A 2^{-j/2} in its height and in those of its neighbours, against another point k' near it between the same neighbours
     double Dn=max(0.,D-Aa*sq),c0=cost(l,W[k]-W[i])+cost(r,W[q]-W[k])-(D*D-Dn*Dn)*(l+r)/(l*r),mm=INF;int lo=max(i+1,k-NW),hi=min(q,k+NW+1);double xi=X[i],wi=W[i],xq=X[q],wq=W[q],s1=(W[k]-wi)/l,s2=(wq-W[k])/r,sl=2*Aa*sq;
     #pragma omp simd reduction(min:mm)
     for(int e=lo;e<hi;e++){double l=X[e]-xi,r=xq-X[e],a=W[e]-wi,b=wq-W[e];double t=(l*l*l+r*r*r)*(1./12)+a*a/l+b*b/r+sl*(fabs(a/l-s1)+fabs(b/r-s2));mm=t<mm?t:mm;}
     if(c0<=mm)kp[k]=1;}
   vector<ll>P2;V W2;auto push=[&](ll p,double w){if(P2.empty()||P2.back()!=p){P2.push_back(p);W2.push_back(w);}};
   for(int k=0;k+1<n;k++){bool adj=P[k+1]-P[k]==st;if(adj&&(kp[k]||kp[k+1])){push(P[k],W[k]);ll mid=P[k]+st/2;push(mid,test?full[mid]:(W[k]+W[k+1])/2+sqrt(h)/2*nd(g));push(P[k+1],W[k+1]);}
     else{if(kp[k])push(P[k],W[k]);}}
   push(P[n-1],W[n-1]);
   // new blocks inherit the allowed pairs of the old blocks they meet
   vector<int>so=s;int no=so.size()-1;cut(P2.size());int nb=s.size()-1;vector<int>p0(nb),p1(nb);
   {auto blk=[&](ll p){int i=upper_bound(P.begin(),P.end(),p)-P.begin()-1;return min(no-1,i/BS);};
    for(int b=0;b<nb;b++){p0[b]=blk(P2[s[b]]);ll p=P2[s[b+1]-1];int i=lower_bound(P.begin(),P.end(),p)-P.begin();p1[b]=min(no-1,i/BS);}}
   vector<int>f0(no,nb),f1(no,-1);for(int b=0;b<nb;b++)for(int q=p0[b];q<=p1[b];q++){f0[q]=min(f0[q],b);f1[q]=max(f1[q],b);}
   vector<vector<int>>na(nb);for(int b=0;b<nb;b++){auto&L=na[b];for(int q=p0[b];q<=p1[b];q++)for(int a:al[q])for(int x=f0[a];x<=min(b,f1[a]);x++)L.push_back(x);
     L.push_back(b);if(b)L.push_back(b-1);sort(L.begin(),L.end());L.erase(unique(L.begin(),L.end()),L.end());}
   al.swap(na);P.swap(P2);W.swap(W2);}}
 return 0;}
