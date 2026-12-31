// Rules in the local model dY = g(t)dt + dW on [0,L], g increasing with mean slope 1.
// Truth g: 0 = the line t, 1 = stairs (a jump of size a every a units, random phase),
// 2 = random stairs (jumps of size a at the points of a Poisson process of rate 1/a, moved to the mesh).
// Data on a mesh of 1/m. Loss of int(H-g)^2 per unit of length, scored on the middle.
// Usage: ./local m L runs seed truth a what     what = letters: o m p k w i s (see below)
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <random>
#include <string>
#include <vector>
using namespace std; typedef vector<double> V; typedef vector<int> I;
int N,M,LM; double h,L; V S,G,G2; // prefix sums of data, truth, squared truth (per cell integral)
double inner(const I&c){ // loss of the partition c on the middle, per unit of length
  double A=10,B=L-10,s=0; for(size_t b=1;b<c.size();b++){double l=(c[b]-c[b-1])*h,H=(S[c[b]]-S[c[b-1]])/l;
    int u=max(c[b-1],int(A*M)),v=min(c[b],int(B*M)); if(v<=u)continue; s+=(v-u)*h*H*H-2*H*(G[v]-G[u])+G2[v]-G2[u];}
  return s/(B-A);}
double bins(const I&c){int k=0;for(int x:c)if(x>10*M&&x<(L-10)*M)k++;return k/(L-20);}
// best partition for a pilot with prefix integral P, price lam per bin, cuts from list X (all mesh points if empty)
I best(const V&P,double lam,const I&X0){I X=X0; if(X.empty()){X.resize(N+1);for(int i=0;i<=N;i++)X[i]=i;}
  int K=X.size(); V v(K,1e300); I q(K,0); v[0]=0;
  for(int j=1;j<K;j++){double Sj=S[X[j]],Pj=P[X[j]];
    for(int i=j-1;i>=0;i--){int d=X[j]-X[i]; if(d>LM&&i<j-1)break; double l=d*h,D=Sj-S[X[i]],c=v[i]+(D*D-2*D*(Pj-P[X[i]]))/l+lam; if(c<v[j]){v[j]=c;q[j]=i;}}}
  I c; for(int j=K-1;j>0;j=q[j])c.push_back(X[j]); c.push_back(0); reverse(c.begin(),c.end()); return c;}
// the same over partitions with increasing heights
I mono(const V&P,double lam){ vector<vector<pair<double,int>>> R(N+1); vector<vector<double>> T(N+1); vector<vector<int>> Q(N+1),Pm(N+1);
  // R[i]: (height, start) of bins ending in i sorted by height, T: prefix minima, Pm: their start
  for(int j=1;j<=N;j++){ int lo=max(0,j-LM); vector<pair<double,int>> r; V val(j-lo); I pre(j-lo);
    for(int i=lo;i<j;i++){double l=(j-i)*h,D=S[j]-S[i],H=D/l,c=(D*D-2*D*(P[j]-P[i]))/l+lam;
      if(i==0){val[i-lo]=c;pre[i-lo]=-1;}
      else{ auto&A=R[i]; int k=upper_bound(A.begin(),A.end(),make_pair(H,1<<30))-A.begin(); if(k==0){val[i-lo]=1e300;pre[i-lo]=-1;} else {val[i-lo]=c+T[i][k-1];pre[i-lo]=Pm[i][k-1];}}
      r.push_back({H,i});}
    sort(r.begin(),r.end()); T[j].resize(r.size());Pm[j].resize(r.size()); double m=1e301;int a=-1;
    for(size_t k=0;k<r.size();k++){double x=val[r[k].second-lo]; if(x<m){m=x;a=r[k].second;}T[j][k]=m;Pm[j][k]=a;}
    R[j]=r; Q[j]=pre; }
  I c{N}; int j=N,i=Pm[N].back(); while(1){c.push_back(i); if(i==0)break; int p=Q[j][i-max(0,j-LM)]; j=i;i=p;} reverse(c.begin(),c.end()); return c;}
I hull(){I c; for(int j=0;j<=N;j++){while(c.size()>1){int a=c[c.size()-2],b=c.back(); if((S[b]-S[a])*(j-b)>=(S[j]-S[b])*(b-a))c.pop_back(); else break;}c.push_back(j);}return c;}
V chords(const I&c,int k){ // lines through the slopes over k neighbouring pieces, at their middles
  int J=c.size()-1; V x,y; for(int i=0;i+k<=J;i++){x.push_back((c[i]+c[i+k])*h/2);y.push_back((S[c[i+k]]-S[c[i]])/((c[i+k]-c[i])*h));}
  V P(N+1,0.); size_t b=0; for(int i=0;i<N;i++){double t=(i+.5)*h; while(b+2<x.size()&&x[b+1]<t)b++; double p=x.size()<2?y[0]:y[b]+(y[b+1]-y[b])*(t-x[b])/(x[b+1]-x[b]); P[i+1]=P[i]+p*h;} return P;}
V line(double K){ // moving least squares line on a window of length K, value in the middle
  int w=max(1,int(K*M/2)); V T(N+1,0.),P(N+1,0.); for(int i=0;i<N;i++)T[i+1]=T[i]+(i+.5)*h*(S[i+1]-S[i]);
  for(int i=0;i<N;i++){int c=min(max(i,w),N-1-w),a=c-w,b=c+w+1;double l=(b-a)*h,mid=(a+b)*h/2,D=S[b]-S[a],sl=(T[b]-T[a]-mid*D)*12/(l*l*l),t=(i+.5)*h;P[i+1]=P[i]+h*(D/l+sl*(t-mid));} return P;}
map<string,array<double,4>> R; vector<string> ord;
void rec(string s,const I&c){ if(!R.count(s))ord.push_back(s); double x=inner(c); auto&r=R[s]; r[0]++;r[1]+=x;r[2]+=x*x;r[3]+=bins(c);}
int main(int n,char**a){ M=atoi(a[1]);L=atof(a[2]);int runs=atoi(a[3]);mt19937_64 g(atoi(a[4]));int tr=atoi(a[5]);double A=atof(a[6]);const char*w=a[7];
  h=1./M;N=int(L*M);LM=9*M; normal_distribution<double> z; uniform_real_distribution<double> u;
  for(int r=0;r<runs;r++){ S.assign(N+1,0);G=G2=S; double ph=u(g)*A,lev=0;
    for(int i=0;i<N;i++){double t=i*h,m,v=0; if(tr==0){m=t+h/2;v=h*h/12;}
      else if(tr==1)m=A*floor((t+ph)/A)-ph+A/2; else {double p=h/A; while(u(g)<p){lev+=A;p=0;} m=lev;}
      G[i+1]=G[i]+h*m;G2[i+1]=G2[i]+h*(m*m+v);S[i+1]=S[i]+h*m+sqrt(h)*z(g);}
    I H=hull(); rec("string",H); char s[60];
    if(strchr(w,'o'))rec("oracle",best(G,0,{}));
    if(strchr(w,'p'))rec("oracle, cuts from the string",best(G,0,H));
    if(strchr(w,'m'))rec("oracle, increasing heights",mono(G,0));
    if(strchr(w,'s')){I c{0};for(size_t i=0;i+1<H.size();i++){int x=(H[i]+H[i+1])/2;if(x>c.back())c.push_back(x);}if(c.back()<N)c.push_back(N);rec("middles of the string's pieces",c);}
    if(strchr(w,'k'))for(int k:{1,2,4,8,16}){sprintf(s,"chords over %d",k);rec(s,best(chords(H,k),0,{}));}
    if(strchr(w,'w'))for(double K:{1.,1.5,2.,3.,4.,6.,8.,12.,16.,32.,64.}){sprintf(s,"line on window %g",K);rec(s,best(line(K),0,{}));}
    if(strchr(w,'i'))for(double l:{0.,.1,.25,.5,1.,2.}){sprintf(s,"increasing fit, price %g",l);rec(s,mono(S,l));}
  }
  for(auto&s:ord){auto&r=R[s];double m=r[1]/r[0];printf("%d,%g,%d,%d,%g,\"%s\",%.4f,%.4f,%.3f\n",M,L,runs,tr,A,s.c_str(),m,sqrt((r[2]/r[0]-m*m)/max(1.,r[0]-1)),r[3]/r[0]);}
}
