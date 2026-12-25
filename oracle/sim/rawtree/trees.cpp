// Trees that see only the data, in the local model: S(x) = x^2/2 + W(x) on [0,L].
// In a bin of length l a cut at fraction p has T = S(left) - p S(bin) = -l^2 pq/2 + noise.
// True loss of a bin: l^3/12 + (W increment)^2/l. Only the middle half of [0,L] is scored, each bin by its overlap,
// because the ends are pinned. Prints loss per length with its standard error, and bins per length.
// ./trees cand M L reps seed : M uniform candidates, cut at the largest T^2/(l pq) if it exceeds lambda
// ./trees low M L reps seed : the same candidates, cut at the lowest T if -T > tau (direction known)
// ./trees string r L reps seed : mesh 1/r. The string (greatest convex minorant of S), and trees that cut at
//    the lowest point of S below the chord if -T > tau ("abs"), -T > c sqrt(l) ("ks"), T^2/(l pq) > lambda ("norm").
//    "half": largest T^2/(l pq) over all cuts in the middle half, if > lambda. "mid": the midpoint, if T^2/(l/4) > lambda
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cmath>
#include <map>
#include <random>
#include <vector>
#include <algorithm>
using namespace std;
mt19937_64 rng; normal_distribution<double> N; uniform_real_distribution<double> U;
map<double,double> W; int M; bool low; double lam,LL,nb;
double part(double a,double b,double c){ double o=(min(b,.75*LL)-max(a,.25*LL))/(b-a); if(o<=0) return 0; nb+=o; return o*c; }
double at(double x){ auto r=W.lower_bound(x); if(r->first==x) return r->second;
  auto l=prev(r); double a=l->first,b=r->first,t=(x-a)/(b-a),w=l->second*(1-t)+r->second*t+sqrt((x-a)*(b-x)/(b-a))*N(rng);
  W.emplace_hint(r,x,w); return w; }
double cand(double a,double b){ double l=b-a,wa=at(a),w=at(b)-wa,best=lam,cut=-1;
  if(l>1e-3) for(int j=0;j<M;j++){ double x=a+l*U(rng),p=(x-a)/l,q=1-p,T=at(x)-wa-p*w-l*l*p*q/2,s=low?-T:T*T/(l*p*q); if(s>best){best=s;cut=x;} }
  if(cut<0) return part(a,b,l*l*l/12+w*w/l);
  return cand(a,cut)+cand(cut,b); }
vector<double> S,Z; double h; int kind; double thr;
double leaf(int a,int b){ double l=(b-a)*h,w=Z[b]-Z[a]; return part(a*h,b*h,l*l*l/12+w*w/l); }
double tree(int a,int b){ if(b-a<2) return leaf(a,b);
  if(kind>2){ double l=(b-a)*h,best=thr,d=S[b]-S[a]; int m=(a+b)/2,q=kind==3?(b-a)/4:0,c=-1;
    for(int i=max(a+1,m-q);i<=min(b-1,m+q);i++){ double p=double(i-a)/(b-a),T=S[i]-S[a]-d*p,s=T*T/(l*p*(1-p)); if(s>best){best=s;c=i;} }
    return c<0?leaf(a,b):tree(a,c)+tree(c,b); }
  double d=(S[b]-S[a])/(b-a),lo=0; int c=-1; for(int i=a+1;i<b;i++){ double T=S[i]-S[a]-d*(i-a); if(T<lo){lo=T;c=i;} }
  double l=(b-a)*h,p=double(c-a)/(b-a); bool go=c>0&&(kind==0?-lo>thr:kind==1?-lo>thr*sqrt(l):lo*lo>thr*l*p*(1-p));
  return go?tree(a,c)+tree(c,b):leaf(a,b); }
int main(int c,char**v){ double L=LL=atof(v[3]); int R=atoi(v[4]); rng.seed(atoi(v[5]));
  auto out=[&](const char*n,double par,vector<double>&y,double b){ double s=0,t=0; for(double z:y){s+=z;t+=z*z;} s/=R;
    printf("%s,%s,%g,%.4f,%.4f,%.3f\n",n,v[2],par,s,sqrt((t/R-s*s)/R),2*b/(R*L)); };
  low=!strcmp(v[1],"low"); if(low||!strcmp(v[1],"cand")){ M=atoi(v[2]);
    for(double x:low?vector<double>{.05,.1,.2,.4,.6,.8,1.,1.4}:vector<double>{1.,1.5,2.,2.5,3.,3.5,4.,5.,6.,8.}){ if(!low&&x<2&&M>2) continue; if(!low&&x<3&&M>7) continue; lam=x; nb=0; vector<double> y; 
      for(int i=0;i<R;i++){ W.clear(); W[0]=0; W[L]=sqrt(L)*N(rng); y.push_back(2*cand(0,L)/L); } out(v[1],x,y,nb); } }
  else { int r=atoi(v[2]),n=L*r; h=1./r; S.assign(n+1,0); Z=S; 
    vector<vector<double>> g={{0,.05,.1,.2,.4,.6,1.},{.1,.2,.4,.6,.8,1.},{.5,1,1.5,2,2.5,3,3.5,4,5,6},{4,5,6,7,8,9,10},{1,1.5,2,2.5,3,3.5,4,5}};
    vector<vector<vector<double>>> y(5); vector<vector<double>> b(5); for(int k=0;k<5;k++){ y[k].resize(g[k].size()); b[k].assign(g[k].size(),0);} 
    for(int i=0;i<R;i++){ for(int j=1;j<=n;j++){ Z[j]=Z[j-1]+sqrt(h)*N(rng); double x=j*h; S[j]=x*x/2+Z[j]; }
      for(kind=0;kind<5;kind++) for(size_t j=0;j<g[kind].size();j++){ thr=g[kind][j]; nb=0; y[kind][j].push_back(2*tree(0,n)/L); b[kind][j]+=nb; } }
    const char*nm[]={"abs","ks","norm","half","mid"}; for(int k=0;k<5;k++) for(size_t j=0;j<g[k].size();j++) out(nm[k],g[k][j],y[k][j],b[k][j]); } }
