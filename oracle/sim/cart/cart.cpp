// Trees grown from the data as in CART, then pruned. Local model: S(x) = x^2/2 + W(x) on [0,L], mesh 1/r.
// In a bin of length l a cut at fraction p has the empirical gain T^2/(l pq), T = S(left) - p S(bin).
// True loss of a bin: l^3/12 + (W increment)^2/l. Trees are optimized on all of [0,L], and the middle half is scored.
// ./cart r L reps seed rule...   rules: all:D (every cut that leaves bins >= D/r cells... D in mesh cells),
//    half (cuts in the middle half), cand:M (M uniform candidates), mid (midpoint), low (lowest point, the string)
// Output: rule,r,L,method,lambda,loss,se,bins per length,samples. Methods:
//    free      best partition on the mesh, f and noise known
//    subtree   best subtree of the grown tree, f and noise known: a lower bound for every way to prune
//    prune     subtree that minimizes empirical loss + lambda per bin
//    stop      cut from the top while the empirical gain is > lambda
//    prune+sub best subtree of the tree of `prune`, f and noise known
//    prune+any best histogram on any subset of the cuts of the tree of `prune`, f and noise known
#include <bits/stdc++.h>
using namespace std; typedef vector<double> V;
mt19937_64 rng; normal_distribution<double> N; int n,r; double h,L; V S,Z;
struct Node{int a,b,c,l,r;}; vector<Node> t; int kind,par;
double loss(int a,int b){double l=(b-a)*h,w=Z[b]-Z[a];return l*l*l/12+w*w/l;}
double emp(int a,int b){double w=S[b]-S[a];return -w*w/((b-a)*h);}
double over(int a,int b){return max(0.,min(b*h,.75*L)-max(a*h,.25*L))/((b-a)*h);}
int cutof(int a,int b){int k=b-a;double d=S[b]-S[a],best=-1;int c=-1;
  auto g=[&](int i){double p=double(i-a)/k,T=S[i]-S[a]-d*p;return T*T/(k*h*p*(1-p));};
  if(k<2)return -1;
  if(kind==3)return (a+b)/2;
  if(kind==4){double lo=0;for(int i=a+1;i<b;i++){double T=S[i]-S[a]-d*(i-a)/k;if(T<lo){lo=T;c=i;}}return c;}
  if(kind==2){for(int j=0;j<par;j++){int i=a+1+rng()%(k-1);double s=g(i);if(s>best)best=s,c=i;}return c;}
  int u=kind==1?max(1,(k+3)/4):par;if(k<2*u){if(kind==0)return -1;u=k/2;}
  for(int i=a+u;i<=b-u;i++){double s=g(i);if(s>best)best=s,c=i;}return c;}
int grow(int a,int b){int i=t.size(),c=cutof(a,b);t.push_back({a,b,c,-1,-1});if(c>0){int x=grow(a,c);t[i].l=x;x=grow(c,b);t[i].r=x;}return i;}
// children come after their parent, so go backwards. keep[i]: node i is cut. on: optional restriction
vector<char> best(bool known,double lam,const vector<char>*on=0){int m=t.size();V B(m);vector<char> k(m,0);
  for(int i=m-1;i>=0;i--){auto&x=t[i];B[i]=known?loss(x.a,x.b):emp(x.a,x.b)+lam;if(x.c>0&&(!on||(*on)[i])){double s=B[x.l]+B[x.r];if(s<B[i]){B[i]=s;k[i]=1;}}}return k;}
vector<int> leaves(const vector<char>&k){vector<int> e{0};function<void(int)> f=[&](int i){if(k[i]){f(t[i].l);f(t[i].r);}else e.push_back(t[i].b);};f(0);return e;}
pair<double,double> score(const vector<int>&e){double s=0,m=0;for(size_t i=1;i<e.size();i++){double o=over(e[i-1],e[i]);m+=o;if(o>0)s+=o*loss(e[i-1],e[i]);}return{2*s/L,2*m/L};}
vector<int> anyof(const vector<int>&p){int m=p.size();V B(m,1e300);vector<int> A(m,0);B[0]=0;for(int j=1;j<m;j++)for(int i=j-1;i>=0;i--){double l=(p[j]-p[i])*h;if(l>10&&i<j-1)break;double c=B[i]+loss(p[i],p[j]);if(c<B[j])B[j]=c,A[j]=i;}
  vector<int> e{p[m-1]};for(int j=m-1;j;j=A[j])e.push_back(p[A[j]]);reverse(e.begin(),e.end());return e;}
int main(int c,char**v){r=atoi(v[1]);L=atof(v[2]);int R=atoi(v[3]);rng.seed(atoi(v[4]));h=1./r;n=lround(L*r);S.assign(n+1,0);Z=S;
  struct A{double s=0,q=0,b=0;};map<pair<int,pair<int,double>>,A> o;V Ls={0,.5,1,2,3,4,5,6,7,8,10,12,15};
  const char*nm[]={"free","subtree","prune","stop","prune+sub","prune+any"};vector<string> rules(v+5,v+c);
  for(int q=0;q<R;q++){for(int j=1;j<=n;j++){double x=j*h;Z[j]=Z[j-1]+sqrt(h)*N(rng);S[j]=x*x/2+Z[j];}
    for(int u=0;u<(int)rules.size();u++){string s=rules[u];size_t w=s.find(':');par=w==string::npos?1:atoi(s.c_str()+w+1);s=s.substr(0,w);
      auto put=[&](int k,double l,const vector<int>&e){auto y=score(e);auto&a=o[{u,{k,l}}];a.s+=y.first;a.q+=y.first*y.first;a.b+=y.second;};
      if(s=="free"){vector<int> p(n+1);iota(p.begin(),p.end(),0);put(0,0,anyof(p));continue;}
      kind=s=="all"?0:s=="half"?1:s=="cand"?2:s=="mid"?3:4;t.clear();grow(0,n);
      put(1,0,leaves(best(1,0)));
      for(double l:Ls){auto k=best(0,l);auto e=leaves(k);put(2,l,e);put(4,l,leaves(best(1,0,&k)));put(5,l,anyof(e));
        vector<char> g(t.size());for(size_t i=0;i<t.size();i++)g[i]=t[i].c>0&&emp(t[i].a,t[i].b)-emp(t[i].a,t[i].c)-emp(t[i].c,t[i].b)>l;put(3,l,leaves(g));}}}
  for(auto&[k,a]:o){double m=a.s/R;printf("%s,%d,%g,%s,%g,%.4f,%.4f,%.3f,%d\n",rules[k.first].c_str(),r,L,nm[k.second.first],k.second.second,m,sqrt(max(0.,a.q/R-m*m)/R),a.b/R,R);}}
