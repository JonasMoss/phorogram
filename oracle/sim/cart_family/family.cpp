// Trees that cut where T/(pq)^gamma is largest. Adapted from ../cart/cart.cpp: same model, scoring, pruning and paths.
// Local model S(x) = x^2/2 + W(x) on [0,L], mesh 1/r. T = chord - S at the cut, so the signal is +l^2 pq/2.
// Gain of a cut: G = T^2/(pq l). True loss of a bin: l^3/12 + (W increment)^2/l.
// Trees are grown until nothing can be cut and optimized on all of [0,L]. The middle half is scored.
// ./family r L reps seed out.bin rule...
//   rule: s:GAMMA (signed T, a bin with max T <= 0 is not cut), a:GAMMA (|T|),
//         s:mid (cut the midpoint if T > 0 there), a:mid (always cut the midpoint),
//         x:GAMMA (choose by |T|, but do not cut if T <= 0 at the chosen cut: the sign only stops),
//         s:lim (gamma -> -infinity: the cut closest to the middle with T > 0)
// Output: one row per path in out.bin (float64), columns listed in out.bin.cols as rule,method,lambda, and
// for each a second column with the bins per length. Methods as in cart.cpp:
//   subtree  best subtree, f and noise known;  prune  maximizes sum(G - lambda);  stop  stops when G <= lambda
// With one seed the paths are those of ./cart with rules that draw no random candidates. They are the same for all rules.
#include <bits/stdc++.h>
#include <thread>
#include <atomic>
using namespace std; typedef vector<double> V;
int n,r; double h,L; const V Ls={0,.02,.05,.1,.2,.35,.5,.75,1,1.5,2,2.5,3,3.5,4,4.5,5,5.5,6,6.5,7,8,9,10,11,12,13,15,18,22,27};
struct Rule{string s;bool sgn,veto;int kind;V w;}; // kind 0: weight, 1: midpoint, 2: limit
struct Node{int a,b,c,l,r;double g;};
struct Tree{const V&S,&Z;const Rule&R;vector<Node> t;V B;vector<char> k;
  double loss(int a,int b){double l=(b-a)*h,w=Z[b]-Z[a];return l*l*l/12+w*w/l;}
  double T(int a,int b,int i){return S[a]+(S[b]-S[a])*(i-a)/(b-a)-S[i];}
  int cut(int a,int b){int K=b-a,c=-1;if(K<2)return -1;
    if(R.kind==1){c=(a+b)/2;return R.sgn&&T(a,b,c)<=0?-1:c;}
    if(R.kind==2){for(int j=0;j<K;j++)for(int i:{(a+b)/2-j,(a+b)/2+j})if(i>a&&i<b&&T(a,b,i)>0)return i;return -1;}
    double best=0,A=S[a],d=(S[b]-A)/K;const double*w=R.w.data();
    for(int i=1;i<K;i++){double x=A+d*i-S[a+i];if(!R.sgn)x=fabs(x);if(x<=0)continue;x*=w[i]*w[K-i];if(x>best)best=x,c=a+i;}return R.veto&&c>0&&T(a,b,c)<=0?-1:c;}
  void grow(){t.push_back({0,n,-1,-1,-1,0});for(size_t i=0;i<t.size();i++){int a=t[i].a,b=t[i].b,c=cut(a,b);if(c<0)continue;   // children after parents
      double x=T(a,b,c),l=(b-a)*h,p=double(c-a)/(b-a);t[i].c=c;t[i].g=x*x/(p*(1-p)*l);
      t[i].l=t.size();t.push_back({a,c,-1,-1,-1,0});t[i].r=t.size();t.push_back({c,b,-1,-1,-1,0});}B.resize(t.size());k.resize(t.size());}
  void score(double*o){double s=0,m=0;vector<int> q{0};while(q.size()){auto x=t[q.back()];int i=q.back();q.pop_back();
      double v=max(0.,min(x.b*h,.75*L)-max(x.a*h,.25*L))/((x.b-x.a)*h);if(v<=0)continue;   // no part in the middle half
      if(k[i]){q.push_back(x.l);q.push_back(x.r);}else m+=v,s+=v*loss(x.a,x.b);}o[0]=2*s/L;o[1]=2*m/L;}
  void run(double*o){grow();int m=t.size();
    for(int i=m-1;i>=0;i--){auto&x=t[i];B[i]=loss(x.a,x.b);k[i]=0;if(x.c>0){double s=B[x.l]+B[x.r];if(s<B[i])B[i]=s,k[i]=1;}}score(o);o+=2;
    for(double y:Ls){for(int i=m-1;i>=0;i--){auto&x=t[i];B[i]=0;k[i]=0;if(x.c>0){double s=x.g-y+B[x.l]+B[x.r];if(s>0)B[i]=s,k[i]=1;}}score(o);o+=2;}
    for(double y:Ls){for(int i=0;i<m;i++)k[i]=t[i].c>0&&t[i].g>y;score(o);o+=2;}}};
int main(int c,char**v){r=atoi(v[1]);L=atof(v[2]);int M=atoi(v[3]);mt19937_64 rng(atoi(v[4]));normal_distribution<double> N;h=1./r;n=lround(L*r);
  vector<Rule> R;for(int i=6;i<c;i++){string s=v[i],g=s.substr(2);Rule q{s,s[0]=='s',s[0]=='x',g=="mid"?1:g=="lim"?2:0,{}};
    if(!q.kind){q.w.assign(n+1,1);for(int j=1;j<=n;j++)q.w[j]=pow(double(j)/r,-atof(g.c_str()));}R.push_back(q);}
  int C=2*(1+2*Ls.size()),J=C*R.size();V O((size_t)M*J);mutex mu;int next=0;
  auto work=[&]{V S(n+1),Z(n+1);for(;;){int q;{lock_guard<mutex> l(mu);if(next==M)return;q=next++;   // paths are drawn in order from one stream
      for(int j=1;j<=n;j++){double x=j*h;Z[j]=Z[j-1]+sqrt(h)*N(rng);S[j]=x*x/2+Z[j];}}
    for(size_t u=0;u<R.size();u++){Tree t{S,Z,R[u],{},{},{}};t.run(&O[(size_t)q*J+u*C]);}}};
  vector<thread> th;for(int i=0;i<3;i++)th.emplace_back(work);for(auto&x:th)x.join();
  ofstream(v[5],ios::binary).write((char*)O.data(),O.size()*8);ofstream f(string(v[5])+".cols");
  for(auto&q:R){f<<q.s<<",subtree,\n";for(string m:{"prune","stop"})for(double y:Ls)f<<q.s<<","<<m<<","<<y<<"\n";}}
