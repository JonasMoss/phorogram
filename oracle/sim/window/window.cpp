// Cuts are allowed only at distance <= eps*l from the middle of a bin of length l. Local model S(x)=x^2/2+W(x), root [0,L].
// Costs are per length, without the noise W(L)^2/L of the root. Same path for all rules, so differences are precise.
// ./window L reps seed K [eps...]        K: grid points of the window on each side of the middle
// data: cut at the largest empirical gain (sqrt a - Z)^2, then best pruning with f and noise known
// greedy: cut at the largest a-Z^2, stop if not positive.  eps=0: the middle, for both
#include <bits/stdc++.h>
using namespace std; mt19937_64 g; normal_distribution<double> N; int K; map<double,double> W;
double at(double x){auto r=W.lower_bound(x);if(r->first==x)return r->second;auto l=prev(r);double a=l->first,b=r->first,t=(x-a)/(b-a);
  double w=l->second*(1-t)+r->second*t+sqrt((x-a)*(b-x)/(b-a))*N(g);W.emplace_hint(r,x,w);return w;}
double go(double a,double b,double eps,int kind){double l=b-a,wa=at(a),d=at(b)-wa,bias=l*l*l/12;if(l<(kind?.05:.2))return bias;
  double best=-1e300,cut=0,z2=0;int k=eps>0?K:0;
  for(int i=-k;i<=k;i++){double p=.5+(k?eps*i/k:0),x=a+p*l,s=sqrt(l*p*(1-p)),Z=(at(x)-wa-p*d)/s,r=l*s/2,v=kind?r*r-Z*Z:(r-Z)*(r-Z);if(v>best)best=v,cut=x,z2=Z*Z;}
  if(kind&&best<=0)return bias;
  double s=z2+go(a,cut,eps,kind)+go(cut,b,eps,kind);return kind?s:min(bias,s);}
// first order terms from independent Z (middle tree): A = sum over kept cuts of |Z| 1{|Z|>sqrt a}; for greedy the kept cuts and the edge
struct T{double u,A;};
T mid(double l){double b=l*l*l/12;if(l<.2)return{b,0};double Z=N(g),a=l*l*l/16;T x=mid(l/2),y=mid(l/2);double s=Z*Z+x.u+y.u;if(s>=b)return{b,0};return{s,x.A+y.A+(fabs(Z)>sqrt(a)?fabs(Z):0)};}
map<double,pair<double,double>> memo; // greedy, middle: expected saving below a bin of length l, and first order term
pair<double,double> gr(double l){if(l<.01)return{0,0};auto it=memo.find(l);if(it!=memo.end())return it->second;auto c=gr(l/2);double r=sqrt(l*l*l/16),f=exp(-r*r/2)/sqrt(2*M_PI),P=erf(r/sqrt(2.)),EZ2=P-2*r*f;
  double sav=r*r*P-EZ2+2*P*c.first, D=P*2*c.second+2*(1/sqrt(2*M_PI)-f)+f*2*c.first; /* E|Z|;|Z|<r  + half of edge: density 2f, shift d, saving 2c, and the main term is 2|Z|d */
  return memo[l]={sav,D};}
int main(int c,char**v){double L=atof(v[1]);int R=atoi(v[2]);g.seed(atoi(v[3]));K=atoi(v[4]);vector<double> E={0,1./256,1./64,1./16,1./8,1./4};if(c>5){E={0};for(int i=5;i<c;i++)E.push_back(atof(v[i]));}int n=E.size();
  double sa=0,sq=0,su=0;for(int i=0;i<20*R;i++){T t=mid(L);sa+=t.A/L;sq+=t.A*t.A/L/L;su+=t.u/L;}int Q=20*R;sa/=Q;double k=4*2/sqrt(M_PI);auto gg=gr(L);
  printf("L=%g K=%d middle tree: best pruning %.4f, slope in sqrt(eps): data +%.3f (%.3f), greedy %.4f with slope -%.3f\n",L,K,su/Q,k*sa,k*sqrt((sq/Q-sa*sa)/Q),L*L/12-gg.first/L,k*gg.second/L);
  vector<double> s(4*n),q(4*n);for(int i=0;i<R;i++){vector<double> x(2*n);for(int kind=0;kind<2;kind++){for(int e=0;e<n;e++){if(e==0&&kind==0){W.clear();W[0]=0;W[L]=sqrt(L)*N(g);}x[kind*n+e]=go(0,L,E[e],kind)/L;}}
    for(int j=0;j<2*n;j++){double d=x[j]-x[j/n*n];s[j]+=x[j];q[j]+=x[j]*x[j];s[2*n+j]+=d;q[2*n+j]+=d*d;}}
  for(int j=0;j<2*n;j++){auto se=[&](int i){return sqrt(max(0.,q[i]/R-s[i]/R*s[i]/R)/R);};printf("%s eps=%.4f cost %.4f (%.4f) minus middle %+.4f (%.4f) /sqrt(eps) %+.3f\n",j<n?"data  ":"greedy",E[j%n],s[j]/R,se(j),s[2*n+j]/R,se(2*n+j),j%n?s[2*n+j]/R/sqrt(E[j%n]):0.);}}
