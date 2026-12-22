// Oracle histograms for step densities on [0,1]: exact shortest path over all
// observations (both sides), all jumps and a uniform grid of 4n points.
// Checks the claims of ../../step-counts.md.
//   g++ -O3 -fopenmp -static steps.cpp -o steps.exe ; steps.exe <n> <reps> <seed>
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>
using namespace std;
struct Step { vector<double> a,c;  // jumps including 0 and 1, heights
  double F(double t)const{double s=0;for(size_t j=0;j<c.size();j++)s+=c[j]*max(0.,min(t,a[j+1])-a[j]);return s;}
  double G(double t)const{double s=0;for(size_t j=0;j<c.size();j++)s+=c[j]*c[j]*max(0.,min(t,a[j+1])-a[j]);return s;} };
struct K{double t;int k;double F,G;};
// bins after splitting at every meeting of the empirical CDF with the chord a-b
int meets(const vector<double>&x,double l,int kl,double r,int kr){
  int N=kr-kl,m=N>0; for(int i=1;i<N;i++){double t=l+(r-l)*i/N; if(x[kl+i-1]<t&&t<=x[kl+i])m++;} return m;}
int main(int argc,char**argv){
  int n=atoi(argv[1]),R=atoi(argv[2]); unsigned long long seed=atoll(argv[3]);
  vector<Step> f={{{0,1},{1}},{{0,.5,1},{.5,1.5}},{{0,.25,.6,1},{1.2,.4,1.4}}};
  printf("density    n reps | min count: mean max bound | max count: mean  sum E Q(N_j)  limit | Var/n  limit .4292 | paired diff mean sd | max |A-chord| (obs): mean q95\n");
  for(size_t d=0;d<f.size();d++){ const Step&s=f[d]; int J=s.c.size();
    vector<double> lo(R),hi(R),ch(R),dv(R),qn(R);
    #pragma omp parallel for schedule(dynamic)
    for(int r=0;r<R;r++){ mt19937_64 g(seed+1000003ULL*r+d*77); uniform_real_distribution<double> U(0,1);
      vector<double> x(n); for(auto&v:x){double u=U(g);int j=0;while(j<J-1&&u>=s.F(s.a[j+1]))j++;v=s.a[j]+(u-s.F(s.a[j]))/s.c[j];} sort(x.begin(),x.end());
      vector<K> c; auto add=[&](double t,int k){c.push_back({t,k,s.F(t),s.G(t)});};
      auto left=[&](double t){return int(lower_bound(x.begin(),x.end(),t)-x.begin());};
      for(int j=0;j<=4*n;j++){double t=double(j)/(4*n);add(t,left(t));} for(double t:s.a)add(t,left(t));
      for(int i=0;i<n;i++){add(x[i],i);add(x[i],i+1);}
      sort(c.begin(),c.end(),[](const K&a,const K&b){return a.t<b.t||(a.t==b.t&&a.k<b.k);});
      int m=c.size(); vector<double>V(m,1e9),A(m),B(m);vector<int>P(m,-1); V[0]=0;
      for(int j=1;j<m;j++){double best=1e9;int q=-1;for(int i=0;i<j;i++){double h=c[j].t-c[i].t;if(h<=0)continue;
        double p=double(c[j].k-c[i].k)/n,w=V[i]+c[j].G-c[i].G+(p*p-2*p*(c[j].F-c[i].F))/h+1e-11; if(w<best){best=w;q=i;}} V[j]=best;P[j]=q;}
      int e=m-1; while(P[e]<0||c[e].k<n)e--; vector<K> k; for(int i=e;i>=0;i=P[i])k.push_back(c[i]); reverse(k.begin(),k.end());
      int a=0,b=0; for(size_t i=1;i<k.size();i++){a+=k[i].k>k[i-1].k;b+=meets(x,k[i-1].t,k[i-1].k,k[i].t,k[i].k);}
      lo[r]=a;hi[r]=b; int M=0;double q=0,D=0;
      for(int j=0;j<J;j++){int u=left(s.a[j]),v=j==J-1?n:left(s.a[j+1]),N=v-u;M+=meets(x,s.a[j],u,s.a[j+1],v);
        double t=1;for(int i=1;i<=N;i++){q+=t;t*=double(N-i)/N;}
        // largest gap between the fitted CDF and the chord of the piece
        auto fit=[&](double y){size_t i=1;while(i<k.size()-1&&k[i].t<y)i++;return k[i-1].k+(k[i].k-k[i-1].k)*(y-k[i-1].t)/(k[i].t-k[i-1].t);};
        auto dev=[&](double y){D=max(D,abs(fit(y)-u-N*(y-s.a[j])/(s.a[j+1]-s.a[j])));};
        dev(s.a[j]);dev(s.a[j+1]);for(auto&z:k)if(z.t>s.a[j]&&z.t<s.a[j+1])dev(z.t);}
      ch[r]=M;qn[r]=q;dv[r]=D; }
    auto mean=[&](const vector<double>&v){double z=0;for(double a:v)z+=a;return z/R;};
    auto sd=[&](const vector<double>&v){double u=mean(v),z=0;for(double a:v)z+=(a-u)*(a-u);return sqrt(z/(R-1));};
    vector<double> df(R);for(int r=0;r<R;r++)df[r]=hi[r]-ch[r]; double lim=0;for(int j=0;j<J;j++)lim+=sqrt(s.c[j]*(s.a[j+1]-s.a[j]));
    sort(dv.begin(),dv.end());
    printf("%7d %5d %4d | %14.2f %3.0f %5d | %15.2f(%.2f) %8.2f %8.2f | %.3f(%.3f) | %7.2f %6.2f | %6.2f %6.2f\n",J,n,R,mean(lo),*max_element(lo.begin(),lo.end()),2*J-1,
      mean(hi),sd(hi)/sqrt(R),mean(qn),lim*sqrt(acos(-1.)*n/2),sd(hi)*sd(hi)/n,sd(hi)*sd(hi)/n*sqrt(2./(R-1)),mean(df),sd(df),mean(dv),dv[int(.95*R)]);
  }
}
