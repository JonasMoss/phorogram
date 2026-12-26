// Gaussian lattice problem of grid-law.md, Theorem 0, with a price per bin.
// Bin of k sites costs theta k^3/12 + (sum xi)^2/k + beta theta^(2/5).
// (1) density of knots times theta^(-4/15) for several beta, same noise.
// (2) two solutions on the same noise, different left ends: distance (natural units
//     theta^(-1/3) sites) until the first common knot. Tests that merging is uniform in theta.
// usage: lattice_price u naturalLength reps seed      (theta=u^3, 1/u sites per natural unit)
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <random>
#include <algorithm>
using namespace std;
typedef vector<double> V;
static vector<int> solve(const V&S,int a,int n,double th,double price,int M){
  V D(n+1,1e300); vector<int> P(n+1,-1); D[a]=0;
  for(int j=a+1;j<=n;j++){ double best=1e300;int bp=-1;int lo=max(a,j-M);
    for(int i=lo;i<j;i++){ double k=j-i,d=S[j]-S[i]; double c=D[i]+th*k*k*k/12+d*d/k; if(c<best){best=c;bp=i;} }
    D[j]=best+price;P[j]=bp; }
  vector<int> K; for(int j=n;j>a;j=P[j])K.push_back(j); K.push_back(a); reverse(K.begin(),K.end()); return K; }
int main(int c,char**v){
  double u=atof(v[1]); double L=atof(v[2]); int reps=atoi(v[3]); unsigned seed=atoi(v[4]);
  int n=(int)(L/u),M=(int)(9/u),m1=(int)(6/u); double th=u*u*u;
  V b={-0.4,-0.2,-0.1,-0.05,0,0.05,0.1,0.2,0.4}; int B=b.size();
  vector<V> cnt(B); V dist; mt19937_64 g(seed); normal_distribution<double> N;
  for(int r=0;r<reps;r++){ V S(n+1,0.); for(int i=0;i<n;i++)S[i+1]=S[i]+N(g);
    vector<int> K0;
    for(int q=0;q<B;q++){ auto K=solve(S,0,n,th,b[q]*pow(th,0.4),M); double k=0; for(int x:K) if(x>m1&&x<n-m1)k++;
      cnt[q].push_back(k/(n-2.*m1)*pow(th,-4./15)); if(b[q]==0)K0=K; }
    // other left end, shifted path height by one natural unit through a changed first unit of noise
    V S2=S; int one=(int)(1/u); for(int i=1;i<=n;i++) S2[i]+= sqrt(1/u)*2.0*min(1.0,(double)i/one);
    auto K2=solve(S2,0,n,th,0,M); vector<int> I; for(int x:K0) if(x>=one&&binary_search(K2.begin(),K2.end(),x)) I.push_back(x);
    dist.push_back(I.empty()?1e9:(I[0]-one)*u); }
  auto ms=[&](V&x,double&s){double m=0;for(double y:x)m+=y;m/=x.size();s=0;for(double y:x)s+=(y-m)*(y-m);s=sqrt(s/(x.size()-1.)/x.size());return m;};
  printf("u=%g L=%g reps=%d\n",u,L,reps); double s; double m0; {m0=ms(cnt[4],s);}
  for(int q=0;q<B;q++){double m=ms(cnt[q],s);printf("  beta=%6.2f  count %.4f (%.4f)\n",b[q],m,s);}
  for(int q=0;q<4;q++){V d; for(int r=0;r<reps;r++)d.push_back((cnt[q][r]-cnt[B-1-q][r])/m0); double m=ms(d,s);printf("  jump(%.2f)=%.4f (%.4f)\n",-b[q],m,s);}
  sort(dist.begin(),dist.end()); printf("  first common knot, natural distance: median %.2f  90%% %.2f  max %.2f\n",dist[reps/2],dist[(int)(.9*reps)],dist[reps-1]);
}
