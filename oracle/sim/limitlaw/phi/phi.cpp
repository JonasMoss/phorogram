// Bin counts of the histogram closest in L2 to a Gaussian kernel pilot (or to the true density).
//   g++ -O3 -march=native -ffast-math -fopenmp phi.cpp -o phi
//   ./phi local <s> <N> <L> <reps> <seed> [both]
//       Local model, bandwidth 1: Poisson points of rate N on the line, target = KDE/N + sqrt(s/N) x,
//       histogram on [0,L]. This is the b->0 limit at fixed N = n b f and s = n b^3 f'^2/f.
//   ./phi <density> <par> <n> <b> <reps> <seed> [both]
//       Real samples. sq: f=(par+sig x)^2, linear: 1/2+x, beta22, uniform on [0,1] with reflected pilot;
//       normal on the line, no reflection, histogram on [min-b, max+b].
// "both" also fits the target f (the oracle) on the same sample.
// Output: one line per fit. Counts use occupied bins with left knot in the interior, which is
// distance >3b from the ends (normal: |x|<2). c1..c8: eight equal cells of the interior.
// m2, m5: count with margins 2b and 5b (local and [0,1] only).
// Solver: coarse-to-fine dynamic programme over (rank, position) of oracle/sim/countlaw/countlaw.cpp,
// rewritten with a vectorised inner loop. Refinement is a heuristic, so a fit can be a local minimum.
// Search settings from the environment: TAU, D0 (first grid), W0 (first tube), NEAR (points per knot),
// CAP (largest local length of a pilot, in bandwidths).
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <random>
#include <string>
#include <vector>
#include <omp.h>
#include <time.h>
using namespace std;
using Vec=vector<double>;
const double PI=acos(-1.0), INF=1e300;
double cputime(){timespec t;clock_gettime(CLOCK_THREAD_CPUTIME_ID,&t);return t.tv_sec+1e-9*t.tv_nsec;}
double env(const char*s,double d){const char*e=getenv(s);return e?atof(e):d;}

// Piecewise cubic target g = base + a(x-mid), stored on a mesh from values and slopes of base.
// F0: integral of base. F, G: integrals of q and q^2, q = g - shift (a bin's variance is shift invariant).
struct Target {
  double lo,hi,w,a,mid; int M; Vec c0,c1,c2,c3,I0,I,S; double shift;
  Target(double lo_,double hi_,double mesh,double slope,double sh,const Vec&v,const Vec&g)
    :lo(lo_),hi(hi_),w(mesh),a(slope),mid((lo_+hi_)/2),M(v.size()-1),shift(sh){
    c0.resize(M);c1.resize(M);c2.resize(M);c3.resize(M);I0.assign(M+1,0);I=I0;S=I0;
    for(int i=0;i<M;i++){ double D=(v[i+1]-v[i])/w;
      c0[i]=v[i];c1[i]=g[i];c2[i]=(3*D-2*g[i]-g[i+1])/w;c3[i]=(g[i]+g[i+1]-2*D)/(w*w);
      I0[i+1]=I0[i]+P(c0[i],c1[i],i,w); double A,B; q(i,A,B); I[i+1]=I[i]+P(A,B,i,w); S[i+1]=S[i]+P2(A,B,i,w); }
  }
  void q(int i,double&A,double&B) const {A=c0[i]-shift+a*(lo+i*w-mid);B=c1[i]+a;}
  double P(double A,double B,int i,double s) const {return s*(A+s*(B/2+s*(c2[i]/3+s*c3[i]/4)));}
  double P2(double A,double B,int i,double s) const {double C=c2[i],D=c3[i];
    return s*(A*A+s*(A*B+s*((B*B+2*A*C)/3+s*((A*D+B*C)/2+s*((C*C+2*B*D)/5+s*(C*D/3+s*D*D/7))))));}
  int cell(double x) const {return min(M-1,max(0,int((x-lo)/w)));}
  void der(double x,double*d) const {int i=cell(x);double s=x-lo-i*w;  // base density, slope and curvature of g
    d[0]=c0[i]+s*(c1[i]+s*(c2[i]+s*c3[i]));d[1]=a+c1[i]+s*(2*c2[i]+3*s*c3[i]);d[2]=2*c2[i]+6*s*c3[i];}
  void at(double x,double&F0,double&F,double&G) const {int i=cell(x);double s=x-lo-i*w,A,B;q(i,A,B);
    F0=I0[i]+P(c0[i],c1[i],i,s);F=I[i]+P(A,B,i,s);G=S[i]+P2(A,B,i,s);}
};
// kernel estimate; pts sorted and include reflections or outside points; unit = weight denominator
Target pilot(const Vec&pts,double unit,double b,double lo,double hi,double slope,double sh){
  int M=int(ceil((hi-lo)/(b/16))); double w=(hi-lo)/M; Vec v(M+1),g(M+1);
  for(int i=0;i<=M;i++){ double t=lo+i*w,s=0,d=0;
    const double*p=lower_bound(pts.data(),pts.data()+pts.size(),t-8.5*b),*e=upper_bound(pts.data(),pts.data()+pts.size(),t+8.5*b);
    long m=e-p; 
    #pragma omp simd reduction(+:s,d)
    for(long j=0;j<m;j++){double u=(t-p[j])/b,k=exp(-u*u/2);s+=k;d-=u*k;}
    v[i]=s/(unit*b*sqrt(2*PI)); g[i]=d/(unit*b*b*sqrt(2*PI)); }
  return Target(lo,hi,w,slope,sh,v,g);
}

struct Site{double t;int k;double z,F,G;};
struct Fit{double loss=0;vector<Site> kn;int left=0;};

struct Solver {
  const Target&f; double n; int K; Vec X,eta,ell;  // n: sample size (weight 1/n per point); K points in [lo,hi]
  double tau=env("TAU",.005),d0=env("D0",.02),w0=env("W0",.5); int nr=int(env("NEAR",10));
  Solver(const Target&g,const Vec&x,double n_,double cap):f(g),n(n_),K(x.size()){
    X.resize(K+2);X[0]=f.lo;X[K+1]=f.hi;copy(x.begin(),x.end(),X.begin()+1);eta.resize(K+2);ell.resize(K+2);
    for(int i=0;i<=K+1;i++){ double d[3];f.der(X[min(max(i,1),K)],d);double v=max(d[0],1e-3/n)/n,h=abs(d[1]),l5=pow(v/(d[2]*d[2]+1e-9),.2);
      h=max(h,abs(d[2])*l5*.3)+1e-9;ell[i]=min(cap,cbrt(v/(h*h)));eta[i]=sqrt(v*ell[i]); }
  }
  Site site(double t,int k) const {double A,F,G;f.at(t,A,F,G);return {t,k,k/n-A,F,G};}
  double cost(const Site&a,const Site&b) const {double h=b.t-a.t,p=b.F-a.F,r=b.z-a.z;return b.G-a.G+(r-p)*(r+p)/h;}
  vector<int> solve(vector<Site>&s,double&val){
    s.push_back(site(f.lo,0));s.push_back(site(f.hi,K));
    sort(s.begin(),s.end(),[](const Site&a,const Site&b){return a.k!=b.k?a.k<b.k:a.t<b.t;});
    s.erase(unique(s.begin(),s.end(),[](const Site&a,const Site&b){return a.k==b.k&&a.t==b.t;}),s.end());
    int m=s.size(); Vec t(m),z(m),F(m),G(m),W(m),V(m,INF),pm(m); vector<int> p(m,-1);
    for(int i=0;i<m;i++){t[i]=s[i].t;z[i]=s[i].z;F[i]=s[i].F;G[i]=s[i].G;}
    V[0]=0;W[0]=-G[0];pm[0]=0; const int B=64;
    for(int i=1;i<m;i++){
      double v=INF;int q=-1; const double ti=t[i],zi=z[i],Fi=F[i],Gi=G[i];
      for(int e=i;e>0;){ int st=max(0,e-B); double best=INF; const double*T=&t[0],*Z=&z[0],*FF=&F[0],*WW=&W[0];
        #pragma omp simd reduction(min:best)
        for(int j=st;j<e;j++){ double h=ti-T[j],r=zi-Z[j],c=Fi-FF[j],y=WW[j]+Gi+(r-c)*(r+c)/(h>0?h:1.); y=h>0?y:INF; best=min(best,y); }
        if(best<v){ v=best; int a=-1;double bb=INF; for(int j=st;j<e;j++){double h=ti-T[j];if(h<=0)continue;double r=zi-Z[j],c=Fi-FF[j],y=WW[j]+Gi+(r-c)*(r+c)/h;if(y<bb){bb=y;a=j;}} q=a; }
        // bias alone grows with the bin, prefix minima grow to the left: valid stop
        double h=ti-t[st],c=Fi-F[st]; if(h>0&&Gi-G[st]-c*c/h+pm[st]>=v)break;
        e=st; }
      V[i]=v;W[i]=v-Gi;p[i]=q;pm[i]=min(pm[i-1],v);
    }
    val=V[m-1]; if(getenv("VERBOSE"))fprintf(stderr,"sites %d cost %.9g\n",m,val);
    vector<int> r;for(int i=m-1;i>=0;i=p[i])r.push_back(i);reverse(r.begin(),r.end());return r;
  }
  static vector<Site> trim(const vector<Site>&a){ // merge adjacent empty bins
    vector<Site> r;int m=a.size();
    for(int i=0;i<m;i++) if(i==0||i==m-1||!(a[i-1].k==a[i].k&&a[i+1].k==a[i].k))r.push_back(a[i]);
    return r;
  }
  // position where the empirical CDF, at rank i, meets the fitted CDF of bin (a,b)
  double meet(const Site&a,const Site&b,int i) const {
    double h=b.t-a.t,H=(b.k-a.k)/n/h,j=(i-a.k)/n; if(f.a==0)return a.t+j/H;
    double sl=f.a,B=H+sl*h/2,D=B*B-2*sl*j; return a.t+2*j/(B+sqrt(max(0.,D)));
  }
  vector<Site> refine(const vector<Site>&kn,double w,double&val){
    vector<Site> s(kn);
    for(auto&q:kn){int i=q.k;double d[3];f.der(q.t,d);double r=min(w*eta[i]/max(d[0],1e-3/n),ell[i]),a=max(X[i],q.t-r),b=min(X[i+1],q.t+r);
      for(int j=0;j<=nr;j++)s.push_back(site(a+(b-a)*j/nr,i));}
    for(size_t e=1;e<kn.size();e++){ const Site&a=kn[e-1],&b=kn[e];if(a.k==b.k)continue; double H=(b.k-a.k)/n/(b.t-a.t);
      for(int i=a.k;i<=b.k;i++){ double W=w*eta[i],c=meet(a,b,i),l=max(max(X[i],a.t),c-W/H),u=min(min(X[i+1],b.t),c+W/H); if(l>u)continue;
        int m=min(12,1+int((u-l)*H/(W/5)));for(int j=0;j<=m;j++)s.push_back(site(j==m?u:l+(u-l)*j/m,i)); } }
    double v;vector<int> p=solve(s,v);val=v;vector<Site> r;for(int i:p)r.push_back(s[i]);return trim(r);
  }
  Fit fit(){
    vector<Site> s; double clock=0;long cell=-1;vector<long> seen;
    for(int i=0;i<=K;i++){ double L=X[i+1]-X[i],l=ell[i],d=d0*eta[i];clock+=L/l;
      if(long(clock/tau)!=cell){cell=long(clock/tau);seen.clear();}
      if(L>.1*l||i<10||i>K-10){int m=min(12,2+int(L/(.05*l)));for(int j=0;j<=m;j++)s.push_back(site(j==m?X[i+1]:X[i]+L*j/m,i));}
      double za=site(X[i],i).z,zb=site(X[i+1],i).z;
      for(long y=long(ceil(zb/d));y*d<=za&&za>zb;y++)if(find(seen.begin(),seen.end(),y)==seen.end()){
        seen.push_back(y);s.push_back(site(min(X[i+1],max(X[i],X[i]+L*(za-y*d)/(za-zb))),i));} }
    double val;vector<int> p=solve(s,val);vector<Site> kn;for(int i:p)kn.push_back(s[i]);kn=trim(kn);
    double w=w0,stop=.02/(n*K),typ=eta[K/2]; for(;;){kn=refine(kn,w,val);if(w*typ/5<stop)break;w/=3;}
    Fit r;
    for(int pass=0;pass<8;pass++){ vector<Site> s2(kn);int found=0;   // offer every profitable single split
      for(size_t e=1;e<kn.size();e++){ const Site&a=kn[e-1],&b=kn[e];if(a.k==b.k)continue; double H=(b.k-a.k)/n/(b.t-a.t),whole=cost(a,b);
        for(int i=a.k;i<=b.k;i++){ double c=meet(a,b,i),d[3];if(c<=a.t||c>=b.t)continue; f.der(c,d);double del=abs(d[1])*(c-a.t)*(b.t-c)/(2*H);
          for(double t:{c,c-del,c+del,c-del/2,c+del/2}){ if(t<X[i]||t>X[i+1]||t<=a.t||t>=b.t)continue; Site q=site(t,i);
            if(whole-cost(a,q)-cost(q,b)>1e-7*whole+1e-15*val){s2.push_back(q);found++;} } } }
      r.left=found;if(!found)break; vector<int> p=solve(s2,val);kn.clear();for(int i:p)kn.push_back(s2[i]);kn=trim(kn);kn=refine(kn,5*stop/typ,val); }
    r.loss=val;r.kn=kn;return r;
  }
};

int main(int argc,char**v){
  string mode=v[1]; bool local=mode=="local"; double par=atof(v[2]),n=atof(v[3]),b=local?1:atof(v[4]),L=local?atof(v[4]):1;
  int R=atoi(v[5]);unsigned long long seed=strtoull(v[6],0,10);bool both=argc>7;
  double sig=0; if(mode=="sq")sig=1.5*(-par+sqrt(par*par+4*(1-par*par)/3)); // par^2+par sig+sig^2/3=1
  auto dens=[&](double x,double&f,double&g){
    if(mode=="sq"){double u=par+sig*x;f=u*u;g=2*sig*u;} else if(mode=="linear"){f=.5+x;g=1;}
    else if(mode=="beta22"){f=6*x*(1-x);g=6-12*x;} else if(mode=="normal"){f=exp(-x*x/2)/sqrt(2*PI);g=-x*f;}
    else if(mode=="uniform"||local){f=1;g=0;} else abort(); };
  printf("mode,par,n,b,L,seed,rep,target,A,B,points,m,m2,m5,k1,k2,k3,k4,k5,k11,c1,c2,c3,c4,c5,c6,c7,c8,loss,left,cpu\n");
  #pragma omp parallel for schedule(dynamic)
  for(int rep=1;rep<=R;rep++){
    mt19937_64 rng(seed*1000003ULL+rep); uniform_real_distribution<double> U(0,1);normal_distribution<double> Z; Vec x,pts; double lo=0,hi=L;
    if(local){ poisson_distribution<int> P(n*(L+18)); int k=P(rng); for(int i=0;i<k;i++)pts.push_back(-9+(L+18)*U(rng)); sort(pts.begin(),pts.end()); for(double t:pts)if(t>0&&t<L)x.push_back(t); }
    else { x.resize(size_t(n)); for(auto&t:x){double u=U(rng);
        if(mode=="sq")t=(cbrt(par*par*par+3*sig*u)-par)/sig; else if(mode=="linear")t=2*u/(.5+sqrt(.25+2*u));
        else if(mode=="beta22"){double q=-log(1-u)-log(1-U(rng)),r=-log(1-U(rng))-log(1-U(rng));t=q/(q+r);} else if(mode=="normal")t=Z(rng); else t=u;}
      sort(x.begin(),x.end()); pts=x; if(mode=="normal"){lo=x.front()-b;hi=x.back()+b;} else {for(double t:x){pts.push_back(-t);pts.push_back(2-t);}sort(pts.begin(),pts.end());} }
    for(int o=0;o<=both;o++){ double t0=cputime(),a=local?sqrt(par/n):0; Vec vv,gg; double w=o?(hi-lo)/ceil((hi-lo)/(b/16)):0;
      if(o)for(int i=0;i<=int(ceil((hi-lo)/(b/16)));i++){double f,g;dens(lo+i*w,f,g);vv.push_back(f);gg.push_back(g);}
      double sh=mode=="normal"?.2:1; Target T=o?Target(lo,hi,w,a,sh,vv,gg):pilot(pts,n,b,lo,hi,a,sh);
      Solver S(T,x,n,o?INF:env("CAP",.25)*b);Fit r=S.fit();
      double A=mode=="normal"?-2:3*b,B=mode=="normal"?2:L-3*b; int m=0,m2=0,m5=0,q[7]={0},c[8]={0};
      for(size_t i=1;i<r.kn.size();i++){ int k=r.kn[i].k-r.kn[i-1].k;double t=r.kn[i-1].t;if(!k)continue;
        m2+=t>=2*b&&t<L-2*b;m5+=t>=5*b&&t<L-5*b; if(t<A||t>=B)continue; m++;if(k<=5)q[k]++;q[6]+=k>10;c[min(7,int(8*(t-A)/(B-A)))]++; }
      long np=lower_bound(x.begin(),x.end(),B)-lower_bound(x.begin(),x.end(),A);
      #pragma omp critical
      { printf("%s,%g,%.0f,%g,%g,%llu,%d,%s,%g,%g,%ld,%d,%d,%d",v[1],par,n,b,L,seed,rep,o?"oracle":"pilot",A,B,np,m,m2,m5);
        for(int k=1;k<=6;k++)printf(",%d",q[k]);for(int k=0;k<8;k++)printf(",%d",c[k]);printf(",%.10g,%d,%.2f\n",r.loss,r.left,cputime()-t0);fflush(stdout); }
    }
  }
}
