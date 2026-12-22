// Occupied bin counts of the samplewise L2-oracle histogram, any smooth density.
// Coarse-to-fine dynamic programming over (gap, position) knot sites. Knots move
// continuously inside the gaps between observations. The last resolution is far
// below n^-2, the scale at which the count saturates on uniform grids.
// Refinement is a heuristic: later stages search a tube around the incumbent.
// Mode "check" compares with the exact fine-grid optimizer of ../compact-fine.cpp.
//   g++ -O3 -fopenmp -static countlaw.cpp -o countlaw.exe
// (-march=native crashes here: MinGW does not align the stack for AVX.)
//   countlaw.exe run <density> <n> <reps> <seed> [pilot bandwidth constant]
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
#include <string>
#include <vector>
#include <omp.h>
using namespace std;
const double PI=acos(-1.0), INF=1e300;

struct Density {
  int id; double lo,hi;
  // d[0..3] = f and three derivatives
  void der(double x,double*d) const {
    switch(id){
    case 0: d[0]=.5+x; d[1]=1; d[2]=d[3]=0; return;
    case 1: { double p=exp(-x*x/2)/sqrt(2*PI);
      d[0]=p; d[1]=-x*p; d[2]=(x*x-1)*p; d[3]=(3*x-x*x*x)*p; return; }
    case 2: { double p=exp(-x); d[0]=p; d[1]=-p; d[2]=p; d[3]=-p; return; }
    case 3: { double F=cdf(x), p=sf(x)*F, q=1-2*F;   // logistic
      d[0]=p; d[1]=p*q; d[2]=p*q*q-2*p*p; d[3]=p*q*q*q-8*p*p*q; return; }
    case 4: { double u=1+x*x;                        // Cauchy
      d[0]=1/(PI*u); d[1]=-2*x/(PI*u*u); d[2]=(6*x*x-2)/(PI*u*u*u);
      d[3]=24*x*(1-x*x)/(PI*u*u*u*u); return; }
    case 5: d[0]=6*x*(1-x); d[1]=6-12*x; d[2]=-12; d[3]=0; return;
    case 6: d[0]=1; d[1]=d[2]=d[3]=0; return;
    }
    abort();
  }
  double sf(double x) const { return 1/(1+exp(x)); }
  double cdf(double x) const {
    switch(id){
    case 0: return .5*x*(1+x);
    case 1: return .5*erfc(-x/sqrt(2.));
    case 2: return -expm1(-x);
    case 3: return 1/(1+exp(-x));
    case 4: return x<0? atan(-1/x)/PI : (x==0? .5 : 1-atan(1/x)/PI);
    case 5: return x*x*(3-2*x);
    case 6: return x;
    } abort();
  }
  double sq(double x) const {               // antiderivative of f^2
    switch(id){
    case 0: return pow(.5+x,3)/3;
    case 1: return .5*erfc(-x)/(2*sqrt(PI));
    case 2: return -exp(-2*x)/2;
    case 3: { double u=cdf(x); return u*u*(.5-u/3); }
    case 4: return (x/(1+x*x)+atan(x))/(2*PI*PI);
    case 5: return 36*x*x*x*(1./3-x/2+x*x/5);
    case 6: return x;
    } abort();
  }
  double sqlo() const { return id==4? -1/(4*PI) : (lo>-1e9? sq(lo):0); }
  double sqhi() const { return id==4? 1/(4*PI) : id==1? 1/(2*sqrt(PI)) : id==2? 0 : id==3? 1./6 : sq(hi); }
  double draw(mt19937_64&r) const {
    uniform_real_distribution<double> U(0,1); normal_distribution<double> N;
    double u=U(r); while(u<=0) u=U(r);
    switch(id){
    case 0: return 2*u/(.5+sqrt(.25+2*u));
    case 1: return N(r);
    case 2: return -log(u);
    case 3: return log(u/(1-u));
    case 4: return tan(PI*(u-.5));
    case 6: return u;
    case 5: { double a=-log(u)-log(1-U(r)), b=-log(1-U(r))-log(1-U(r)); return a/(a+b); }
    } abort();
  }
};
Density make(string s){
  if(s=="linear") return {0,0,1};
  if(s=="normal") return {1,-1e10,1e10};
  if(s=="exponential") return {2,0,1e10};
  if(s=="logistic") return {3,-1e10,1e10};
  if(s=="cauchy") return {4,-1e10,1e10};
  if(s=="beta22") return {5,0,1};
  if(s=="uniform") return {6,0,1};
  abort();
}

// Gaussian KDE stored as a cubic Hermite interpolant. It is its own exact target.
struct Pilot {
  double lo=-1e10,hi=1e10,a,w; int M; vector<double> c0,c1,c2,c3,I,S;
  Pilot(const vector<double>&x,double b,bool refl=false){
    a=x.front()-9*b; double e=x.back()+9*b; w=b/16; M=int((e-a)/w)+1;
    vector<double> v(M+1),g(M+1); size_t n=x.size();
    for(int i=0;i<=M;i++){ double t=a+i*w;
      auto p=lower_bound(x.begin(),x.end(),t-8.5*b),q=upper_bound(x.begin(),x.end(),t+8.5*b);
      double s=0,d=0; for(;p<q;++p){double u=(t-*p)/b,k=exp(-u*u/2);s+=k;d-=u*k;}
      v[i]=s/(n*b*sqrt(2*PI)); g[i]=d/(n*b*b*sqrt(2*PI)); if(refl){v[i]*=3;g[i]*=3;} }
    c0.resize(M);c1.resize(M);c2.resize(M);c3.resize(M);I.assign(M+1,0);S.assign(M+1,0);
    for(int i=0;i<M;i++){ double D=(v[i+1]-v[i])/w;
      c0[i]=v[i];c1[i]=g[i];c2[i]=(3*D-2*g[i]-g[i+1])/w;c3[i]=(g[i]+g[i+1]-2*D)/(w*w);
      I[i+1]=I[i]+P(i,w); S[i+1]=S[i]+P2(i,w); }
  }
  static double dig(double x){double r=0;while(x<8){r-=1/x;x+=1;}double y=1/(x*x);return r+log(x)-.5/x-y*(1./12-y*(1./120-y*(1./252-y/240)));}
  // Beta kernel with parameters y/h^2+1, (1-y)/h^2+1, on [0,1]
  Pilot(const vector<double>&x,double h,int){
    double H=h*h; a=0; M=int(ceil(1/min(h/40,H/8))); w=1.0/M; size_t n=x.size();
    vector<double> v(M+1),g(M+1),L0(n),L1(n); for(size_t j=0;j<n;j++){L0[j]=log(x[j]);L1[j]=log1p(-x[j]);}
    for(int i=0;i<=M;i++){ double y=i*w,A=y/H,B=(1-y)/H,c=lgamma(A+B+2)-lgamma(A+1)-lgamma(B+1),e=-dig(A+1)+dig(B+1),s=0,d=0;
      for(size_t j=0;j<n;j++){double q=c+A*L0[j]+B*L1[j]; if(q<-40)continue; double k=exp(q); s+=k; d+=k*(L0[j]-L1[j]+e)/H;}
      v[i]=s/n; g[i]=d/n; }
    c0.resize(M);c1.resize(M);c2.resize(M);c3.resize(M);I.assign(M+1,0);S.assign(M+1,0);
    for(int i=0;i<M;i++){ double D=(v[i+1]-v[i])/w;
      c0[i]=v[i];c1[i]=g[i];c2[i]=(3*D-2*g[i]-g[i+1])/w;c3[i]=(g[i]+g[i+1]-2*D)/(w*w);
      I[i+1]=I[i]+P(i,w); S[i+1]=S[i]+P2(i,w); }
  }
  double P(int i,double s) const {return s*(c0[i]+s*(c1[i]/2+s*(c2[i]/3+s*c3[i]/4)));}
  double P2(int i,double s) const { double A=c0[i],B=c1[i],C=c2[i],D=c3[i];
    return s*(A*A+s*(A*B+s*((B*B+2*A*C)/3+s*((A*D+B*C)/2+s*((C*C+2*B*D)/5+s*(C*D/3+s*D*D/7))))));}
  double c00=0,s00=0; void shift(){ c00=cdf(0); s00=sq(0); double e=cdf(1),z=sq(1); c1_=e; z1_=z; }
  double c1_=0,z1_=0;
  int cell(double x) const {return min(M-1,max(0,int((x-a)/w)));}
  void der(double x,double*d) const { if(x<=a||x>=a+M*w){d[0]=d[1]=d[2]=d[3]=0;return;}
    int i=cell(x); double s=x-a-i*w;
    d[0]=c0[i]+s*(c1[i]+s*(c2[i]+s*c3[i])); d[1]=c1[i]+s*(2*c2[i]+3*s*c3[i]); d[2]=2*c2[i]+6*s*c3[i]; d[3]=6*c3[i]; }
  double cdf(double x) const {if(x<=a)return 0;if(x>=a+M*w)return I[M];int i=cell(x);return I[i]+P(i,x-a-i*w)-c00;}
  double sq(double x) const {if(x<=a)return 0;if(x>=a+M*w)return S[M];int i=cell(x);return S[i]+P2(i,x-a-i*w)-s00;}
  double sqlo() const {return 0;} double sqhi() const {return sq(1);}
};

struct Site { double t; int k; double z,F,G; };
struct Fit { double loss=0,bias=0; int occ=0,empty=0,first=0,left=0; vector<int> size; vector<Site> knots; };

template<class D> struct Solver {
  const D&f; vector<double> x; int n; bool wide=false; double cut; // Taylor radius
  vector<double> X,eta,ell;                       // X[0]=lo, X[n+1]=hi
  Solver(const D&g,const vector<double>&s,double c):f(g),x(s),n(s.size()),cut(c){
    X.resize(n+2); X[0]=f.lo; X[n+1]=f.hi; for(int i=0;i<n;i++)X[i+1]=x[i];
    eta.resize(n+2); ell.resize(n+2);
    for(int i=0;i<=n+1;i++) scale(X[min(max(i,1),n)],ell[i],eta[i]);
  }
  void scale(double t,double&l,double&e) const {
    double d[4]; f.der(t,d); double v=max(d[0],1e-3/n)/n;
    double g=abs(d[1]), l5=pow(v/(d[2]*d[2]+1e-9),.2);
    g=max(g,abs(d[2])*l5*.3)+1e-9; l=cbrt(v/(g*g)); e=sqrt(v*l);
  }
  Site site(double t,int k) const { double F=f.cdf(t); return {t,k,double(k)/n-F,F,f.sq(t)}; }
  // polynomial tails: the Taylor radius can grow with |x|, avoiding cancellation
  double reach(const Site&a,const Site&b) const { return wide? max(1.,min(abs(a.t),abs(b.t))) : 1; }
  double bias(const Site&a,const Site&b) const {
    double h=b.t-a.t;
    if(h<cut*reach(a,b)){ double d[4]; f.der(.5*(a.t+b.t),d); double q=h*h;
      return h*q*(d[1]*d[1]/12+q*(d[2]*d[2]/720+d[1]*d[3]/240)); }
    double p=b.F-a.F; return max(0.,b.G-a.G-p*p/h);
  }
  double cost(const Site&a,const Site&b) const {double r=b.z-a.z;return bias(a,b)+r*r/(b.t-a.t);}
  // exact shortest path over the sites, with a valid lower-bound stopping rule
  vector<int> solve(vector<Site>&s,double&val){
    sort(s.begin(),s.end(),[](const Site&a,const Site&b){return a.k!=b.k? a.k<b.k : a.t<b.t;});
    s.erase(unique(s.begin(),s.end(),[](const Site&a,const Site&b){return a.k==b.k&&a.t==b.t;}),s.end());
    int m=s.size(); vector<double> V(m,INF),pm(m); vector<int> p(m,-1);
    double best=INF; int end=-1; long work=0;
    for(int i=0;i<m;i++){
      double v=INF; int q=-1;
      if(s[i].k==0) v=s[i].G-f.sqlo();
      for(int j=i-1;j>=0;j--){
        double h=s[i].t-s[j].t; if(h<=0) continue;
        ++work;
        double b=bias(s[j],s[i]);
        if(b+pm[j]>=v) break;
        double r=s[i].z-s[j].z, c=V[j]+b+r*r/h;
        if(c<v){v=c;q=j;}
      }
      V[i]=v;p[i]=q;pm[i]=i?min(pm[i-1],v):v;
      if(s[i].k==n){double e=v+f.sqhi()-s[i].G; if(e<best){best=e;end=i;}}
    }
    if(getenv("VERBOSE"))fprintf(stderr,"sites %d edges %ld cost %.6g range %.3g %.3g\n",m,work,best,s[0].t,s[m-1].t);
    vector<int> path; for(int i=end;i>=0;i=p[i])path.push_back(i);
    reverse(path.begin(),path.end()); val=best; return path;
  }
  void ends(vector<Site>&s,double r0){ // extra positions for the outermost gaps
    if(f.lo>-1e9)s.push_back(site(f.lo,0)); if(f.hi<1e9)s.push_back(site(f.hi,n));
    double a=(x[min(n-1,3)]-x[0])*r0,b=(x[n-1]-x[max(0,n-4)])*r0;
    for(int j=0;j<=40;j++){ double q=j?pow(2.,(j-21)/3.):0, u=x[0]-a*q,v=x[n-1]+b*q;
      if(u>=f.lo)s.push_back(site(u,0)); if(v<=f.hi)s.push_back(site(v,n)); }
  }
  // Outer empty bins and splits of an empty bin change nothing: zero density either way.
  static vector<Site> trim(const vector<Site>&a){
    vector<Site> r; int m=a.size();
    for(int i=0;i<m;i++){
      bool left=i==0||a[i-1].k==a[i].k, right=i==m-1||a[i+1].k==a[i].k;
      if(!(left&&right)) r.push_back(a[i]);
    }
    return r;
  }
  Fit fit(){
    const char*et=getenv("TAU"),*ed=getenv("D0"),*ew=getenv("W0");
    double tau=et?atof(et):.002,d0=ed?atof(ed):.01,w0=ew?atof(ew):.5;
    vector<Site> s; ends(s,1);
    // stage 0: one site per time cell and height level
    { double clock=0; long cell=0; vector<long> seen;
      for(int i=1;i<n;i++){
        double L=X[i+1]-X[i], l=ell[i], d=d0*eta[i]; clock+=L/l;
        if(long(clock/tau)!=cell){cell=long(clock/tau);seen.clear();}
        if(L>.1*l||i<10||i>n-10){int m=min(12,2+int(L/(.05*l)));for(int j=0;j<=m;j++)s.push_back(site(X[i]+L*j/m,i));}
        double za=double(i)/n-f.cdf(X[i]), zb=double(i)/n-f.cdf(X[i+1]);
        for(long y=long(ceil(zb/d));y*d<=za&&za>zb;y++) if(find(seen.begin(),seen.end(),y)==seen.end()){
          seen.push_back(y); s.push_back(site(min(X[i+1],max(X[i],X[i]+L*(za-y*d)/(za-zb))),i)); }
      }
    }
    double val, fine=cut; cut=wide?cut:0; // closed forms suffice at coarse resolution
    vector<int> path=solve(s,val); vector<Site> kn; for(int i:path)kn.push_back(s[i]); kn=trim(kn);
    double w=w0, stop=.02/(double(n)*n);
    double typ=eta[n/2];
    for(;;){
      if(w<.02)cut=fine;
      kn=refine(kn,w,val);
      if(w*typ/5<stop) break;
      w/=3;
    }
    cut=fine;
    // split audit: re-solve with every profitable single split offered, until none is left
    Fit r;
    for(int pass=0;pass<8;pass++){
      vector<Site> s2(kn); int found=0;
      for(size_t e=1;e<kn.size();e++){
        const Site&a=kn[e-1],&b=kn[e]; if(a.k==b.k)continue;
        double H=double(b.k-a.k)/n/(b.t-a.t), whole=cost(a,b);
        for(int i=a.k;i<=b.k;i++){
          double c0=a.t+double(i-a.k)/n/H, d[4]; if(c0<=a.t||c0>=b.t)continue;
          f.der(c0,d); double del=abs(d[1])*(c0-a.t)*(b.t-c0)/(2*H);
          for(double t:{c0,c0-del,c0+del,c0-del/2,c0+del/2}){
            if(t<X[i]||t>X[i+1]||t<=a.t||t>=b.t)continue;
            Site q=site(t,i); double g=whole-cost(a,q)-cost(q,b);
            if(g>1e-9*whole+1e-18){s2.push_back(q);if(t==c0||g>0)++found;}
          }
        }
      }
      if(pass==0)r.first=found; r.left=found;
      if(!found)break;
      double v; vector<int> p=solve(s2,v); kn.clear(); for(int i:p)kn.push_back(s2[i]); kn=trim(kn); val=v;
      kn=refine(kn,5*stop/typ,val);
    }
    r.loss=val; r.knots=kn;
    for(size_t i=1;i<kn.size();i++){
      int c=kn[i].k-kn[i-1].k; r.bias+=bias(kn[i-1],kn[i]);
      if(c){r.occ++;r.size.push_back(c);} else r.empty++;
    }
    return r;
  }
  vector<Site> refine(const vector<Site>&kn,double w,double&val){
    vector<Site> s(kn);
    auto near=[&](const Site&q){ int i=q.k; double d[4]; f.der(q.t,d);
      double r=min(w*eta[i]/max(d[0],1e-3/n),ell[i]); double a=max(X[i],q.t-r),b=min(X[i+1],q.t+r);
      for(int j=0;j<=10;j++){double t=a+(b-a)*j/10;s.push_back(site(t,i));} };
    for(auto&q:kn)near(q);
    if(f.lo>-1e9)s.push_back(site(f.lo,0)); if(f.hi<1e9)s.push_back(site(f.hi,n));
    for(size_t e=1;e<kn.size();e++){
      const Site&a=kn[e-1],&b=kn[e]; if(a.k==b.k)continue;
      double H=double(b.k-a.k)/n/(b.t-a.t);
      for(int i=a.k;i<=b.k;i++){
        double W=w*eta[i], c=a.t+double(i-a.k)/n/H;        // A(c)=i/n
        double l=max(max(X[i],a.t),c-W/H), u=min(min(X[i+1],b.t),c+W/H);
        if(l>u)continue;
        int m=min(12,1+int((u-l)*H/(W/5)));
        for(int j=0;j<=m;j++)s.push_back(site(j==m?u:l+(u-l)*j/m,i));
      }
    }
    double v; vector<int> p=solve(s,v); 
    if(v>val+1e-13*abs(val)+1e-16) fprintf(stderr,"warning: cost rose %g\n",v-val);
    val=v; vector<Site> r; for(int i:p)r.push_back(s[i]); return trim(r);
  }
};
double cutof(const string&s){return s=="linear"?2:s=="beta22"?.02:.03;}

int main(int c,char**v){
  string mode=v[1];
  if(mode=="check"){ // the samples of ../compact-fine.cpp
    printf("rep,n,occupied,scaled\n");
    Density f=make("linear");
    #pragma omp parallel for schedule(dynamic)
    for(int rep=1;rep<=160;rep++) for(int n:{32,64,128,256}){
      mt19937_64 rng(98563174ULL+rep*1000003ULL+n); vector<double> x(n);
      for(auto&u:x)u=generate_canonical<double,53>(rng);
      for(auto&u:x)u=2*u/(.5+sqrt(.25+2*u)); sort(x.begin(),x.end());
      Solver<Density> S(f,x,2); Fit r=S.fit();
      #pragma omp critical
      printf("%d,%d,%d,%.12g\n",rep,n,r.occ,r.loss*n/cbrt(double(n)));
    }
    return 0;
  }
  string name=v[2]; int n=atoi(v[3]),R=atoi(v[4]); unsigned long long seed=strtoull(v[5],0,10);
  double bw=c>6?atof(v[6]):0; Density f=make(name);
  printf("density,n,rep,pilot,occupied,empty,loss,bias,s1,s2,s3,s4,s5,s10,s100,maxsize,missed,left,cpu\n");
  #pragma omp parallel for schedule(dynamic)
  for(int rep=1;rep<=R;rep++){
    mt19937_64 rng(seed+rep*1000003ULL+n); vector<double> x(n);
    for(auto&u:x)u=f.draw(rng); sort(x.begin(),x.end());
    double t0=omp_get_wtime(); Fit r;
    if(bw>0){ vector<double> xx(x); for(double t:x){xx.push_back(-t);xx.push_back(2-t);} sort(xx.begin(),xx.end()); double w0=1.0; (void)w0; Pilot g=getenv("BETA")?Pilot(x,bw,0):Pilot(xx,bw,true); g.lo=0; g.hi=1; g.shift(); Solver<Pilot> S(g,x,.25*g.w); r=S.fit(); }
    else { Solver<Density> S(f,x,cutof(name)); S.wide=name=="cauchy"; r=S.fit(); }
    int q[8]={0},mx=0; for(int k:r.size){for(int j=1;j<=5;j++)q[j]+=k==j;q[6]+=k>10;q[7]+=k>100;mx=max(mx,k);}
    #pragma omp critical
    {printf("%s,%d,%d,%g,%d,%d,%.12g,%.12g,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%.2f\n",v[2],n,rep,bw,r.occ,r.empty,r.loss,r.bias,
      q[1],q[2],q[3],q[4],q[5],q[6],q[7],mx,r.first,r.left,omp_get_wtime()-t0);fflush(stdout);}
  }
}
