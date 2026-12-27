// Two-state secant experiment. See ../../notes/knot-tilt.md.
#define HOMOGENEOUS_LIBRARY
#include "cover.cpp"
#include <cassert>
#ifdef HOLDOUT
constexpr array<double,1> q{.225};
#elif RATE==64 && !defined(REFINE)
constexpr array<double,6> q{-.6,-.3,.25,.4,.55,.7};
#else
constexpr array<double,6> q{-.4,.10,.15,.20,.25,.30};
#endif
using Tilt=array<double,q.size()>;
struct Sample : Grid {
  vector<double> high,time;
  Sample(unsigned seed):Grid(seed),high(n),time(n){
#ifdef REFINE
    // Simulate each coarse cell using an independent sequence of subcells.
    // Retain the true minimum and the largest sampled grid ordinate.
    mt19937_64 gen(seed+10000000);
    uniform_real_distribution<double> unif;
    constexpr double step=h/REFINE;
    for(int j=0;j<=n;j++){
      double u=w[j];low[j]=INFINITY;
      for(int k=0;k<REFINE;k++){
        double a=pow(sin(acos(-1.)*.5*unif(gen)),2);
        double b=u-sqrt(-2*a*step*log(1-unif(gen)));
        if(b<low[j]){low[j]=b;x[j]=j*h+(k+a)*step;}
        u=b+sqrt(-2*(1-a)*step*log(1-unif(gen)));
        if(j<n && (k==0 || u>high[j])){high[j]=u;time[j]=j*h+(k+1)*step;}
      }
      w[j+1]=u;
      if(j<n)area[j+1]=area[j]+(u+w[j])*h;
    }
#endif
  }
};
Tilt bounds(const Sample& g){
  double t=pow(1.58,1.5),p=.24,z=pow(p*t,2./3.)/t;
  // Feasible paths on grid, minima and (optionally) fine-grid peaks.
  vector<double> x,y;
  auto add=[&](double u,double v){x.push_back(u);y.push_back(v);};
  for(int i=0;i<n;i++){
    add(i*h,g.w[i]);
    add(g.x[i],g.low[i]);
#ifdef REFINE
    if(g.time[i]<(i+1)*h){
      add(g.time[i],g.high[i]);
      if(x.back()<g.x[i]){
        iter_swap(x.end()-1,x.end()-2);iter_swap(y.end()-1,y.end()-2);
      }
    }
#endif
  }
  add(T,g.w[n]);
  assert(is_sorted(x.begin(),x.end()));
  vector<double> a(x.size(),-INFINITY);
  a[0]=0;
  int start=0,end=0;
  for(int j=1;j<int(x.size());j++){
    while(x[j]-x[start]>10)start++;
    while(x[j]-x[end]>=1)end++;
    for(int i=start;i<end;i++){
      double l=x[j]-x[i],dw=y[j]-y[i];
      a[j]=max(a[j],a[i]+dw*dw/(t*l)-t*l*l*l/12-l*(y[i]+y[j])-p/t);
    }
  }
  double A=(a.back()+g.area[n])/T;
  vector<array<double,2>> v(n+1);
  vector<array<Tilt,2>> d(n+1);
  Tilt best;best.fill(-INFINITY);
  for(int j=0;j<=n;j++){
    double u=g.w[j],w=g.w[j+1],b=g.low[j];
    double logtail=log(-expm1(-2*(u-b)*(w-b)/h));
    assert(isfinite(logtail));
    v[j]={b,(u+w+sqrt((u-w)*(u-w)-2*h*logtail))/2};
    if(j>K*rate)for(auto &s:d[j])s.fill(-INFINITY);
    for(int i=max(0,j-K*rate);i<=j-rate;i++){
      double l=(j-i)*h,f=T/(T-l+h),inv=1/(t*l);
      double base=g.area[j]-g.area[i]-t*l*l*l/12-p/t+z*l;
      for(int r=0;r<2;r++)for(int s=0;s<2;s++){
        double dw=v[j][s]-v[i][r],noise=dw*dw*inv;
        double c=(base-l*(v[j][s]+v[i][r])+noise)*f,beta=(1/t-noise)*f;
        for(size_t k=0;k<q.size();k++)
          d[j][s][k]=max(d[j][s][k],d[i][r][k]+(c+q[k]*beta));
      }
    }
    if(j>=n-K*rate)for(auto &s:d[j])for(size_t k=0;k<q.size();k++)best[k]=max(best[k],s[k]);
  }
  for(size_t k=0;k<q.size();k++)best[k]=cbrt(t)*(A+z-best[k]/T-t*h*h/12-1e-7)/q[k];
  return best;
}
int main(){
  vector<Tilt> data(REPS);
  #pragma omp parallel for
  for(int i=0;i<REPS;i++)data[i]=bounds(Sample(SEED+i));
  cout<<setprecision(13)<<"rep,q,estimate\n";
  for(int i=0;i<REPS;i++)for(size_t k=0;k<q.size();k++)cout<<i<<','<<q[k]<<','<<data[i][k]<<'\n';
}
