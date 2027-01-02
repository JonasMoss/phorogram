// Reuse the Brownian grid and the exact lower comparator of cover.cpp.
#define FOCUS
#define HOMOGENEOUS_LIBRARY
#include "cover.cpp"
constexpr array<double,5> tilts{1.,.85,.8,.75,.7};
constexpr int nq=tilts.size(), dim=nq*np;
using Batch=array<double,dim>;
using Report=array<Values,nq>;

Report paired(const Grid &g,double t){
  vector<Row> f(n+2);
  vector<array<int,np>> pred(n+2);
  Row s,shift;
  for(int p=0;p<np;p++){
    s[p]=prices[p]/t;
    shift[p]=pow(prices[p]*t,2./3.)/t;
  }
  for(auto &a:f)a.fill(-INFINITY);
  f[0].fill(0);
  for(int j=1;j<=n+1;++j){
    double end=(j==n+1?T:g.x[j-1]),v=(j==n+1?g.w[n]:g.low[j-1]);
    for(int i=max(0,j-10*rate-2);i<j;i++){
      double l=end-(i==0?0:g.x[i-1]);
      if(l<1)break;
      if(l>10)continue;
      double u=(i==0?0:g.low[i-1]);
      double score=(v-u)*(v-u)/(t*l)-t*l*l*l/12-l*(u+v);
      for(int p=0;p<np;p++){
        double trial=f[i][p]+score-s[p];
        if(trial>f[j][p]){f[j][p]=trial;pred[j][p]=i;}
      }
    }
  }
  vector<Batch> d(n+1);
  Batch best;best.fill(-INFINITY);
  for(int j=0;j<=n;j++){
    Batch b;b.fill(j>K*rate?-INFINITY:0.);
    for(int i=max(0,j-K*rate);i<=j-rate;++i){
      double l=(j-i)*h, v=g.low[j],u=g.low[i];
      double bias=t*l*l*l/12;
      double score=g.area[j]-g.area[i]-l*(u+v)-2*bias;
      double factor=T/(T-l+h);
      double loss=(v-u)*(v-u)/(t*l)+bias;
      for(int q=0;q<nq;q++){
        double val=score+(1-tilts[q])*loss;
        for(int p=0;p<np;p++){
          int a=q*np+p;
          b[a]=max(b[a],d[i][a]+(val-s[p]+shift[p]*l)*factor);
        }
      }
    }
    d[j]=b;
    if(j>=n-K*rate)for(int a=0;a<dim;a++)best[a]=max(best[a],b[a]);
  }
  Report out;
  for(int p=0;p<np;p++){
    double dt=0,ds=0;
    for(int j=n+1;j;){
      int i=pred[j][p];
      double l=(j==n+1?T:g.x[j-1])-(i==0?0:g.x[i-1]);
      double dw=(j==n+1?g.w[n]:g.low[j-1])-(i==0?0:g.low[i-1]);
      dt-=dw*dw/(t*t*l)+l*l*l/12;
      ds-=1;
      j=i;
    }
    for(int q=0;q<nq;q++)
      out[q][p]={(f[n+1][p]+g.area[n]-best[q*np+p])/T+shift[p]-(1+tilts[q])*t*h*h/12,dt/T,ds/T};
  }
  return out;
}
int main(int argc,char**argv){
  unsigned seed=argc>1?stoul(argv[1]):713420;
  int reps=argc>2?stoi(argv[2]):128;
  vector<array<Report,slopes.size()>> results(reps);
  #pragma omp parallel for schedule(dynamic)
  for(int r=0;r<reps;r++){
    Grid g(seed+r);
    for(size_t k=0;k<slopes.size();k++)results[r][k]=paired(g,slopes[k]);
  }
  cout<<setprecision(15)<<"t,price,q,rep,gap,dt,ds\n";
  for(size_t k=0;k<slopes.size();k++)for(int p=0;p<np;p++)for(int q=0;q<nq;q++)
    for(int r=0;r<reps;r++){
      auto x=results[r][k][q][p];
      cout<<slopes[k]<<','<<prices[p]<<','<<tilts[q]<<','<<r<<','<<x.diff<<','<<x.dt<<','<<x.ds<<'\n';
    }
}
