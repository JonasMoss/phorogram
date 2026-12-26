// Local coordinates with width floor 1. Same paths for all slopes and prices.
// g++ -O3 -std=c++17 slopes.cpp -o /tmp/slopes && /tmp/slopes > slopes.csv
#include <cmath>
#include <iomanip>
#include <iostream>
#include <random>
#include <vector>
using namespace std;
struct State { double cost,loss; int bins; };
struct Stats {
  double x=0,xx=0;
  void add(double a){x+=a;xx+=a*a;}
  double se(int reps) const {return sqrt(max(0.,xx-x*x/reps)/(reps*(reps-1)));}
};
int main(){
#ifdef RAMP
  constexpr int R=120,L=128,rate=12,n=L*rate;
  const vector<double> slopes{0,1,2,3,4,5,6,8,10,12,16};
  const vector<double> prices{0,2,4,6,8,10,12,16,20,24,32,48};
  mt19937_64 gen(2718281);
  cout<<setprecision(12)<<"rep,length,theta,lambda,loss\n";
#else
  constexpr int R=96,L=64,rate=16,n=L*rate;
  const vector<double> slopes{0,.125,.5,1,2,3,4};
  const vector<double> prices{0,1,2,4,8};
  mt19937_64 gen(392712);
#endif
  normal_distribution<double> z;
  struct Result {Stats loss,delta,count;};
  vector<vector<Result>> results(slopes.size(),vector<Result>(prices.size()));
  for(int r=0;r<R;++r){
    vector<double>w(n+1);
    for(int j=1;j<=n;++j)w[j]=w[j-1]+z(gen)/sqrt(rate);
    for(size_t k=0;k<slopes.size();++k){
      const double theta=slopes[k];
      vector<vector<State>> paths(prices.size(),vector<State>(n+1,{INFINITY,0,0}));
      for(auto &p:paths)p[0]={0,0,0};
      for(int j=rate;j<=n;++j)for(int i=0;i<=j-rate;++i){
        if(i!=0 && i<rate)continue;
        double h=double(j-i)/rate, dw=w[j]-w[i];
        double B=theta*theta*h*h*h/12, N=dw*dw/h;
        double obj=B-N-theta*double(i+j)/rate*dw;
        for(size_t p=0;p<prices.size();++p){
          auto &row=paths[p];
          double v=row[i].cost+obj+prices[p];
          if(v<row[j].cost)row[j]={v,row[i].loss+B+N,row[i].bins+1};
        }
      }
      for(size_t p=0;p<prices.size();++p){
        auto x=paths[p][n];
        if(p && x.bins>paths[p-1][n].bins)return 1;
        if(!k && x.loss>paths[0][n].loss+1e-8)return 2;
#ifdef RAMP
        for(int length:{L/2,L}) cout<<r<<','<<length<<','<<theta<<','<<prices[p]<<','<<paths[p][length*rate].loss/length<<'\n';
#endif
        auto &t=results[k][p];
        t.loss.add(x.loss/L);
        t.delta.add((x.loss-paths[0][n].loss)/L);
        t.count.add(double(x.bins)/L);
      }
    }
  }
#ifndef RAMP
  cout<<setprecision(9)<<"theta,lambda,mean_loss,se,delta_vs_zero,paired_se,mean_count_density\n";
  for(size_t k=0;k<slopes.size();++k)for(size_t p=0;p<prices.size();++p){
    auto &t=results[k][p];
    cout<<slopes[k]<<','<<prices[p]<<','<<t.loss.x/R<<','<<t.loss.se(R)<<','
        <<t.delta.x/R<<','<<t.delta.se(R)<<','<<t.count.x/R<<'\n';
  }
#endif
}
