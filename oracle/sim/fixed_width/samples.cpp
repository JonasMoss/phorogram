// Sample comparison with optimal deterministic regular MISE. Input ramp.csv on stdin.
#include <cmath>
#include <iostream>
#include <sstream>
#include <string>
#include <iomanip>
#include <random>
#include <algorithm>
#include <vector>
using namespace std;
struct Ramp {
  double b,z,sq,J;
  explicit Ramp(double p): b(12*p/(7+5*p)),z(4-5*b/3),sq((31*b/5+16*(1-b))/(z*z)),J(4*p/(b*b)){}
  double F(double x) const {
    if(x>=b)return 1-4*(1-x)/z;
    double h=1+x/b;
    return b*(h*h*h-1)/(3*z);
  }
  // MISE = ||f||^2 + m/n - (1+1/n)m sum p_i^2.
  pair<double,int> best(int n) const {
    double risk=sq;
    int bins=0;
    // Variance alone is at least (m-||f||^2)/n by Jensen.
    for(int m=1;m<=n*risk+sq;++m){
      double last=0,s=0;
      for(int i=1;i<=m;++i){
        double v=F(double(i)/m);
        s+=(v-last)*(v-last);
        last=v;
      }
      double r=sq+double(m)/n-(1.+1./n)*m*s;
      if(r<risk){risk=r;bins=m;}
    }
    return {risk,bins};
  }
};
int main(){
  string line;
  getline(cin,line);
  cout<<"mass,n,mesh_divisor,reps,regular_count,regular_mise,ratio,se\n"<<setprecision(9);
  mt19937_64 gen(722019);
  while(getline(cin,line)){
    replace(line.begin(),line.end(),',',' ');
    istringstream row(line);
    double p,theta,lambda;
    row>>p>>theta>>lambda;
    if(!(p==.05 || p==.1 || p==.2 || p==.25 || p==.3 || p==.4 || p==1))continue;
    Ramp f(p);
    for(int n:{125000,1000000}){
      auto [reg,bins]=f.best(n);
      double floor_width=cbrt(p*theta*theta/(n*f.J));
      constexpr int fine=16,reps=120;
      int M=int(fine/floor_width);
      vector<double> F(M+1),loglen(M+1),logmass(n+1);
      for(int i=1;i<=M;++i){ F[i]=f.F(double(i)/M); loglen[i]=log(double(i)/M); }
      for(int i=1;i<=n;++i)logmass[i]=i*log(double(i)/n);
      double sum[2]={},sum2[2]={};
      for(int r=0;r<reps;++r){
        vector<int> N(M+1);
        for(int i=1;i<M;++i)
          N[i]=N[i-1]+binomial_distribution<int>(n-N[i-1],(F[i]-F[i-1])/(1-F[i-1]))(gen);
        N[M]=n;
        for(int idx=0;idx<2;++idx){
          int step=idx?1:2;
          vector<double> score(M+1,-INFINITY),loss(M+1);
          score[0]=0;loss[0]=f.sq;
          for(int j=fine;j<=M;++j){
            if(j%step && j<M)continue;
            for(int i=0;i<=j-fine;i+=step){
              int k=N[j]-N[i];
              double next=score[i]+2*(logmass[k]-k*loglen[j-i])-lambda;
              if(next>score[j]){
                score[j]=next;
                double phat=double(k)/n;
                loss[j]=loss[i]+phat*(phat-2*(F[j]-F[i]))*M/(j-i);
              }
            }
          }
          if(!isfinite(score[M]) || loss[M]<0)return 1;
          double ratio=loss[M]/reg;
          sum[idx]+=ratio;sum2[idx]+=ratio*ratio;
        }
      }
      for(int k=0;k<2;k++)cout<<p<<','<<n<<','<<(k?16:8)<<','<<reps<<','<<bins<<','<<reg<<','
           <<sum[k]/reps<<','<<sqrt((sum2[k]-sum[k]*sum[k]/reps)/(reps*(reps-1)))<<endl;
    }
  }
}
