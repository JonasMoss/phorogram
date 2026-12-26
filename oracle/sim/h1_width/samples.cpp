// Grid checks of the fixed-width L2 law, including an interval of zeros.
// g++ -std=c++17 -O3 -fopenmp samples.cpp -o /tmp/h1test
#include <algorithm>
#include <array>
#include <cmath>
#include <iostream>
#include <iomanip>
#include <random>
#include <vector>
using namespace std;
constexpr int reps=96, powers=4;
struct Density {
  int id;
  // x^.6 times 1.6, or two triangular pieces separated by a dead zone.
  double integral(double x,int k) const {
    if(id==0)return pow(1.6,k)*pow(x,1+.6*k)/(1+.6*k);
    auto left=[&](double u){return pow(8.,k)*(pow(.5,k+1)-pow(max(0.,.5-u),k+1))/(k+1);};
    // On [0,1/4], density 4(1-4x); on [3/4,1] its reflection.
    return .5*(left(2*x)+left(.5)-left(2*(1-x)));
  }
};
struct Result {double loss,zero;};
int main(){
  cout<<setprecision(10)<<"density,n,mesh_divisor,alpha,scaled_ise,se,scaled_on_zero,paired_delta_vs_ls,paired_se\n";
  for(int id:{0,1})for(int D:{16,32,64}){
    Density f{id};
    const int M=16*D,n=D*D*D;
    vector<double> F(M+1);
    for(int j=0;j<=M;j++)F[j]=f.integral(double(j)/M,1);
    if(abs(F.back()-1)>1e-10 || abs(F.front())>1e-10)return 1;
    vector<array<array<Result,powers>,2>> results(reps);
    #pragma omp parallel for
    for(int rep=0;rep<reps;rep++){
      mt19937_64 rng(45678+id*10000+D*100+rep);
      vector<int> N(M+1);
      for(int j=1;j<M;j++){
        double p=(F[j]-F[j-1])/(1-F[j-1]);
        N[j]=N[j-1]+binomial_distribution<int>(n-N[j-1],p)(rng);
      }
      N[M]=n;
      for(int step:{1,2}){
        vector<array<double,powers>> score(M+1);
        vector<array<int,powers>> parent(M+1);
        for(int j=16;j<=M;j+=step){
          score[j].fill(-INFINITY);
          for(int i=0;i<=j-16;i+=step){
            if(i>0 && i<16)continue;
            double count=N[j]-N[i],L=double(j-i)/M,g=count/(n*L);
            double q[]={count?2*count*log(g):0,count*g,count*g*g/3,count*g*g*g/6};
            double penalty=2*(1-count/n);
            for(int a=0;a<powers;a++,penalty*=g){
              double val=score[i][a]+q[a]-penalty;
              if(val>score[j][a]){score[j][a]=val;parent[j][a]=i;}
            }
          }
        }
        for(int a=0;a<powers;a++){
          double loss=f.integral(1,2),zero=0;
          for(int j=M;j;){
            int i=parent[j][a];
            double L=double(j-i)/M,g=(N[j]-N[i])/(n*L);
            loss+=g*g*L-2*g*(F[j]-F[i]);
            if(id)zero+=g*g*max(0.,min(.75,double(j)/M)-max(.25,double(i)/M));
            j=i;
          }
          results[rep][step-1][a]={loss*D*D,zero*D*D};
        }
      }
    }
    for(int step:{2,1})for(int a=0;a<powers;a++){
      double v=0,s=0,z=0,d=0,s2=0;
      for(auto &row:results){
        auto x=row[step-1][a]; if(!(x.loss>=x.zero-1e-8))return 2;
        double diff=x.loss-row[step-1][1].loss;
        v+=x.loss;s+=x.loss*x.loss;z+=x.zero;d+=diff;s2+=diff*diff;
      }
      auto se=[](double sum,double sum2){return sqrt(max(0.,sum2-sum*sum/reps)/(reps*(reps-1)));};
      cout<<(id?"gap":"cusp")<<','<<n<<','<<16/step<<','<<a<<','<<v/reps<<','<<se(v,s)<<','<<z/reps<<','<<d/reps<<','<<se(d,s2)<<'\n';
    }
  }
}
