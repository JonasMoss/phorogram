// Local experiment dY = x dx + dW. Exact optimisation over every grid partition.
// g++ -O3 -std=c++17 local.cpp -o /tmp/fixed && /tmp/fixed > local.csv
#include <cmath>
#include <iostream>
#include <iomanip>
#include <random>
#include <vector>
using namespace std;
struct Path { double cost, bias, noise; int bins; };
int main(){
  mt19937_64 rng(42117);
  normal_distribution<double> normal;
  cout << "length,mesh,rep,c,price,loss,bias,noise,count_per_length\n";
  cout << setprecision(12);
  for(int rep=0;rep<48;++rep){
    vector<double> w(64*32+1);
    for(size_t i=1;i<w.size();++i) w[i]=w[i-1]+normal(rng)/sqrt(32.);
    for(int rate:{8,16,32}){
      int n=64*rate;
      vector<double> a(n+1);
      for(int i=0;i<=n;++i) a[i]=w[i*(32/rate)];
      for(double c:{0.25,0.5,1.,1.5,2.,3.}){
        const int m=round(rate*c);
        vector<double> prices={0,2,4,6,8,10,14};
        vector<vector<Path>> dp(prices.size(),vector<Path>(n+1,{INFINITY,0,0,0}));
        for(auto &row:dp) row[0]={0,0,0,0};
        for(int j=m;j<=n;++j){
          for(int i=0;i<=j-m;++i){
            if(i>0 && i<m) continue;
            double len=double(j-i)/rate, dw=a[j]-a[i];
            double B=len*len*len/12, N=dw*dw/len;
            // Drop the common 2 integral x dW.
            double fit=B-N-double(i+j)/rate*dw;
            for(size_t p=0;p<prices.size();++p){
              auto &row=dp[p];
              double val=row[i].cost+fit+prices[p];
              if(val<row[j].cost)
                row[j]={val,row[i].bias+B,row[i].noise+N,row[i].bins+1};
            }
          }
          if(j==32*rate || j==64*rate){
            double L=double(j)/rate;
            for(size_t p=0;p<prices.size();++p){
              auto x=dp[p][j];
              cout<<L<<','<<1./rate<<','<<rep<<','<<c<<','<<prices[p]<<','
                  <<(x.bias+x.noise)/L<<','<<x.bias/L<<','<<x.noise/L<<','<<x.bins/L<<'\n';
            }
          }
        }
      }
    }
  }
}
