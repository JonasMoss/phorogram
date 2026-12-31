// Nested uniform lattices in floor units. Exact score pruning by splitting.
#include <algorithm>
#include <cmath>
#include <iomanip>
#include <iostream>
#include <random>
#include <vector>
#include <sstream>
#include <cassert>
using namespace std;
struct Stats { double count=0,bias=0,noise=0,cross=0,stuck=0,fall=0; };
Stats fit(const vector<double>& w,int rate,double floor,double price,bool prune=true,vector<int>* cuts=nullptr){
  int n=w.size()-1;
  double h=floor/rate;
  vector<double> dp(n+1,-INFINITY),inv(n+1),len(n+1),bias(n+1);
  vector<int> pred(n+1,-1),expire(n+1,n+1),active;
  for(int j=1;j<=n;j++){len[j]=j*h;inv[j]=1/len[j];bias[j]=pow(len[j],3)/12;}
  vector<double> candidate(n+1);
  dp[0]=0;
  for(int j=rate;j<=n;j++){
    if(isfinite(dp[j-rate]))active.push_back(j-rate);
    int k=0;
    for(int i:active){
      if(expire[i]<=j)continue;
      active[k++]=i;
      double z=w[j]-w[i];
      double score=dp[i]+z*z*inv[j-i]-bias[j-i]-len[j-i]*(w[j]+w[i])-price;
      if(score>dp[j]){dp[j]=score;pred[j]=i;}
      candidate[i]=score;
    }
    active.resize(k);
    // Use the completed optimum at j, even for candidates visited before
    // its winning predecessor. A split at j dominates from j+rate on.
    if(prune) for(int i:active)
      if(candidate[i]+price+1e-8<dp[j])expire[i]=min(expire[i],j+rate);
  }
  if(cuts) { cuts->clear(); cuts->push_back(n); }
  Stats v;
  double next=INFINITY;
  for(int j=n;j;){
    int i=pred[j];assert(i>=0);
    double z=w[j]-w[i],l=len[j-i],height=(i+j)*h/2+z/l;
    v.count++;v.bias+=bias[j-i];v.noise+=z*z/l;v.cross-=l*(w[i]+w[j]);
    v.stuck+=(j-i==rate);v.fall+=(height>next);next=height;
    if(cuts) cuts->push_back(i);
    j=i;
  }
  if(cuts) reverse(cuts->begin(),cuts->end());
  assert(abs(dp[n]-(v.noise-v.bias+v.cross-price*v.count))<1e-6);
  for(int j=1;j<=n;j++)v.cross+=h*(w[j-1]+w[j]);
  return v;
}
#ifndef KNOT_LIBRARY
int main(int argc,char**argv){
  int top=stoi(argv[1]),T=stoi(argv[2]),rep=stoi(argv[3]),seed=stoi(argv[4]);
  bool focus=argc>5;
  vector<string> data(rep);
  #pragma omp parallel for schedule(dynamic)
  for(int r=0;r<rep;r++){
    mt19937_64 engine(seed+r);
    normal_distribution<double> norm;
    vector<double> path(T*top+1);
    for(int j=1;j<=T*top;j++)path[j]=path[j-1]+norm(engine)/sqrt(top);
    ostringstream out;out<<setprecision(14);
    for(int rate=top;rate>=16;rate/=2){
      if(!focus && rate!=top)continue;
      for(double d:{1.42,1.58,1.74}){
        if(focus && d!=1.58)continue;
        vector<double>w(T*rate+1);
        for(int j=0;j<=T*rate;j++)w[j]=sqrt(d)*path[j*(top/rate)];
        for(double p:{0.,.24,.48}){
          if(focus && p!=.24)continue;
          auto a=fit(w,rate,d,p);
          if(rate<=64 && r<3){
            auto b=fit(w,rate,d,p,false);
            assert(a.noise==b.noise && a.bias==b.bias);
          }
          out<<r<<','<<rate<<','<<d<<','<<p<<','<<T*d<<','<<a.count<<','<<a.bias<<','<<a.noise<<','<<a.cross<<','<<a.stuck<<','<<a.fall<<'\n';
        }
      }
    }
    data[r]=out.str();
  }
  cout<<"rep,rate,delta,price,L,m,B,N,minus2X,floor_bins,down_jumps\n";
  for(auto&s:data)cout<<s;
}
#endif
