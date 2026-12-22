// Exact finite grid DP for f(x)=1/2+x, x in [0,1]. Rows paired by (n,rep).
// All costs multiplied by n. Compile with g++ -O3 -fopenmp -static.
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>
using namespace std;
struct Fit {double cost, bias, small_length; int bins,occupied,small;};
Fit solve(const vector<double>& u,int r,int q,bool prune=true) {
 const int n=r*r*r, g=r*q;
 vector<int> N(g+1),parent(g+1),count(g+1);
 vector<double> z(g+1),d(g+1),bias(g+1),inv(g+1);
 for(int j=1;j<=g;j++){
   double x=double(j)/g, F=.5*x*(1+x);
   N[j]=lower_bound(u.begin()+N[j-1],u.end(),F)-u.begin();
   z[j]=N[j]-n*F;
   double h=double(j)/q;
   bias[j]=h*h*h/12;
   inv[j]=double(g)/(n*double(j));
 }
 for(int j=1;j<=g;j++){
   double best=1e100;
   int prev=-1;
   for(int k=1;k<=j;k++){
     if(prune && bias[k]>best) break;
     int i=j-k;
     double delta=z[j]-z[i];
     double v=d[i]+bias[k]+delta*delta*inv[k];
     if(v<best || (v==best && count[i]<count[prev])) {best=v;prev=i;}
   }
   d[j]=best; parent[j]=prev; count[j]=count[prev]+1;
 }
 Fit out{d[g],0,0,count[g],0,0};
 for(int j=g;j>0;j=parent[j]){
   int k=j-parent[j];
   out.bias+=bias[k];
   out.occupied+=N[j]>N[parent[j]];
   if(10*k<q) {out.small++;out.small_length+=double(k)/g;}
 }
 return out;
}
int main(){
 puts("rep,n,r,q,G,scaled,bias,bins,occupied,small,small_length");
 #pragma omp parallel for schedule(dynamic) num_threads(10)
 for(int rep=1;rep<=160;rep++){
  for(int r:{8,16,32,64}){
   int n=r*r*r;
   mt19937_64 rng(76231451ULL+rep*1000003ULL+n);
   vector<double> u(n);
   for(double &v:u) v=generate_canonical<double,53>(rng);
   sort(u.begin(),u.end());
   double last=1e100;
   for(int q=2;q<=(r==8?4096:r==16?2048:512);q*=2){
     Fit a=solve(u,r,q);
     if(a.cost>last+1e-8 || a.cost+1e-9<a.bias) abort();
     if(rep<=4 && r*q<=4096){
       auto exact=solve(u,r,q,false);
       if(exact.cost!=a.cost || exact.bins!=a.bins) abort();
     }
     last=a.cost;
     printf("%d,%d,%d,%d,%d,%.14g,%.14g,%d,%d,%d,%.12g\n",rep,n,r,q,r*q,
            a.cost/r,a.bias/r,a.bins,a.occupied,a.small,a.small_length);
   }
  }
 }
}
