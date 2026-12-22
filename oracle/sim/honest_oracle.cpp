#include <cmath>
#include <random>
#include <vector>
#include <cstdio>
#include <algorithm>
using namespace std;
// f=.5+x or .5+1.5*x^2. Midpoint expansion gives exact interval ISE.
struct Fit {double loss=0,approx=0; int bins=0;};
Fit solve(const vector<double>& u,int g,bool quad){
 int n=u.size();
 vector<int> N(g+1);
 vector<Fit> d(g+1);
 for(int j=1;j<=g;j++){
  double x=double(j)/g;
  double F=.5*x*(1+(quad?x*x:x));
  N[j]=lower_bound(u.begin(),u.end(),F)-u.begin();
  Fit best{1e10,0,0};
  for(int i=j-1;i>=0;i--){
   double h=double(j-i)/g,c=x-h/2;
   double avg=.5+(quad?1.5*c*c+h*h/8:c);
   double a=h*h*h*(quad?.75*c*c+h*h/80:1./12);
   // Within-interval approximation error increases under inclusion.
   if(a>best.loss) break;
   double r=double(N[j]-N[i])/n-h*avg;
   double v=d[i].loss+a+r*r/h;
   if(v<best.loss-1e-14 || (abs(v-best.loss)<=1e-14 && d[i].bins+1<best.bins))
    best={v,d[i].approx+a,d[i].bins+1};
  }
  d[j]=best;
 }
 return d[g];
}
int main(){
 puts("rep,n,model,grid,G,ise,approx,bins");
 #pragma omp parallel for schedule(dynamic) num_threads(8)
 for(int rep=1;rep<=120;rep++){
  mt19937_64 rng(821739+rep);
  for(int n=128;n<=4096;n*=2){
   vector<double> u(n);
   for(auto& v:u) v=generate_canonical<double,53>(rng);
   sort(u.begin(),u.end());
   for(int q:{0,1}){
    double last=1e9;
    for(int g:{n/2,n,2*n}){
     auto a=solve(u,g,q);
     if(a.loss>last+1e-10 || a.bins<1 || a.approx>a.loss+1e-10) abort();
     last=a.loss;
     printf("%d,%d,%s,%.1f,%d,%.15g,%.15g,%d\n",rep,n,q?"quadratic":"linear",double(g)/n,g,a.loss,a.approx,a.bins);
    }
   }
  }
 }
}
