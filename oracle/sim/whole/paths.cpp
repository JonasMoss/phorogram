// For a target specified by cell probabilities, add the common integral
// of the squared cell averages so every edge cost is nonnegative.
#include <vector>
#include <cmath>
#include <algorithm>
extern "C" __declspec(dllexport)
void whole_dp(int *size, double *emp, double *target, int *parent){
 const int m=*size;
 std::vector<double> d(m+1), sq(m+1);
 for(int j=1;j<=m;j++){
   double y=target[j]-target[j-1];
   sq[j]=sq[j-1]+y*y;
   double best=1e100;
   int prev=0;
   for(int i=j-1;i>=0;--i){
     double q=target[j]-target[i], r=(emp[j]-emp[i])-q;
     double inv=1./(j-i);
     double a=(sq[j]-sq[i])-q*q*inv;
     // Within-interval approximation loss increases as i moves left.
     if(a>best+1e-14) break;
     double v=d[i]+a+r*r*inv;
     if(v<=best){best=v;prev=i;}
   }
   d[j]=best; parent[j]=prev;
 }
}
