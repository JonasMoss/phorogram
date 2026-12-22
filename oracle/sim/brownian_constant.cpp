#include <random>
#include <vector>
#include <cmath>
#include <cstdio>
#include <algorithm>
using namespace std;
int main(){
 puts("rep,T,res,pinned,free");
 #pragma omp parallel for num_threads(8) schedule(dynamic)
 for(int r=1;r<=128;r++){
  mt19937_64 gen(73294+r);
  normal_distribution<double> normal;
  const int M=256;
  vector<double> w(128*M+1);
  for(int i=1;i<(int)w.size();i++) w[i]=w[i-1]+normal(gen)/sqrt(M);
  for(int k:{16,32,64,128,256}){
   int s=M/k;
   vector<double> a(128*k+1),b(a.size());
   for(int j=1;j<=128*k;j++){
    double p=1e20,q=1e20,f=1e20;
    bool report=j==16*k||j==32*k||j==64*k||j==128*k;
    for(int i=j-1;i>=0;i--){
     double t=double(j-i)/k,c=t*t*t/12;
     if(c>max(p,q) && (!report||c>f)) break;
     double z=w[j*s]-w[i*s],v=z*z/t;
     p=min(p,a[i]+c+v);
     q=min(q,b[i]+c+(i?v:0));
     if(report) f=min(f,b[i]+c);
    }
    a[j]=p;b[j]=q;
    if(report) printf("%d,%d,%d,%.12g,%.12g\n",r,j/k,k,p*k/j,f*k/j);
   }
  }
 }
}
