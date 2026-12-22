// Fine uniform grids for f(x)=1/2+x. Compile with g++ -O3 -fopenmp -static.
// Group candidate endpoints by their cumulative count. For each pair of
// groups the cost matrix is Monge, so the leftmost minimizer is monotone.
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>
using namespace std;
struct Fit {double cost,bias; int bins,occupied;};
struct DP {
 vector<double> z,b,inv,d;
 vector<int> p,N,lo,hi;
 double val(int i,int j) const {
   double r=z[j]-z[i];
   return d[i]+b[j-i]+r*r*inv[j-i];
 }
 void rows(int l,int r,int a,int c){
   if(l>r)return;
   if(a==c){
     for(int j=l;j<=r;++j){
       double v=val(a,j);
       if(v<d[j]){p[j]=a;d[j]=v;}
     }
     return;
   }
   int j=(l+r)/2, best=a;
   double v=val(a,j);
   for(int i=a+1;i<=c;i++){
     double y=val(i,j);
     if(y<v){v=y;best=i;}
   }
   if(v<d[j]){p[j]=best;d[j]=v;}
   rows(l,j-1,a,best);
   rows(j+1,r,best,c);
 }
 Fit fit(const vector<double>& u, int g,bool check){
   int n=u.size();
   z.resize(g+1); b.resize(g+1); inv.resize(g+1); p.resize(g+1);
   d.assign(g+1,1e100); N.resize(g+1);
   lo.assign(n+1,g+1); hi.assign(n+1,-1);
   for(int j=0,k=0;j<=g;j++){
     double t=double(j)/g,F=.5*t*(1+t);
     while(k<n && u[k]<F) ++k;
     N[j]=k; lo[k]=min(lo[k],j); hi[k]=j;
     z[j]=k-n*F;
     b[j]=n*t*t*t/12;
     if(j)inv[j]=1/(n*t);
   }
   d[0]=0;
   for(int i=1;i<=hi[0];i++){p[i]=0;d[i]=val(0,i);}
   // After any occupied bin, an empty final bin is strictly dominated
   // by merging. A prefix with count zero needs only one empty bin.
   for(int k=1;k<=n;k++) if(hi[k]>=0){
     double upper=1e100;
     for(int h=k-1;h>=0;h--) if(hi[h]>=0){
       if(b[lo[k]-hi[h]]>upper)break;
       rows(lo[k],hi[k],lo[h],hi[h]);
       if(upper==1e100 || (k-h)%8==0)
         upper=*max_element(d.begin()+lo[k],d.begin()+hi[k]+1);
     }
   }
   if(check){
     for(int j=1;j<=g;j++){
       double v=1e100;
       for(int i=0;i<j;i++)v=min(v,val(i,j));
       if(abs(v-d[j])>1e-9)abort();
     }
   }
   Fit res{d[g],0,0,0};
   double back=0;
   for(int j=g;j>0;j=p[j]){
     if(p[j]>=j)abort();
     ++res.bins;
     if(N[j]!=N[p[j]])++res.occupied;
     back+=val(p[j],j)-d[p[j]];
     res.bias+=b[j-p[j]];
   }
   if(abs(back-res.cost)>1e-8)abort();
   return res;
 }
};
int main(int argc,char**argv){
 int R=argc>1?atoi(argv[1]):160;
 puts("rep,n,G,relative,occupied,scaled");
 #pragma omp parallel for schedule(dynamic) num_threads(10)
 for(int rep=1;rep<=R;rep++){
   DP dp;
   for(int n:{32,64,128,256}){
     mt19937_64 rng(98563174ULL+rep*1000003ULL+n);
     vector<double> u(n);
     for(auto &v:u)v=generate_canonical<double,53>(rng);
     sort(u.begin(),u.end());
     double last=1e100;
     for(int g=n;g<=((n<=64)?16:((n==128)?8:4))*n*n;g*=2){
       Fit a=dp.fit(u,g,rep<=4 && g<=4096);
       if(a.cost>last+1e-8)abort();
       last=a.cost;
       printf("%d,%d,%d,%.12g,%d,%.12g\n",rep,n,g,double(g)/(n*n),
              a.occupied,a.cost/cbrt(double(n)));
     }
   }
 }
}
