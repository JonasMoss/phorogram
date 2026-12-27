#include<bits/stdc++.h>
using namespace std;
int main(int argc,char**argv){
 int n=atoi(argv[1]),K=atoi(argv[2]);double st=4./n;
 vector<double>a(2*n+1),x;vector<int>ord(2*n+1);
 mt19937_64 g(9876);
 normal_distribution<double>z(0,sqrt(st));
 auto one=[&](double sign){
   double l=.66,d,r,u,w,best=0;
   for(int j=0;j<10;j++){
      x=a;
      for(int i=0;i<=2*n;i++)x[i]=a[i]*sign-l*st*st*(i-n)*(i-n);
      int p=0;
      for(int i=0;i<=2*n;i++){
        while(p>=2&&(x[ord[p-1]]-x[ord[p-2]])*(i-ord[p-1])<=(x[i]-x[ord[p-1]])*(ord[p-1]-ord[p-2]))--p;
        ord[p++]=i;
      }
      int idx=0;while(ord[idx+1]<=n)idx++;
      u=(n-ord[idx])*st;w=(ord[idx+1]-n)*st;
      d=(x[ord[idx]]*w+x[ord[idx+1]]*u)/(u+w)+.5826*sqrt(st);
      r=d+l*u*w;
      best=max(best,r*r-u*w);
      if(abs(1/(2*r)-l)<.00001)break;
      l=1/(2*r);
   }
   return best;
 };
 double sm=0,p=0;for(int it=0;it<K;it++){
   a[n]=0;
   for(int i=1;i<=n;i++){a[n-i]=a[n-i+1]+z(g);a[n+i]=a[n+i-1]+z(g);}
   double c1=one(1),c2=one(-1);
   cout<<c1<<" "<<c2<<"\n";
 }
}
