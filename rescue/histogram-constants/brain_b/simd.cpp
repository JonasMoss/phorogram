#include <bits/stdc++.h>
using namespace std;
int main(int argc,char **argv){
 int n=atoi(argv[1]),K=atoi(argv[2]);double st=4./n;
 vector<double>a(2*n+1);vector<int>ord(2*n+1);
 mt19937_64 g(9876);
 normal_distribution<double>z(0,sqrt(st));double c=0,r=0,r2=0,r3=0,c3=0,u2w2=0,uw=0,cl=0,cu=0,um=0,m3=0;
 for(int it=0;it<K;it++){
   a[n]=0;
   for(int i=1;i<=n;i++){a[n-i]=a[n-i+1]+z(g);a[n+i]=a[n+i-1]+z(g);}
   for(int i=0;i<=2*n;i++) a[i]-=st*st*(i-n)*(i-n);
   int p=0;
   for(int i=0;i<=2*n;i++){
      while(p>=2&&(a[ord[p-1]]-a[ord[p-2]])*(i-ord[p-1])<=(a[i]-a[ord[p-1]])*(ord[p-1]-ord[p-2]))--p;
      ord[p++]=i;
   }
   int j=0;while(ord[j+1]<=n)j++;
   double u=(n-ord[j])*st,w=(ord[j+1]-n)*st,d=(a[ord[j]]*w+a[ord[j+1]]*u)/(u+w)+.5826*sqrt(st),R=d+u*w;
   if(it%1==0)cout<<d<<" "<<R<<" "<<u<<" "<<w<<"\n";c+=d;r+=R;r2+=R*R;r3+=R*R*R;c3+=d*d*d;uw+=u*w;u2w2+=u*u*w*w;cl+=d*d*u*w;cu+=d*u*u*w*w;um+=pow(u*w,3);m3+=pow(*max_element(a.begin(),a.end())+.5826*sqrt(st),3);
 }
 cerr<<setprecision(9)<<c/K<<" "<<r/K<<" "<<r2/K<<" "<<r3/K<<" "<<c3/K<<" "<<uw/K<<" "<<u2w2/K<<" "<<cl/K<<" "<<cu/K<<" "<<um/K<<" "<<m3/K<<endl;
}
