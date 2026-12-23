// oracle histogram for f=1/2+x with q candidate knots per gap. stdin: n q, then sorted sample. prints loss and knots
#include <bits/stdc++.h>
using namespace std;int main(){int n,q;while(cin>>n>>q){vector<double>X(n);for(auto&x:X)cin>>x;vector<double>t{0};vector<double>N{0};double p=0;for(int i=0;i<=n;i++){double e=i<n?X[i]:1;for(int k=1;k<=q;k++){t.push_back(p+(e-p)*k/q);N.push_back(double(i)/n);}if(i<n){t.push_back(e);N.push_back(double(i+1)/n);}p=e;}
 int m=t.size();vector<double>G(m),V(m,1e18);vector<int>P(m);for(int j=0;j<m;j++)G[j]=(t[j]+t[j]*t[j])/2;V[0]=0;double *T=t.data(),*M=N.data(),*g=G.data(),*v=V.data();
 for(int j=1;j<m;j++){int lo=lower_bound(t.begin(),t.end(),t[j]-.55)-t.begin();double b=1e18;
  #pragma omp simd reduction(min:b)
  for(int i=lo;i<j;i++){double w=T[j]-T[i]+1e-14,d=M[j]-M[i],H=d/w,y=v[i]+H*(d-2*(g[j]-g[i]));b=b<y?b:y;}
  for(int i=j-1;i>=lo;i--){double w=T[j]-T[i]+1e-14,d=M[j]-M[i],H=d/w,y=v[i]+H*(d-2*(g[j]-g[i]));if(y<=b+1e-13){P[j]=i;break;}}v[j]=b;}
 printf("%.10f",V[m-1]+(1.5*1.5*1.5-.125)/3);vector<double>K;for(int j=m-1;;j=P[j]){K.push_back(t[j]);if(!j)break;}reverse(K.begin(),K.end());for(double k:K)printf(" %.12f",k);puts("");fflush(stdout);}}
