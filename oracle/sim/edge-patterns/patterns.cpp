// Open problem 6: least cost per unit of length on a line plus Brownian motion when the allowed edges repeat a pattern of two gaps
// (1+u)/r and (1-u)/r. Cost of a bin: h^3/12 + (dW)^2/h. u = 0 is equal spacing, the value phi(r). All u use the same path.
// g++ -O3 -march=native -ffast-math -std=c++17 patterns.cpp -o patterns
// usage: patterns r paths seed. Output: r, u, cost, se, cost minus that of u = 0, its se
#include <bits/stdc++.h>
using namespace std;
int main(int c,char**v){double r=atof(v[1]);int R=atoi(v[2]);mt19937_64 g(atoi(v[3]));normal_distribution<double>N;
 const vector<double> U{0,.2,.4,.6,.8};int K=U.size(),n=2*int(150*r),B=max(6,int(9*r)+4);vector<double>s(K),q(K),d(K),e(K);
 vector<vector<double>>t(K);vector<double>all;for(int k=0;k<K;k++){for(int i=0;i<=n;i++)t[k].push_back((i+(i%2?U[k]:0))/r);all.insert(all.end(),t[k].begin(),t[k].end());}
 sort(all.begin(),all.end());all.erase(unique(all.begin(),all.end()),all.end());vector<vector<int>>ix(K);
 for(int k=0;k<K;k++)for(double x:t[k])ix[k].push_back(lower_bound(all.begin(),all.end(),x)-all.begin());vector<double>W(all.size());
 for(int p=0;p<R;p++){for(size_t i=1;i<W.size();i++)W[i]=W[i-1]+N(g)*sqrt(all[i]-all[i-1]);double base=0;
  for(int k=0;k<K;k++){vector<double>o(n+1,1e300);o[0]=0;for(int j=1;j<=n;j++)for(int i=max(0,j-B);i<j;i++){double h=t[k][j]-t[k][i],w=W[ix[k][j]]-W[ix[k][i]];o[j]=min(o[j],o[i]+h*h*h/12+w*w/h);}
   double x=o[n]/t[k][n];if(!k)base=x;s[k]+=x;q[k]+=x*x;d[k]+=x-base;e[k]+=(x-base)*(x-base);}}
 for(int k=0;k<K;k++)printf("%.3f %.1f %.4f %.4f %.4f %.4f\n",r,U[k],s[k]/R,sqrt((q[k]/R-s[k]*s[k]/R/R)/R),d[k]/R,sqrt(max(0.,e[k]/R-d[k]*d[k]/R/R)/R));}
