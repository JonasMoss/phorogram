// Local model dS = x dx + dW on [0,L]: least squares partition with bins >= d and price lam per bin (exact, on a mesh d/2, bins <= 14).
// ./local L 1/d paths seed lam...   prints 1/d, lam, true cost per length, standard error, bins per length, bins shorter than 1/2 per length, noise per length in those
#include <bits/stdc++.h>
using namespace std;int main(int c,char**v){int L=atoi(v[1]),k=atoi(v[2]),R=atoi(v[3]);mt19937_64 g(atoi(v[4]));normal_distribution<double>z;int m=2*k,N=L*m,d=2,D=14*m;vector<double>W(N+1),V(N+1);vector<int>P(N+1);
 int K=c-5;vector<array<double,5>>A(K);for(int q=0;q<R;q++){for(int i=1;i<=N;i++)W[i]=W[i-1]+z(g)/sqrt(m);
  for(int a=0;a<K;a++){double lam=atof(v[5+a]);V[0]=0;V[1]=1e18;for(int j=2;j<=N;j++){double b=1e18;int p=0;for(int i=max(0,j-D);i<=j-d;i++){double l=(double)(j-i)/m,x=(i+j)*.5/m,w=W[j]-W[i];double e=V[i]+l*l*l/12-w*w/l-2*x*w+lam;if(e<b)b=e,p=i;}V[j]=b;P[j]=p;}
   double t=0,n=0,s=0,u=0;for(int j=N;j;j=P[j]){double l=(double)(j-P[j])/m,w=W[j]-W[P[j]];t+=l*l*l/12+w*w/l;n++;if(l<.5)s++,u+=w*w/l;}auto&x=A[a];x[0]+=t/L;x[1]+=t*t/L/L;x[2]+=n/L;x[3]+=s/L;x[4]+=u/L;}}
 for(int a=0;a<K;a++){auto x=A[a];printf("%d,%s,%.3f,%.3f,%.3f,%.3f,%.3f\n",k,v[5+a],x[0]/R,sqrt(max(0.,x[1]/R-x[0]*x[0]/R/R)/R),x[2]/R,x[3]/R,x[4]/R);}}
