// multilevel estimate of C: level r=2: mean of phi(2); otherwise mean of phi(r/2)-phi(r) on the same path.
// V[j] is the least cost with a knot at j, so (V[end]-V[burn])/(end-burn) has no boundary term from the start.
#include <bits/stdc++.h>
using namespace std;
int main(int a,char**v){int Q=atoi(v[1]);double sec=atof(v[2]);const double maxb=7,len=60,burn=10;mt19937_64 g(1000+Q);normal_distribution<float>N;
 auto solve=[&](const vector<float>&U,int r){int M=U.size()-1;float h=1.f/r;int B=ceil(maxb*r);static map<int,array<vector<float>,2>>mem;auto&t=mem[r];if(t[0].empty()){t[0].resize(B+1);t[1].resize(B+1);for(int l=1;l<=B;l++){float L=l*h;t[0][B-l]=L*L*L/12;t[1][B-l]=1/L;}}
  vector<float>V(M+1);V[0]=0;for(int j=1;j<=M;j++){int lo=max(0,j-B),n=j-lo;float u=U[j],b=1e30f;const float*c=&t[0][B-n],*il=&t[1][B-n],*vv=&V[lo],*uu=&U[lo];
   #pragma omp simd reduction(min:b)
   for(int i=0;i<n;i++){float x=u-uu[i],y=vv[i]+c[i]+x*x*il[i];b=b<y?b:y;} V[j]=b;}
  return (double(V[M])-V[int(burn*r)])/(len-burn);};
 double s=0,s2=0;long k=0;auto t0=chrono::steady_clock::now();int M=len*Q;float sd=sqrt(1./Q);vector<float>U(M+1),W(M/2+1);
 while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<sec){double w=0;U[0]=0;for(int i=1;i<=M;i++){w+=sd*N(g);U[i]=w;}
  double x=solve(U,Q);if(Q>2){for(int i=0;i<=M/2;i++)W[i]=U[2*i];x=solve(W,Q/2)-x;}s+=x;s2+=x*x;k++;}
 double m=s/k;printf("%d %.7f %.7f %ld\n",Q,m,sqrt((s2/k-m*m)/k),k);}
