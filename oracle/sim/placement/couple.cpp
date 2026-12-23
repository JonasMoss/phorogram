#include <bits/stdc++.h>
using namespace std;
// one path on mesh r=Rmax, coarser meshes are subsets. Cost on [0,len]. Bin lengths up to maxb.
int main(int a,char**v){int seed=atoi(v[1]),R=atoi(v[2]);int Q=atoi(v[3]);double len=atof(v[4]);const double maxb=6;
 mt19937_64 g(seed);normal_distribution<double>N;double d=1./Q;int m=lround(len*Q);vector<float>W(m+1);vector<int>rs;for(int r=2;r<=Q;r*=2)rs.push_back(r);
 for(int q=0;q<R;q++){double w=0;W[0]=0;for(int i=1;i<=m;i++){w+=sqrt(d)*N(g);W[i]=w;}
  for(int r:rs){int st=Q/r,M=m/st;float h=1.f/r;int B=min<int>(M,ceil(maxb*r));vector<float>V(M+1),U(M+1),iL(B+1),cu(B+1);vector<int>P(M+1);for(int i=0;i<=M;i++)U[i]=W[i*st];
   // reversed coefficient arrays for vectorisation
   vector<float>ci(B+1),il(B+1);for(int l=1;l<=B;l++){float L=l*h;ci[B-l]=L*L*L/12;il[B-l]=1/L;}
   V[0]=0;double base=0;for(int j=1;j<=M;j++){int lo=max(0,j-B);float u=U[j];const float*c=&ci[B-j+lo],*il_=&il[B-j+lo],*vv=&V[lo],*uu=&U[lo];int n=j-lo;float b=1e30f;
     #pragma omp simd reduction(min:b)
     for(int i=0;i<n;i++){float x=u-uu[i];float y=vv[i]+c[i]+x*x*il_[i];b=b<y?b:y;}
     V[j]=b;for(int i=n-1;i>=0;i--){float x=u-uu[i];if(vv[i]+c[i]+x*x*il_[i]<=b*(1+1e-6f)){P[j]=lo+i;break;}}}
   int k=0;for(int j=M;j>0;j=P[j])k++;printf("%d %d %.6f %.4f\n",seed*1000+q,r,V[M]/len,k/len);}
  fflush(stdout);}}
