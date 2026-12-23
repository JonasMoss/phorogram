// phi(r) from the difference of the least costs on [0,L] and [0,L/4] of the same path. This removes the effect of the ends.
// g++ -O3 -march=native -ffast-math -fopenmp phi_fine.cpp -o phi_fine; ./phi_fine > phi_fine.txt   (r, phi, standard error)
#include <bits/stdc++.h>
using namespace std;
int main(){
 vector<double> R; for(int i=0;i<44;i++) R.push_back(0.1*pow(1500.,i/43.));
 const double L0=400, maxb=9;
 for(double r0: R){
  int m=4*max(5,(int)lround(L0*r0/4)); double r=r0, d=1/r, L=m*d; int B=max(4,(int)ceil(maxb/d));
  double units= r<=12?8e6:(r<=40?2e6:4e5); int paths=max(40,(int)(units/L));
  double s=0,s2=0;
  #pragma omp parallel for reduction(+:s,s2) schedule(dynamic)
  for(int q=0;q<paths;q++){
   mt19937_64 g(1000003ull*q+(unsigned long long)(1e6*r)); normal_distribution<double> N;
   vector<double> W(m+1+B),V(m+1+B),cu(B),in(B); // index i is stored at i+B; cu, in for length B-k
   for(int k=0;k<B;k++){double l=(B-k)*d; cu[k]=l*l*l/12; in[k]=1/l;}
   for(int i=0;i<B;i++){W[i]=0;V[i]=1e200;}
   W[B]=0;V[B]=0; double sd=sqrt(d), v1=0;
   for(int j=1;j<=m;j++){ double w=W[B+j-1]+sd*N(g); W[B+j]=w; const double*pw=&W[j],*pv=&V[j]; double b=1e300;
    #pragma omp simd reduction(min:b)
    for(int k=0;k<B;k++){double x=w-pw[k]; double c=pv[k]+cu[k]+x*x*in[k]; b=min(b,c);}
    V[B+j]=b; if(j==m/4) v1=b; }
   double v=(V[B+m]-v1)/(0.75*L); s+=v; s2+=v*v; }
  double a=s/paths; printf("%.6g %.5f %.5f\n",r,a,sqrt((s2/paths-a*a)/paths)); fflush(stdout); }
}
