#include <bits/stdc++.h>
using namespace std;
int main(){ mt19937_64 g(7); normal_distribution<double> N;
 double len=300, maxb=9; 
 for(double r: {0.25,0.4,0.55,0.75,1.,1.5,2.,3.,4.,6.,8.,12.,16.,24.,32.,48.,64.,96.}){
  double d=1/r; int m=lround(len*r); int B=max(2,(int)ceil(max(maxb,3*d)/d)); int R= r<=8?400:(r<=32?120:50);
  double s=0,s2=0,k=0; vector<double>W(m+1),V(m+1);vector<int>P(m+1);
  for(int q=0;q<R;q++){ W[0]=0; for(int i=1;i<=m;i++)W[i]=W[i-1]+sqrt(d)*N(g);
   V[0]=0; for(int j=1;j<=m;j++){double b=1e300;int p=0;for(int i=max(0,j-B);i<j;i++){double L=(j-i)*d,w=W[j]-W[i];double c=V[i]+L*L*L/12+w*w/L;if(c<b){b=c;p=i;}}V[j]=b;P[j]=p;}
   double v=V[m]/(m*d); s+=v;s2+=v*v; int c=0; for(int j=m;j>0;j=P[j])c++; k+=c/(m*d);}
  double me=s/R; printf("%g %.4f %.4f %.3f\n",r,me,sqrt((s2/R-me*me)/R),k/R); fflush(stdout);} }
