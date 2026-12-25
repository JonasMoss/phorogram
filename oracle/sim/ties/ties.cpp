// Share of samples for which minimizers with different numbers of occupied bins exist (m+ > m-).
// Bins partition [0,1], edges lie on a grid of G cells that contains 1/2 and 1/4. See oracle/notes/count-gap.md, section 5.
// The grid makes false ties: compare with type 0 (a line), and refine G. Not usable for n = 16 at G = 800.
// Usage: ties type n samples G.   Build: g++ -O3 -march=native -o ties ties.cpp
#include <bits/stdc++.h>
using namespace std;
int ty; 
double F(double x){ switch(ty){
 case 0: return x+0.4*(x*x-x);                 // linear 1+0.8(x-1/2)
 case 1: {double e=0.4; return x<=.5? (1-e/2)*x+e*x*x : 1-((1-e/2)*(1-x)+e*(1-x)*(1-x));} // tent, 1-e/2+2ex up to 1/2
 case 2: return x<=.5?2*x*x:1-2*(1-x)*(1-x);           // full triangle
 case 3: {double p=.37; return x<=p? x*x/p : 1-(1-x)*(1-x)/(1-p);} // skew triangle
 case 4: return x*x*(3-2*x);                           // 6x(1-x)
 case 5: {double k=.8,r=.5; return x+k*x*(x-1)*(x-r);} // quadratic, r=1/2
 case 6: {double k=.8,r=.25; return x+k*x*(x-1)*(x-r);} // r=1/4 
 case 7: {double k=.8,r=.3090169943749; return x+k*x*(x-1)*(x-r);} } return x;}
int main(int a,char**v){ ty=atoi(v[1]); int n=atoi(v[2]),R=atoi(v[3]),G=atoi(v[4]); mt19937_64 g(ty*1000+n); uniform_real_distribution<double>U;
 vector<double>P(G+1); for(int i=0;i<=G;i++)P[i]=F((double)i/G);
 int M=min(n,14); int tie=0;
 for(int r=0;r<R;r++){ vector<int>c(G+1,0); for(int i=0;i<n;i++){double u=U(g),lo=0,hi=1;for(int k=0;k<50;k++){double m=(lo+hi)/2;(F(m)<u?lo:hi)=m;} c[min(G,(int)ceil(lo*G))]++;}
  for(int i=1;i<=G;i++)c[i]+=c[i-1];
  vector<vector<double>>L(G+1,vector<double>(M+1,1e9)); L[0][0]=0;
  for(int j=1;j<=G;j++)for(int i=0;i<j;i++){int k=c[j]-c[i];double h=(double)(j-i)/G,q=(double)k/n; double w=k?q*q/h-2*q*(P[j]-P[i])/h:0; int o=k>0; for(int m=o;m<=M;m++) L[j][m]=min(L[j][m],L[i][m-o]+w);}
  double b=1e9;for(double x:L[G])b=min(b,x); int s=0;for(double x:L[G])s+=x<b+1e-11; tie+=s>1;}
 double p=(double)tie/R; printf("type %d n %d G %d: %.4f (%.4f)\n",ty,n,G,p,sqrt(p*(1-p)/R));}
