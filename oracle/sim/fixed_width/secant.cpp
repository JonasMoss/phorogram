// H(q;delta,lam) = mean min of (1+q)B-(1-q)N+2X+lam*bins per length, paired paths. Prints table.
#include <bits/stdc++.h>
using namespace std; typedef double D;
int main(int a,char**v){int M=atoi(v[1]);D T=atof(v[2]);int reps=atoi(v[3]),seed=atoi(v[4]);
 vector<D> del,lam={0,.5,1,2,3,4,6,8,11},qs={0,.1,.2,.35,.5,.75,1};for(int i=5;i<a;i++)del.push_back(atof(v[i]));
 int K=T*M,C=9*M;mt19937_64 g(seed);normal_distribution<D>Z(0,sqrt(1./M));
 for(D dd:del)for(D l:lam){int w=max(1L,lround(dd*M));vector<vector<D>>R(qs.size());vector<D>Ls;mt19937_64 g(seed);normal_distribution<D>Z(0,sqrt(1./M));
  for(int r=0;r<reps;r++){vector<D>W(K+1),I(K+1);for(int i=1;i<=K;i++){W[i]=W[i-1]+Z(g);I[i]=I[i-1]+(W[i]+W[i-1])/2/M;}
   for(size_t s=0;s<qs.size();s++){D q=qs[s];vector<D>V(K+1,1e18);V[0]=0;for(int j=w;j<=K;j++){D b=1e18;for(int i=max(0,j-C);i<=j-w;i++){D h=(j-i)/(D)M,dw=W[j]-W[i];
      D X=h*(W[i]+W[j])/2-(I[j]-I[i]);D c=V[i]+(1+q)*h*h*h/12-(1-q)*dw*dw/h+2*X;b=min(b,c);}V[j]=b+l;}R[s].push_back(V[K]/T);}}
  printf("%.3f %.1f",dd,l);for(auto&x:R){D m=0;for(D y:x)m+=y/reps;printf(" %.4f",m);}
  D mm=0,m2=0;for(int r=0;r<reps;r++){D z=(R[1][r]-R[0][r])/.1;mm+=z/reps;m2+=z*z/reps;}printf(" | sec:");for(size_t s=1;s<qs.size();s++){D m=0;for(int r=0;r<reps;r++)m+=(R[s][r]-R[0][r])/qs[s]/reps;printf(" %.3f",m);}printf(" se %.3f\n",sqrt((m2-mm*mm)/(reps-1)));}}
