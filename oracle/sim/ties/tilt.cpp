// Small tilts of the uniform density, f = 1 + kappa psi'. See oracle/notes/free-cuts.md, sections 6 and 8.
// Knots: observations (both counts) and, for each count i, i/n - kappa psi(i/n) + kappa eta for a few small eta.
// Prints the shares with m-=m+=1+|A|, with m-<m+ (tolerance 1e-13), and with A a palindrome that contains n/2.
// "meetings" counts the levels i/n at which the fitted curve meets the empirical distribution function.
// Usage: tilt psi n kappa samples E [s].  psi 0: x(x-1)/2, 1: x(x-1)(x-1/2), 2: x(x-1)(x-0.309..), 3: sin(2 pi x)/(2 pi).
// E: number of sizes of eta. With a sixth argument the third is lambda, and kappa = lambda/sqrt(n).
// Build: g++ -O3 -march=native -fno-math-errno -o tilt tilt.cpp
#include <bits/stdc++.h>
using namespace std; int ty; double K;
double psi(double x){ switch(ty){case 0:return x*(x-1)/2; case 1:return x*(x-1)*(x-.5); case 2:return x*(x-1)*(x-.3090169943749); case 3: return sin(2*M_PI*x)/(2*M_PI);} return 0;}
int main(int a,char**v){ty=atoi(v[1]);int n=atoi(v[2]);K=atof(v[3]);int R=atoi(v[4]),E=atoi(v[5]);if(a>6)K/=sqrt(n);
 mt19937_64 g(99+ty*7+n*31+(long)(K*1e5)); uniform_real_distribution<double>U; vector<double>eta={0}; for(int k=0;k<E;k++){double z=0.1*pow(.5,k);eta.push_back(z);eta.push_back(-z);}
 double sn=sqrt(n),s1=0,s2=0,sa=0,sm=0,sm2=0;int eq=0,tie=0,pal=0,bad=0;
 auto F=[&](double x){return x+K*psi(x);};
 auto Q=[&](double u){double l=0,h=1;for(int k=0;k<50;k++){double m=(l+h)/2;(F(m)<u?l:h)=m;}return l;};
 for(int r=0;r<R;r++){vector<double>X(n+2);for(int i=1;i<=n;i++)X[i]=Q(U(g));X[0]=0;X[n+1]=1;sort(X.begin()+1,X.begin()+n+1);
  struct T{double t;int c;};vector<T>p;p.push_back({0,0});int A=0;vector<char>in(n+1,0);
  for(int i=0;i<=n;i++){vector<double>q;if(i)q.push_back(X[i]);if(i<n)q.push_back(X[i+1]);if(i&&i<n){double b=(double)i/n-K*psi((double)i/n);for(double z:eta){double t=b+K*z;if(t>X[i]&&t<X[i+1])q.push_back(t);}
    double y=Q((double)i/n);if(y>X[i]&&y<X[i+1])A++,in[i]=1;}
   sort(q.begin(),q.end());for(double t:q)p.push_back({t,i});}
  p.push_back({1,n});int N=p.size();bool pl=n%2==0&&in[n/2];for(int i=1;i<n;i++)pl=pl&&in[i]==in[n-i];pal+=pl;
  vector<double>t(N),c(N),P(N),L(N),w(N);vector<int>lo(N),hi(N),pr(N);for(int i=0;i<N;i++)t[i]=p[i].t,c[i]=(double)p[i].c/n,P[i]=F(t[i]);
  for(int j=1;j<N;j++){double b=1e9;for(int i=0;i<j;i++){double h=t[j]-t[i],q=c[j]-c[i];w[i]=h>1e-13?L[i]+(q*q-2*q*(P[j]-P[i]))/h:1e9;if(w[i]<b)b=w[i];}
   int x=1e9,y=-1;for(int i=0;i<j;i++)if(w[i]<b+1e-13){int o=p[j].c>p[i].c;x=min(x,lo[i]+o);y=max(y,hi[i]+o);if(w[i]==b)pr[j]=i;}
   if(b>1e8){b=1e9;x=y=0;}L[j]=b;lo[j]=x;hi[j]=y;}
  double x=lo[N-1],y=hi[N-1];s1+=x;s2+=y;sa+=1+A;eq+=(x==1+A&&y==1+A);tie+=x<y;bad+=!(x<=1+A&&y<=1+A);
  // meetings of the fitted curve
  int M=1,j=N-1;while(j>0){int i=pr[j];for(int k=max(1,p[i].c);k<=min(n-1,p[j].c);k++){ if(p[j].c==p[i].c)continue; double z=t[i]+(t[j]-t[i])*((double)k/n-c[i])/(c[j]-c[i]); if(k>p[i].c&&z>=X[k]-1e-12&&z<=X[k+1]+1e-12)M++;}j=i;}
  sm+=M;sm2+=(double)M*M;}
 printf("psi %d n %d kappa %.4f lambda %.2f | m-=m+=1+|A| %.4f tie %.4f palindrome %.4f | means/sqrt n: m- %.3f m+ %.3f meetings %.3f (sd %.3f) 1+|A| %.3f\n",ty,n,K,K*sn,(double)eq/R,(double)tie/R,(double)pal/R,s1/R/sn,s2/R/sn,sm/R/sn,sqrt(sm2/R-sm/R*sm/R)/sn,sa/R/sn);}
