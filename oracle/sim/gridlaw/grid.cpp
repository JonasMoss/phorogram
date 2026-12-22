// exact grid minimizer of int (H-f)^2 on [0,1]; counts occupied bins. Candidate: m ~ c n^{4/15} G^{1/5} int |f'|^{8/15} f^{-4/15}
#include <cstdio>
#include <cmath>
#include <vector>
#include <random>
#include <functional>
#include <omp.h>
using namespace std;
struct Den{const char*name;function<double(double)>F,f,d;};
int main(){
 const double P=2*M_PI;
 vector<Den> S={
 {"1/2+x",[](double x){return x/2+x*x/2;},[](double x){return .5+x;},[](double){return 1.;}},
 {"0.9+0.2x",[](double x){return .9*x+.1*x*x;},[](double x){return .9+.2*x;},[](double){return .2;}},
 {"2x",[](double x){return x*x;},[](double x){return 2*x;},[](double){return 2.;}},
 {"3x^2",[](double x){return x*x*x;},[](double x){return 3*x*x;},[](double x){return 6*x;}},
 {"1+.9cos2pix",[P](double x){return x+.9*sin(P*x)/P;},[P](double x){return 1+.9*cos(P*x);},[P](double x){return -.9*P*sin(P*x);}},
 {"1+.9cos6pix",[P](double x){return x+.9*sin(3*P*x)/(3*P);},[P](double x){return 1+.9*cos(3*P*x);},[P](double x){return -.9*3*P*sin(3*P*x);}}};
 struct R{double n;int G;int reps;};
 vector<R> T;
 for(double n:{1e4,1e5,1e6,1e7,1e8}) T.push_back({n,(int)ceil(4*pow(n,5./12)),n<1e6?200:(n<5e7?100:24)});
 for(int G:{200,800,3200}) T.push_back({1e6,G,100});
 printf("%-12s %8s %6s %8s %6s %8s\n","f","n","G","mean m","se","m/pred");
 for(auto&d:S){ double J=0;int K=200000;for(int i=0;i<K;i++){double x=(i+.5)/K;J+=pow(fabs(d.d(x)),8./15)*pow(d.f(x),-4./15)/K;}
  for(auto&t:T){int G=t.G;double s=0,s2=0;
   #pragma omp parallel for num_threads(4) reduction(+:s,s2) schedule(dynamic)
   for(int r=0;r<t.reps;r++){mt19937_64 g(1000003ull*r+G+(unsigned long long)t.n);
    vector<double>C(G+1),A(G+1),V(G+1,1e300);vector<int>m(G+1);C[0]=0;A[0]=0;
    long long left=(long long)t.n;double pl=1;
    for(int i=1;i<=G;i++){double p=d.F((double)i/G)-d.F((i-1.)/G);long long c=left;
      if(i<G){double q=min(1.,max(0.,p/pl));c=left>0?binomial_distribution<long long>(left,q)(g):0;}
      left-=c;pl-=p;C[i]=C[i-1]+c/t.n;A[i]=C[i]-2*d.F((double)i/G);}
    V[0]=0;m[0]=0;
    for(int j=1;j<=G;j++){double b=1e300;int a=0;for(int i=0;i<j;i++){double v=V[i]+(C[j]-C[i])*(A[j]-A[i])*G/(j-i);if(v<b){b=v;a=i;}}
      V[j]=b;m[j]=m[a]+(C[j]>C[a]);}
    s+=m[G];s2+=(double)m[G]*m[G];}
   double M=s/t.reps,se=sqrt((s2/t.reps-M*M)/t.reps);
   printf("%-12s %8.0e %6d %8.2f %6.2f %8.3f\n",d.name,t.n,G,M,se,M/(pow(t.n,4./15)*pow(G,.2)*J));fflush(stdout);} }
}
