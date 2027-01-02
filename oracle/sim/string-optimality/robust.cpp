// A fixed Bayes rule, tried on other truths. Is the string the best rule in the uniform sense?
// Prior: g is an increasing pure jump process. In each mesh cell it jumps with probability h/mu, by d times a sum of q geometric
// variables on 1,2,..., mean mu. Large q means nearly equal jumps.
// "smooth" = posterior mean of g. "hist" = the histogram of the data closest to it. "string" = increasing least squares.
// Truth: stairs with jumps a (a=0: the line t), random phase. All have mean slope 1. Level grid d.
// Usage: ./robust m L runs seed mu d q a1 a2 ...
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>
using namespace std; typedef vector<double> V;
int main(int n,char**A){int M=atoi(A[1]);double L=atof(A[2]);int runs=atoi(A[3]);double mu=atof(A[5]),d0=atof(A[6]);double h=1./M,r=h/mu,rho; int qq=atoi(A[7]); rho=1-qq*d0/mu;int N=int(L*M),B0=10*M,B1=N-10*M,LM=12*M;
  for(int ar=8;ar<n;ar++){double a=atof(A[ar]);mt19937_64 g(atoi(A[4]));normal_distribution<double> z;uniform_real_distribution<double> u;double T[3][2]={{0}};
    int D=int((9+a)/d0),K=2*D+1; // levels d0*(c+k-D), c = moving centre, near t
    for(int q=0;q<runs;q++){double ph=u(g)*a;V tr(N),y(N),m(N);for(int i=0;i<N;i++){double t=(i+.5)*h;tr[i]=a>0?a*floor((i*h+ph)/a)-ph+a/2:t;y[i]=tr[i]+z(g)/sqrt(h);}
      auto cen=[&](int i){return int(floor(i*h/d0));};auto lev=[&](int i,int k){return d0*(cen(i)+k-D);};
      vector<float> F((size_t)N*K);V f(K,1./K),b(K,1.),e(K),x(K);
      for(int i=0;i<N;i++){double S=0;for(int k=0;k<K;k++){double w=y[i]-lev(i,k);e[k]=f[k]*exp(-.5*h*w*w);S+=e[k];}for(int k=0;k<K;k++)F[(size_t)i*K+k]=e[k]/=S;
        if(i+1<N){V w=e;for(int j=0;j<qq;j++){double c=0;for(int k=0;k<K;k++){double o=(1-rho)*c;c=rho*c+w[k];w[k]=o;}}for(int k=0;k<K;k++)x[k]=(1-r)*e[k]+r*w[k];int s=cen(i+1)-cen(i);for(int k=0;k<K;k++)f[k]=k+s<K?x[k+s]:0;}}
      for(int i=N-1;i>=0;i--){double S=0,mm=0;for(int k=0;k<K;k++){double w=F[(size_t)i*K+k]*b[k];S+=w;mm+=w*lev(i,k);}m[i]=mm/S;
        if(i){for(int k=0;k<K;k++){double w=y[i]-lev(i,k);e[k]=b[k]*exp(-.5*h*w*w);}V w=e;for(int j=0;j<qq;j++){double c=0;for(int k=K-1;k>=0;k--){double o=(1-rho)*c;c=rho*c+w[k];w[k]=o;}}double Q=0;for(int k=0;k<K;k++){x[k]=(1-r)*e[k]+r*w[k];Q=max(Q,x[k]);}int s=cen(i)-cen(i-1);for(int k=0;k<K;k++)b[k]=(k-s>=0?x[k-s]:x[0])/Q;}}
      V Y(N+1,0.),P=Y,G=Y,G2=Y;double sm=0,in=a>0?0:h*h/12;for(int i=0;i<N;i++){Y[i+1]=Y[i]+h*y[i];P[i+1]=P[i]+h*m[i];G[i+1]=G[i]+h*tr[i];G2[i+1]=G2[i]+h*(tr[i]*tr[i]+in);if(i>=B0&&i<B1)sm+=h*((m[i]-tr[i])*(m[i]-tr[i])+in);}
      V v(N+1,1e300);v[0]=0;vector<int> pr(N+1,0),C,H;for(int j=1;j<=N;j++)for(int i=max(0,j-LM);i<j;i++){double E=Y[j]-Y[i],l=(j-i)*h,w=v[i]+(E*E-2*E*(P[j]-P[i]))/l;if(w<v[j]){v[j]=w;pr[j]=i;}}
      for(int j=N;j>0;j=pr[j])C.push_back(j);C.push_back(0);reverse(C.begin(),C.end());
      auto loss=[&](const vector<int>&C){double o=0;for(size_t c=1;c<C.size();c++){double S=(Y[C[c]]-Y[C[c-1]])/((C[c]-C[c-1])*h);int U=max(C[c-1],B0),W=min(C[c],B1);if(W>U)o+=(W-U)*h*S*S-2*S*(G[W]-G[U])+G2[W]-G2[U];}return o;};
      for(int j=0;j<=N;j++){while(H.size()>1){int p=H[H.size()-2],b=H.back();if((Y[b]-Y[p])*(j-b)>=(Y[j]-Y[b])*(b-p))H.pop_back();else break;}H.push_back(j);}
      double o[3]={sm,loss(C),loss(H)};for(int i=0;i<3;i++){o[i]/=(B1-B0)*h;T[i][0]+=o[i];T[i][1]+=o[i]*o[i];}}
    printf("%d,%g,%d,%g,%g,%d,%g",M,L,runs,mu,d0,qq,a);for(auto&t:T){double m=t[0]/runs;printf(",%.4f,%.4f",m,sqrt((t[1]/runs-m*m)/max(1,runs-1)));}puts("");fflush(stdout);}}
