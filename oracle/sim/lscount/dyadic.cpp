// By an AI agent, for drop-cuts.md. Dyadic trees with a price mu per bin (chi^2 units), maximum likelihood, for n observations from 1/2+x.
// ./dyadic n reps seed c   : cells down to the least dyadic width >= c/n. Loss / (n^(-2/3) int (f|f'|)^(2/3)), standard error (R-1), mean number of bins, and the part of the loss from bins with at most 20 observations.
#include <bits/stdc++.h>
using namespace std;typedef double D;
D F(D x){return .5*x+.5*x*x;}
int main(int a,char**v){int N=atoi(v[1]),R=atoi(v[2]);mt19937_64 g(atoi(v[3]));D c=atof(v[4]);uniform_real_distribution<D>U;int J=floor(log2(N/c)),M=1<<J;vector<D>mu={4,5,6,7,8,9,11,14};int Q=mu.size();
 D I=0;for(int i=0;i<100000;i++)I+=pow(.5+(i+.5)/1e5,2./3)/1e5;D un=I*pow(N,-2./3);vector<vector<D>>L(Q),S(Q),B(Q);
 for(int r=0;r<R;r++){vector<int>e(M+1,0);for(int i=0;i<N;i++){D x=(-1+sqrt(1+8*U(g)))/2;e[min(M-1,(int)(x*M))+1]++;}for(int i=0;i<M;i++)e[i+1]+=e[i];
  for(int q=0;q<Q;q++){vector<vector<D>>V(J+1);auto own=[&](int s,int i){int w=1<<s;D m=e[(i+1)*w]-e[i*w];return mu[q]/2-(m>0?m*log(m*M/w/N):0);};
   for(int s=0;s<=J;s++){V[s].resize(M>>s);for(int i=0;i<M>>s;i++){D o=own(s,i);V[s][i]=s?min(o,V[s-1][2*i]+V[s-1][2*i+1]):o;}}
   D l=13./12,sm=0;int b=0;function<void(int,int)>w=[&](int s,int i){int k=1<<s;if(!s||V[s][i]>=own(s,i)){D m=(D)(e[(i+1)*k]-e[i*k])/N,h=(D)k/M,p=F((i+1)*h)-F(i*h),z=m*m/h-2*m*p/h;l+=z;b++;if(m*N<=20)sm+=(m-p)*(m-p)/h;}else w(s-1,2*i),w(s-1,2*i+1);};w(J,0);L[q].push_back(l/un);S[q].push_back(sm/un);B[q].push_back(b);}}
 for(int q=0;q<Q;q++){D m=0,s=0,t=0,b=0;for(int r=0;r<R;r++)m+=L[q][r]/R,t+=S[q][r]/R,b+=B[q][r]/R;for(D x:L[q])s+=(x-m)*(x-m);printf("n=%d least width %g/n mu=%g loss %.3f (%.3f) bins %.1f small %.3f samples %d\n",N,c,mu[q],m,sqrt(s/(R-1)/R),b,t,R);}}
