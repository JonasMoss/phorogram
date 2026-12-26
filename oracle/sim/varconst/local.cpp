// as v.cpp, then rounds of refinement: gap knots placed at the crossings of the current curve and at +-s, +-3s
#include <bits/stdc++.h>
using namespace std; typedef vector<double> V;
double N,T,Lm,bias=1;
double dp(const V&x,const V&k,vector<int>&K){int M=x.size();static V C;C.assign(M,1e300);C[0]=0;int lo=0;const double*xx=x.data(),*kk=k.data(),*CC=C.data();double iN=1/N,b12=bias/12;
 for(int j=1;j<M;j++){while(x[j]-x[lo]>Lm)lo++;double xj=x[j],kj=k[j],best=1e300;
  #pragma omp simd reduction(min:best)
  for(int i=lo;i<j;i++){double h=xj-xx[i],d=kj-kk[i];double hh=h>1e-12?h:1e-12;double q=CC[i]+d*d*iN/hh+b12*h*h*h+(h<=1e-12?1e200:0);best=min(best,q);}
  C[j]=best;}
 K.clear();int j=M-1;K.push_back(j);while(j>0){double xj=x[j],kj=k[j];int bi=-1;double bv=1e299;for(int i=j-1;i>=0&&xj-x[i]<=Lm;i--){double h=xj-x[i];if(h<=1e-12)continue;double d=kj-k[i];double q=C[i]+d*d*iN/h+b12*h*h*h;if(q<bv){bv=q;bi=i;}}j=bi;K.push_back(j);}
 reverse(K.begin(),K.end());return C[M-1];}
int main(int c,char**v){N=atof(v[1]);T=atof(v[2]);int R=atoi(v[3]);unsigned seed=atoi(v[4]);Lm=atof(v[5]);int rounds=atoi(v[6]);
 mt19937_64 g(seed),g2(seed*7+atoi(v[8]));uniform_real_distribution<double> ur;exponential_distribution<double> e(N);int B=(int)T;
 for(int r=0;r<R;r++){V X;double t=0;while((t+=e(g))<T)X.push_back(t);int n=X.size();
  V x,k;vector<int>K,S(B),Q(B);double cost=0;V costs;vector<int> tots;
  auto L=[&](int i){return i?X[i-1]:0.0;};auto H=[&](int i){return i<n?X[i]:T;};
  double pr=c>7?atof(v[7]):1e9;vector<char> keep(n+1,1);vector<V> extra(n+1);for(int i=0;i<=n;i++){int m0=c>8?atoi(v[8]):1;for(int j=1;j<=m0;j++)extra[i].push_back(L(i)+(H(i)-L(i))*j/(m0+1));}
  for(int q=0;q<=rounds;q++){x.clear();k.clear();
   for(int i=0;i<=n;i++){if(!keep[i])continue;x.push_back(L(i));k.push_back(i);auto&E=extra[i];sort(E.begin(),E.end());double last=L(i);for(double y:E)if(y>last+1e-11&&y<H(i)-1e-11){x.push_back(y);k.push_back(i);last=y;}x.push_back(H(i));k.push_back(i);}
   cost=dp(x,k,K);costs.push_back(cost);fill(S.begin(),S.end(),0);fill(Q.begin(),Q.end(),0);for(auto&E:extra)E.clear();
   double s=pow(0.45,q+1);fill(keep.begin(),keep.end(),0);keep[0]=keep[n]=1;
   for(size_t b=0;b+1<K.size();b++){double a=x[K[b]],z=x[K[b+1]],ka=k[K[b]],kz=k[K[b+1]],sl=(kz-ka)/(z-a);if(kz>ka)Q[min(B-1,(int)X[(int)ka])]++;
    for(int i=(int)ka;i<(int)kz;i++){double A=ka+sl*(X[i]-a);if(A>=i-1e-7&&A<=i+1+1e-7)S[min(B-1,(int)X[i])]++;}
    for(int i=(int)ka;i<=(int)kz;i++){double A1=ka+sl*(L(i)-a),A2=ka+sl*(H(i)-a);if(i-A2<pr*sqrt(N)&&A1-i<pr*sqrt(N))keep[i]=1;double y=sl>0?a+(i-ka)/sl:a;double w=(H(i)-L(i));if(y>L(i)-1e-9&&y<H(i)+1e-9){extra[i].push_back(y);double sc=min(w,1/N);for(double m:{-2.,-1.,1.,2.})extra[i].push_back(y+m*(0.5+ur(g2))*s*sc);}if(q<rounds-5){double w0=H(i)-L(i);extra[i].push_back(L(i)+w0*ur(g2));extra[i].push_back(L(i)+w0*ur(g2));}}
   }
   int tt=0;for(int b=0;b<B;b++)tt+=S[b];tots.push_back(tt);}
  for(int b=0;b<B;b++)printf("%d ",S[b]);for(int b=0;b<B;b++)printf("%d ",Q[b]);printf("%.6f\n",cost);fflush(stdout);
  fprintf(stderr,"%d",r);for(int q=0;q<=rounds;q++)fprintf(stderr," %d %.7f",tots[q],costs[q]);int qq=0;for(int b=0;b<B;b++)qq+=Q[b];fprintf(stderr," Q %d\n",qq);}
}
