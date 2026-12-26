// n observations on [0,1] from f = (1 + n^{-1/2} al eps^{-1/2} beta((x-1/2)/eps))/Z, beta(t) = 4/sqrt(5) sin(2 pi t)^3, mean zero. Forced ends. Count = up-crossings of the best curve.
#include <bits/stdc++.h>
using namespace std; typedef vector<double> V;
double al,ep;int n;double amp,Zc;
double I1(double u){u=min(1.0,max(0.0,u));double c=cos(2*M_PI*u);return 4/sqrt(5.)*(2./3-c+c*c*c/3)/(2*M_PI);} // integral of beta
double F(double x){return (x+amp*ep*I1((x-.5)/ep))/Zc;}
double inv(double p){double a=0,b=1;for(int i=0;i<50;i++){double m=(a+b)/2;(F(m)<p?a:b)=m;}return (a+b)/2;}
double dp(const V&x,const V&k,const V&w,vector<int>&K){int M=x.size();static V C;static vector<int>P;C.assign(M,1e300);P.assign(M,-1);C[0]=0;const double*xx=x.data(),*kk=k.data(),*ww=w.data(),*CC=C.data();
 // cost n int (H-f)^2 - const = sum (dk^2/n - 2 dk dF)/h ; centred with f0=1: use d=dk-n dF, e = dF-h
 for(int j=1;j<M;j++){double xj=x[j],kj=k[j],wj=w[j],best=1e300;
  #pragma omp simd reduction(min:best)
  for(int i=0;i<j;i++){double h=xj-xx[i],d=(kj-kk[i])/n,p=wj-ww[i];double hh=h>1e-13?h:1e-13;double q=CC[i]+n*((d-p)*(d-p)-p*p)/hh+(h<=1e-13?1e200:0);best=min(best,q);}
  C[j]=best;}
 K.clear();int j=M-1;K.push_back(j);while(j>0){int bi=-1;double bv=1e299;for(int i=0;i<j;i++){double h=x[j]-x[i];if(h<=1e-13)continue;double d=(k[j]-k[i])/n,p=w[j]-w[i];double q=C[i]+n*((d-p)*(d-p)-p*p)/h;if(q<bv){bv=q;bi=i;}}j=bi;K.push_back(j);}
 reverse(K.begin(),K.end());return C[M-1];}
int main(int c,char**v){n=atoi(v[1]);al=atof(v[2]);ep=atof(v[3]);int R=atoi(v[4]);mt19937_64 g(atoi(v[5]));int rounds=atoi(v[6]);double pr=0.35;uniform_real_distribution<double> U;
 amp=al/sqrt(ep*n);Zc=1;Zc=F(1);
 for(int r=0;r<R;r++){V X(n);for(auto&x:X)x=inv(U(g));sort(X.begin(),X.end());auto L=[&](int i){return i?X[i-1]:0.0;};auto H=[&](int i){return i<n?X[i]:1.0;};
  vector<char>keep(n+1,1);vector<V>E(n+1);V x,k,w;vector<int>K;int tot=0,pin=0;double cost=0;
  for(int q=0;q<=rounds;q++){x.clear();k.clear();w.clear();auto add=[&](double y,int i){x.push_back(y);k.push_back(i);w.push_back(F(y));};
   for(int i=0;i<=n;i++){if(!keep[i])continue;add(L(i),i);sort(E[i].begin(),E[i].end());double last=L(i);for(double y:E[i])if(y>last+1e-12&&y<H(i)-1e-12){add(y,i);last=y;}add(H(i),i);}
   cost=dp(x,k,w,K);for(auto&e:E)e.clear();fill(keep.begin(),keep.end(),0);keep[0]=keep[n]=1;tot=0;double s=pow(.25,q+1)*.8;pin=0;
   for(size_t b=0;b+1<K.size();b++){double a=x[K[b]],z=x[K[b+1]],ka=k[K[b]],kz=k[K[b+1]],sl=(kz-ka)/(z-a);if(a>.4&&a<.6+ep)pin=1;
    for(int i=(int)ka;i<(int)kz;i++){double A=ka+sl*(X[i]-a);if(A>=i-1e-8&&A<=i+1+1e-8)tot++;}
    for(int i=(int)ka;i<=(int)kz;i++){double A1=ka+sl*(L(i)-a),A2=ka+sl*(H(i)-a);if(i-A2<pr*sqrt(n)&&A1-i<pr*sqrt(n))keep[i]=1;double y=sl>0?a+(i-ka)/sl:a;if(y>L(i)-1e-10&&y<H(i)+1e-10){E[i].push_back(y);double sc=min(H(i)-L(i),1.0/n);for(double m:{-3.,-1.,1.,3.})E[i].push_back(y+m*s*sc);}}}
  }
  printf("%d %d %.6f\n",tot,pin,cost);}
}
