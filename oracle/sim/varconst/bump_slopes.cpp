// n observations on [0,1] from f = h + bump: h = 1 on S=[1/4,3/4], h has slope sl on the two sides; bump = n^{-1/2} (sqrt(p)/|S|) al eps^{-1/2} beta(((x-1/4)/|S|-1/2)/eps), p=|S|=1/2, beta(t) = 4/sqrt(5) sin(2 pi t)^3, mean zero. Knots at 0 and 1. Output per sample: up-crossings of the best curve on the left slope, on S, on the right slope, and the cost.
#include <bits/stdc++.h>
using namespace std; typedef vector<double> V;
double al,ep;int n;double amp;
double I1(double u){u=min(1.0,max(0.0,u));double c=cos(2*M_PI*u);return 4/sqrt(5.)*(2./3-c+c*c*c/3)/(2*M_PI);} // integral of beta
double sl;double H0(double x){double y=x<.25?x-.25:x>.75?x-.75:0;return x+(x<.25?sl*(y*y/2-.03125):x>.75?sl*(y*y/2)-sl*.03125:-sl*.03125);}
double F(double x){return H0(x)+amp*ep*0.5*I1(((x-.25)/.5-.5)/ep);}
double inv(double p){double a=0,b=1;for(int i=0;i<50;i++){double m=(a+b)/2;(F(m)<p?a:b)=m;}return (a+b)/2;}
double dp(const V&x,const V&k,const V&w,vector<int>&K){int M=x.size();static V C;static vector<int>P;C.assign(M,1e300);P.assign(M,-1);C[0]=0;const double*xx=x.data(),*kk=k.data(),*ww=w.data(),*CC=C.data();
 // cost n int (H-f)^2 - const = sum (dk^2/n - 2 dk dF)/h ; centred with f0=1: use d=dk-n dF, e = dF-h
 for(int j=1;j<M;j++){double xj=x[j],kj=k[j],wj=w[j],best=1e300;
  #pragma omp simd reduction(min:best)
  for(int i=0;i<j;i++){double h=xj-xx[i],d=(kj-kk[i])/n,p=wj-ww[i];double hh=h>1e-13?h:1e-13;double q=CC[i]+n*((d-p)*(d-p)-p*p)/hh+(h<=1e-13?1e200:0);best=min(best,q);}
  C[j]=best;}
 K.clear();int j=M-1;K.push_back(j);while(j>0){int bi=-1;double bv=1e299;for(int i=0;i<j;i++){double h=x[j]-x[i];if(h<=1e-13)continue;double d=(k[j]-k[i])/n,p=w[j]-w[i];double q=C[i]+n*((d-p)*(d-p)-p*p)/h;if(q<bv){bv=q;bi=i;}}j=bi;K.push_back(j);}
 reverse(K.begin(),K.end());return C[M-1];}
int main(int c,char**v){n=atoi(v[1]);al=atof(v[2]);ep=atof(v[3]);int R=atoi(v[4]);mt19937_64 g(atoi(v[5]));int rounds=atoi(v[6]);sl=atof(v[7]);double pr=0.35;uniform_real_distribution<double> U;
 amp=sqrt(2.)*al/sqrt(ep*n);
 for(int r=0;r<R;r++){V X(n);for(auto&x:X)x=inv(U(g));sort(X.begin(),X.end());auto L=[&](int i){return i?X[i-1]:0.0;};auto H=[&](int i){return i<n?X[i]:1.0;};
  vector<char>keep(n+1,1);vector<V>E(n+1);V x,k,w;vector<int>K;int tot=0,cs[3];double cost=0;
  for(int q=0;q<=rounds;q++){x.clear();k.clear();w.clear();auto add=[&](double y,int i){x.push_back(y);k.push_back(i);w.push_back(F(y));};
   for(int i=0;i<=n;i++){if(!keep[i])continue;add(L(i),i);sort(E[i].begin(),E[i].end());double last=L(i);for(double y:E[i])if(y>last+1e-12&&y<H(i)-1e-12){add(y,i);last=y;}add(H(i),i);}
   cost=dp(x,k,w,K);for(auto&e:E)e.clear();fill(keep.begin(),keep.end(),0);keep[0]=keep[n]=1;cs[0]=cs[1]=cs[2]=0;double s=pow(.25,q+1)*.8;
   for(size_t b=0;b+1<K.size();b++){double a=x[K[b]],z=x[K[b+1]],ka=k[K[b]],kz=k[K[b+1]],sl=(kz-ka)/(z-a);
    for(int i=(int)ka;i<(int)kz;i++){double A=ka+sl*(X[i]-a);if(A>=i-1e-8&&A<=i+1+1e-8)cs[X[i]<.25?0:X[i]>.75?2:1]++;}
    for(int i=(int)ka;i<=(int)kz;i++){double A1=ka+sl*(L(i)-a),A2=ka+sl*(H(i)-a);if(i-A2<pr*sqrt(n)&&A1-i<pr*sqrt(n))keep[i]=1;double y=sl>0?a+(i-ka)/sl:a;if(y>L(i)-1e-10&&y<H(i)+1e-10){E[i].push_back(y);double sc=min(H(i)-L(i),1.0/n);for(double m:{-3.,-1.,1.,3.})E[i].push_back(y+m*s*sc);}}}
  }
  printf("%d %d %d %.6f\n",cs[0],cs[1],cs[2],cost);}
}
