// Forests for samples from f(x)=2x on [0,1], no shifts. ./samples n reps B seed M...   M=-1: Poisson cuts with rate 1/s, M=0: all allowed cuts, M>=1: best of M cuts, pieces >= s.
// Prints n, M, s n^{1/3}, risk of one tree, of infinitely many (unbiased), standard error, the last divided by J n^{-2/3}, J=int (f|f'|)^{2/3}
#include <bits/stdc++.h>
using namespace std;
int main(int c,char**v){int n=atoi(v[1]),R=atoi(v[2]),B0=atoi(v[3]);mt19937_64 g(atoi(v[4]));uniform_real_distribution<double>U;const int G=4000;double J=pow(4,2./3)*.6,m=cbrt(n);
 vector<int>Ms;for(int i=5;i<c;i++)Ms.push_back(atoi(v[i]));vector<double>us={.5,.75,1,1.5,2,3,4,6,8};vector<array<double,3>>A(Ms.size()*us.size());vector<double>X(n);
 for(int q=0;q<R;q++){for(auto&x:X)x=sqrt(U(g));sort(X.begin(),X.end());auto cnt=[&](double x){return double(lower_bound(X.begin(),X.end(),x)-X.begin());};
  for(size_t a=0;a<Ms.size();a++)for(size_t b=0;b<us.size();b++){int M=Ms[a],B=M?B0:1;double s=us[b]/m,one=0;if(2*s>=1)continue;vector<double>F(G+1,0.);
   for(int t=0;t<B;t++){vector<array<double,4>>leaf,st={{0,1,0,double(n)}};
    if(M<0){double x=0,k=0;while(x<1){double y=min(1.,x-s*log(1-U(g))),j=y<1?cnt(y):n;leaf.push_back({x,y,k,j});x=y;k=j;}}
    else while(!st.empty()){auto[x,y,i,j]=st.back();st.pop_back();if(y-x<=2*s){leaf.push_back({x,y,i,j});continue;}double w=0,k=0,best=-1;
      auto tr=[&](double z,double h){double G=(h-i)*(h-i)/(z-x)+(j-h)*(j-h)/(y-z);if(G>best)best=G,w=z,k=h;};
      if(M)for(int r=0;r<M;r++){double z=x+s+U(g)*(y-x-2*s);tr(z,cnt(z));}
      else{double lo=x+s,hi=y-s;int p=cnt(lo),q2=cnt(hi);tr(lo,p);tr(hi,q2);for(int r=p;r<q2;r++){tr(X[r],r);tr(X[r],r+1);}}
      st.push_back({x,w,i,k});st.push_back({w,y,k,j});}
    double e=0;for(auto[x,y,i,j]:leaf){double h=(j-i)/n/(y-x);e+=h*h*(y-x)-2*h*(y*y-x*x)+4./3*(y*y*y-x*x*x);for(int r=ceil(x*G-.5);r<y*G-.5;r++)F[r]+=h;}one+=e/B;}
   double e=0;for(int r=0;r<G;r++){double d=F[r]/B-2*(r+.5)/G;e+=d*d/G;}double inf=B>1?(B*e-one)/(B-1):one;auto&z=A[a*us.size()+b];z[0]+=one;z[1]+=inf;z[2]+=inf*inf;}}
 for(size_t a=0;a<Ms.size();a++)for(size_t b=0;b<us.size();b++){auto z=A[a*us.size()+b];if(z[0]>0)printf("%d,%d,%g,%.4g,%.4g,%.2g,%.3f\n",n,Ms[a],us[b],z[0]/R,z[1]/R,sqrt(max(0.,z[2]/R-z[1]*z[1]/R/R)/R),z[1]/R/J*m*m);}}
