// samples from f=.5+x. knots on a grid of G cells. for each number of bins m: least squares partition with bins >= d cells; then the m with least true loss.
#include <bits/stdc++.h>
using namespace std;int main(int c,char**v){int n=atoi(v[1]),r=atoi(v[2]),R=atoi(v[3]);mt19937_64 g(atoi(v[4]));uniform_real_distribution<double>U;double T=cbrt(n);int G=lround(T*r);double J=0;for(int i=0;i<10000;i++)J+=pow(.5+(i+.5)/1e4,2./3)/1e4;double sc=T*T/J;
 vector<double>ds;for(int i=5;i<c;i++)ds.push_back(atof(v[i]));vector<array<double,5>>A(ds.size());double best=0,eq=0;
 for(int q=0;q<R;q++){vector<double>F(G+1,0.);for(int i=0;i<n;i++){double x=-.5+sqrt(.25+2*U(g));F[min(G-1,int(x*G))+1]+=1./n;}for(int i=0;i<G;i++)F[i+1]+=F[i];
  auto fit=[&](int i,int j){double w=F[j]-F[i];return -w*w*G/(j-i);};auto H=[](double x){return .5*x+.5*x*x;};auto H2=[](double x){return pow(.5+x,3)/3;};
  auto loss=[&](int i,int j){double a=(double)i/G,b=(double)j/G,w=F[j]-F[i];return w*w/(b-a)-2*w/(b-a)*(H(b)-H(a))+H2(b)-H2(a);};
  {vector<double>V(G+1,1e9);V[0]=0;for(int j=1;j<=G;j++)for(int i=max(0,j-12*r);i<j;i++)V[j]=min(V[j],V[i]+loss(i,j));best+=V[G]*sc/R;}
  {double b=1e9;for(int m=1;m<3*T;m++){double t=0;for(int k=0;k<m;k++)t+=loss(lround((double)k*G/m),lround((double)(k+1)*G/m));b=min(b,t);}eq+=b*sc/R;}
  for(size_t a=0;a<ds.size();a++){int d=max(1,(int)lround(ds[a]*r)),K=min(G/d,(int)(2*T));vector<vector<int>>P(K+1,vector<int>(G+1,-1));vector<double>V(G+1,1e9),Q(G+1);V[0]=0;double bl=1e9,bi=1e9;int bk=0;
   for(int k=1;k<=K;k++){fill(Q.begin(),Q.end(),1e9);for(int j=k*d;j<=G;j++){int p=-1;double z=1e8;for(int i=(k-1)*d;i<=j-d;i++){double e=V[i]+fit(i,j);if(e<z)z=e,p=i;}Q[j]=z;P[k][j]=p;}V=Q;
    if(P[k][G]<0)continue;double t=0;int j=G;for(int u=k;u;u--){int i=P[u][j];t+=loss(i,j);j=i;}if(t<bl)bl=t,bk=k;if(k<=.75*(G/d))bi=min(bi,t);}
   A[a][0]+=bl*sc/R;A[a][1]+=bl*bl*sc*sc/R;A[a][2]+=(double)bk/(G/d)/R;A[a][3]+=bi*sc/R;A[a][4]+=bk/T/R;}}
 printf("n=%d grid 1/%d: best partition %.3f  equal bins oracle m %.3f\n",n,r,best,eq);for(size_t a=0;a<ds.size();a++)printf("  min width %.3f: LS oracle m %.3f (%.3f)  m/T %.2f, m/mmax %.2f | m<=.75mmax %.3f\n",ds[a],A[a][0],sqrt(max(0.,A[a][1]-A[a][0]*A[a][0])/R),A[a][4],A[a][2],A[a][3]);}
