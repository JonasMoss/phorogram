// risk of: spline pilot, histogram fitted to pilot, oracle histogram. Same samples.
#include <bits/stdc++.h>
using namespace std; typedef vector<double> V;
const int M=1<<17; 
struct D{V f,F,F2;}; // values at midpoints, prefix integrals of f and f^2
D mk(const V&y){D d;double s=0;for(double v:y)s+=v;s/=M;d.f=y;for(double&v:d.f)v/=s;d.F.assign(M+1,0);d.F2=d.F;for(int i=0;i<M;i++){d.F[i+1]=d.F[i]+d.f[i]/M;d.F2[i+1]=d.F2[i]+d.f[i]*d.f[i]/M;}return d;}
double at(const V&P,double x){double t=x*M;int i=min((int)t,M-1);return P[i]+(t-i)*(P[i+1]-P[i]);}
D spline(const V&X,int J){int n=X.size();V b(J+1,0);for(double x:X){double t=x*J;int k=min((int)t,J-1);t-=k;b[k]+=(1-t)/n;b[k+1]+=t/n;}
 double h=1./J;V d(J+1,2*h/3);d[0]=d[J]=h/3;double o=h/6;for(int i=1;i<=J;i++){double m=o/d[i-1];d[i]-=m*o;b[i]-=m*b[i-1];}
 V c(J+1);c[J]=b[J]/d[J];for(int i=J-1;i>=0;i--)c[i]=(b[i]-o*c[i+1])/d[i];
 D g;g.f.resize(M);g.F.assign(M+1,0);g.F2=g.F;for(int i=0;i<M;i++){double t=(i+.5)/M*J;int k=min((int)t,J-1);t-=k;double v=c[k]*(1-t)+c[k+1]*t;g.f[i]=v;g.F[i+1]=g.F[i]+v/M;}return g;}
int main(int a,char**v){string nm=v[1];int n=atoi(v[2]),R=atoi(v[3]);double al=nm=="normal"?0:atof(v[1]);
 V y(M);for(int i=0;i<M;i++){double x=(i+.5)/M;y[i]=nm=="normal"?exp(-pow((x-.5)/.18,2)/2):.5+1-pow(fabs((x-.4)/.6),al);}
 D f=mk(y);vector<int>Js={2,4,8,16,32,64};mt19937_64 rng(7+n);uniform_real_distribution<double>U;
 int K=Js.size();vector<V> sp(K),hi(K);V orc;
 for(int r=0;r<R;r++){V X(n);for(double&x:X){double u=U(rng)*f.F[M];int i=upper_bound(f.F.begin(),f.F.end(),u)-f.F.begin()-1;i=min(i,M-1);x=(i+(u-f.F[i])/(f.F[i+1]-f.F[i]))/M;}sort(X.begin(),X.end());
  V t{0};vector<int>N{0};double p=0;for(int i=0;i<=n;i++){double q=i<n?X[i]:1;t.push_back((p+q)/2);N.push_back(i);t.push_back(q);N.push_back(i);if(i<n){t.push_back(q);N.push_back(i+1);}p=q;}
  int m=t.size();vector<float>tt(m),NN(m);
  auto fit=[&](const D&g,double&lf){V G(m),Ff(m),c(m,1e18);vector<int>b(m);for(int j=0;j<m;j++){G[j]=at(g.F,t[j]);Ff[j]=at(f.F,t[j]);}c[0]=0;
   for(int j=1;j<m;j++){double best=1e18;int bi=0;for(int i=j-1;i>=0;i--){double w=t[j]-t[i];if(w<1e-12)  {if(N[j]==N[i]&&c[i]<best){best=c[i];bi=i;}continue;}double H=(N[j]-N[i])/(n*w);double e=c[i]+H*(H*w-2*(G[j]-G[i]));if(e<best){best=e;bi=i;}}c[j]=best;b[j]=bi;}
   lf=f.F2[M];for(int j=m-1;j>0;j=b[j]){int i=b[j];double w=t[j]-t[i];if(w<1e-12)continue;double H=(N[j]-N[i])/(n*w);lf+=H*(H*w-2*(Ff[j]-Ff[i]));}};
  double l;fit(f,l);orc.push_back(l);
  for(int k=0;k<K;k++){D g=spline(X,Js[k]);double s=0;for(int i=0;i<M;i++)s+=pow(g.f[i]-f.f[i],2)/M;sp[k].push_back(s);fit(g,l);hi[k].push_back(l);}}
 auto mean=[](const V&x){return accumulate(x.begin(),x.end(),0.)/x.size();};
 double I=0;for(int i=1;i<M;i++)I+=pow(fabs((f.f[i]-f.f[i-1])*M)*f.f[i],2/3.)/M;double T2=pow(n,2/3.),o=mean(orc);
 int bs=0;for(int k=1;k<K;k++)if(mean(sp[k])<mean(sp[bs]))bs=k;
 double mn=1e9;for(int r=0;r<R;r++)mn=min(mn,hi[bs][r]/orc[r]);V q;for(int r=0;r<R;r++)q.push_back(hi[bs][r]-orc[r]);double s2=0;for(double x:q)s2+=pow(x-mean(q),2);
 printf("%-7s n=%6d  oracle/limit %.2f | best J=%2d spline/limit %.2f spline/oracle %.2f  fitted/oracle %.3f (se %.3f, min over samples %.3f)\n",nm.c_str(),n,o*T2/(.2192*I),Js[bs],mean(sp[bs])*T2/(.2192*I),mean(sp[bs])/o,mean(hi[bs])/o,sqrt(s2)/R/o,mn);}
