// What a pilot error costs in the local model, to second order. See ../../notes/implied-pilots.md.
// Data dY = t dt + dB on [0,100], bins with ends on a grid of mesh 1/M and at most 8 long, heights = averages of dY.
// The partition is the best one for the target t + e(t) and pays the true loss, counted on [20,80] per unit length.
// All errors e use the same paths.
// For waves the last column is the linear response <H_e - H_0, e>/<e, e>, which should equal q. Arguments: M, paths.
#include <bits/stdc++.h>
using namespace std;typedef vector<double> V;
int main(int c,char**v){const int M=atoi(v[1]),R=atoi(v[2]),L=100,N=L*M,W=8*M;const double d=1./M,A=20,Z=80;
 struct E{string k;double w,a;};vector<E> es;for(double s:{-.2,-.1,-.05,.05,.1,.2})es.push_back({"tilt",0,s});
 for(double w:{.2,.3,.4,.6,.8,1.2,1.6,2.4,3.2,5.,8.,12.})for(double a:{.1,.2})es.push_back({"wave",w,a});
 es.push_back({"two waves .6 and 3.2",0,.2});
 for(double b:{2.,3.,4.,6.}){es.push_back({"kernel, same data",b,0});es.push_back({"kernel, fresh data",b,0});}
 const int m=es.size();vector<V> out(m+1,V(R)),rs(m,V(R));
 #pragma omp parallel for schedule(dynamic)
 for(int r=0;r<R;r++){mt19937_64 g(r+1);normal_distribution<double>z;uniform_real_distribution<double>U(0,2*M_PI);V b(N),f(N),Y(N+1),Q(N+1),e(N),H(N),H0;
  for(int i=0;i<N;i++){b[i]=sqrt(d)*z(g);f[i]=sqrt(d)*z(g);Y[i+1]=Y[i]+b[i]+(i+.5)*d*d;}double p1=U(g),p2=U(g);
  auto run=[&]{for(int i=0;i<N;i++)Q[i+1]=Q[i]+((i+.5)*d+e[i])*d;V O(N+1);vector<int>p(N+1);
   for(int j=1;j<=N;j++){double B=1e300;int l=0;for(int i=max(0,j-W);i<j;i++){double y=Y[j]-Y[i],u=O[i]+y*(y-2*(Q[j]-Q[i]))/((j-i)*d);if(u<B)B=u,l=i;}O[j]=B;p[j]=l;}
   double s=0;for(int j=N;j;j=p[j]){int i=p[j];double h=(Y[j]-Y[i])/((j-i)*d);fill(H.begin()+i,H.begin()+j,h);double x=max(i*d,A),y=min(j*d,Z);if(y>x)s+=(pow(y-h,3)-pow(x-h,3))/3;}return s/(Z-A);};
  out[m][r]=run();H0=H;
  for(int k=0;k<m;k++){auto&q=es[k];
   if(q.k=="tilt")for(int i=0;i<N;i++)e[i]=q.a*(i+.5)*d;
   else if(q.k=="wave")for(int i=0;i<N;i++)e[i]=q.a*sin(q.w*(i+.5)*d+p1);
   else if(q.k[0]=='t')for(int i=0;i<N;i++)e[i]=q.a*(sin(.6*(i+.5)*d+p1)+sin(3.2*(i+.5)*d+p2));
   else{const V&n=q.k.find("same")!=string::npos?b:f;int K=4*q.w*M;V w(K+1);for(int i=0;i<=K;i++)w[i]=exp(-.5*pow(i*d/q.w,2))/(q.w*sqrt(2*M_PI));
    for(int i=0;i<N;i++){double s=0;for(int j=max(0,i-K);j<min(N,i+K+1);j++)s+=w[abs(i-j)]*n[j];e[i]=s;}}
   out[k][r]=run();double u=0,t=0;for(int i=A*M;i<Z*M;i++)u+=(H[i]-H0[i])*e[i],t+=e[i]*e[i];rs[k][r]=u/t;}}
 auto mean=[&](const V&x){return accumulate(x.begin(),x.end(),0.)/R;};
 printf("# response %d %d\noracle loss %.4f\n%-22s %6s %6s %9s %8s %9s %8s %9s\n",M,R,mean(out[m]),"error","w or b","size","excess","se","q","se","response");
 for(int k=0;k<m;k++){double a=0,b=0;for(int r=0;r<R;r++){double x=out[k][r]-out[m][r];a+=x/R;b+=x*x/R;}double se=sqrt((b-a*a)/R);auto&q=es[k];
  // q: excess over the mean square of e (waves), or over the mean square of its slope error (tilts, kernels: 1/(4 sqrt(pi) b^3))
  double s=q.k=="tilt"?q.a*q.a:q.k[0]=='k'?1/(4*sqrt(M_PI)*pow(q.w,3)):q.k=="wave"?q.a*q.a/2:1;
  printf("%-22s %6g %6g %9.5f %8.5f %9.3f %8.3f",q.k.c_str(),q.w,q.a,a,se,a/s,se/s);if(q.k=="wave")printf(" %9.3f",mean(rs[k]));puts("");}}
