// Does the response curve of response.txt predict real samples? n observations from f, pilot f + e, e a wave.
// Prediction: excess = int q(w l(x)) A^2/2 dx with l = (f/(n f'^2))^{1/3}, and q interpolated from the table. Nothing is fitted.
// Second prediction: l is capped at (f/(n f''^2))^{1/5}, with f and f'' at the zero of f' (cosine only).
// Arguments: response.txt, density (line, exp, cosine), n, samples.
#include <bits/stdc++.h>
using namespace std;typedef vector<double> V;
int main(int c,char**v){string D=v[2];const double n=atof(v[3]);const int R=atoi(v[4]),G=4096,W=min(G,(int)(10/cbrt(n)*G));const double pi=M_PI,E=1-exp(-3.);
 V lw,lq;{ifstream f(v[1]);string s;while(getline(f,s))if(s.rfind("wave",0)==0){istringstream i(s);string k;double w,a,x,y,z,q;i>>k>>w>>a>>x>>y>>z>>z>>q;/* q: the trace, less noisy */if(a==.1)lw.push_back(log(w)),lq.push_back(log(q));}}
 lw.insert(lw.begin(),log(.05));lq.insert(lq.begin(),log(2.9*.0025)); // slow waves: c=2.9 on this mesh, see mesh.txt
 // outside the table: w^2 below, 1/w above
 auto q=[&](double w){double l=log(w);if(l<=lw[0])return exp(lq[0]+2*(l-lw[0]));int m=lw.size()-1;if(l>=lw[m])return exp(lq[m]-(l-lw[m]));int i=upper_bound(lw.begin(),lw.end(),l)-lw.begin();return exp(lq[i-1]+(lq[i]-lq[i-1])*(l-lw[i-1])/(lw[i]-lw[i-1]));};
 auto F=[&](double x){return D=="line"?x/2+x*x/2:D=="exp"?(1-exp(-3*x))/E:x+.8*sin(2*pi*x)/(2*pi);};
 auto f=[&](double x){return D=="line"?.5+x:D=="exp"?3*exp(-3*x)/E:1+.8*cos(2*pi*x);};
 auto fp=[&](double x){return D=="line"?1.:D=="exp"?-9*exp(-3*x)/E:-1.6*pi*sin(2*pi*x);};
 V T(G+1);for(int i=0;i<=G;i++)T[i]=F((double)i/G);
 const V ms={1,3,8,20,50,120};const double A=.15/cbrt(n);const int m=ms.size();vector<V> o(m+1,V(R));
 #pragma omp parallel for schedule(dynamic)
 for(int r=0;r<R;r++){mt19937_64 g(r+1);V N(G+1),Q(G+1);{long left=n;double p=1;for(int i=0;i<G;i++){double z=T[i+1]-T[i];long k=i==G-1?left:binomial_distribution<long>(left,min(1.,z/p))(g);N[i+1]=N[i]+k/n;left-=k;p-=z;}}
  double ph=uniform_real_distribution<double>(0,2*pi)(g);
  auto run=[&]{V O(G+1);vector<int>p(G+1);for(int j=1;j<=G;j++){double b=1e300;int l=0;for(int i=max(0,j-W);i<j;i++){double y=N[j]-N[i],u=O[i]+y*(y-2*(Q[j]-Q[i]))/(j-i);if(u<b)b=u,l=i;}O[j]=b;p[j]=l;}
   double s=0;for(int j=G;j;j=p[j]){int i=p[j];double y=N[j]-N[i];s+=y*(y-2*(T[j]-T[i]))*G/(j-i);}return s;};
  Q=T;o[m][r]=run();for(int k=0;k<m;k++){double w=2*pi*ms[k];for(int i=0;i<=G;i++)Q[i]=T[i]-A/w*cos(w*i/G+ph);o[k][r]=run();}}
 printf("# finite %s n=%g samples=%d amplitude %.5f\n%6s %10s %10s %10s %8s\n",D.c_str(),n,R,A,"waves","predicted","capped","observed","se");
 for(int k=0;k<m;k++){double a=0,b=0;for(int r=0;r<R;r++){double x=o[k][r]-o[m][r];a+=x/R;b+=x*x/R;}double s=0,t=0;for(int i=0;i<20000;i++){double x=(i+.5)/20000,l=cbrt(f(x)/(n*fp(x)*fp(x))),z=1e9;if(D=="cosine")z=pow((fabs(x-.5)<.25?.2:1.8)/(n*pow(3.2*pi*pi,2)),.2);s+=q(2*pi*ms[k]*l)*A*A/2/20000;t+=q(2*pi*ms[k]*min(l,z))*A*A/2/20000;}
  double u=pow(n,2/3.);printf("%6g %10.5f %10.5f %10.5f %8.5f\n",ms[k],s*u,t*u,a*u,sqrt((b-a*a)/R)*u);}}
