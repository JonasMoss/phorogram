// The string slope rule exactly as in lean/StringSlope/Program.lean (`string_program`), with checks:
// the taut string of the sample itself (no grid), its slope, and the criterion minimized over
// partitions with ends on the grid i/G, G the least power of two >= 32 sqrt(n), bins <= c n^{-1/3}.
// Every string is checked against the definition `Taut` of the Lean files.
// Arguments: density n samples dir seed. Output: n^{2/3} loss for the oracle, the rule, a cosine pilot.
#include <bits/stdc++.h>
using namespace std; typedef vector<double> V; const int Z=65536;
#define CHECK(c) if(!(c)){fprintf(stderr,"check failed, line %d\n",__LINE__);exit(1);}

struct Str{V t,S,w;}; // knots, values at the knots, slopes
// Shortest path from (0,0) to (1,1) that is >= i/n-e and <= (i-1)/n+e at the i-th smallest observation.
Str taut(const V&x,double e){int n=x.size();V p{0},lo{0},hi{0};
 for(int i=1;i<=n;i++){p.push_back(x[i-1]);lo.push_back((double)i/n-e);hi.push_back((i-1.)/n+e);}
 p.push_back(1);lo.push_back(1);hi.push_back(1);
 Str r{{0},{0},{}};int s=0;double y=0;
 while(s<=n){double L=-1e300,H=1e300;int iL=s,iH=s;bool cut=false;
  for(int j=s+1;j<=n+1;j++){double a=(lo[j]-y)/(p[j]-p[s]),b=(hi[j]-y)/(p[j]-p[s]);
   if(a>H){s=iH;y=hi[s];cut=true;break;} if(b<L){s=iL;y=lo[s];cut=true;break;}
   if(a>=L){L=a;iL=j;} if(b<=H){H=b;iH=j;}}
  if(!cut)s=n+1,y=1; r.w.push_back((y-r.S.back())/(p[s]-r.t.back()));r.t.push_back(p[s]);r.S.push_back(y);}
 // conditions of `Taut`
 int m=r.w.size(),i=0;const double tol=1e-9;
 for(int j=0;j<=n+1;j++){while(i+1<m&&r.t[i+1]<p[j])i++;double v=r.S[i]+r.w[i]*(p[j]-r.t[i]);CHECK(v>=lo[j]-tol&&v<=hi[j]+tol);}
 for(int l=0;l<m;l++){CHECK(r.t[l]<r.t[l+1]&&r.w[l]>=-tol);
  if(l+1<m){int j=lower_bound(p.begin(),p.end(),r.t[l+1])-p.begin();
   CHECK((r.w[l]<r.w[l+1]&&fabs(r.S[l+1]-hi[j])<tol)||(r.w[l+1]<r.w[l]&&fabs(r.S[l+1]-lo[j])<tol));}}
 return r;}

struct Pil{V u,s;}; // the slope s[i] on [u[i],u[i+1])
// `stringSlope X k z`
Pil slope(const V&x,const Str&r,int k,double z){int n=x.size(),m=r.w.size();const V&t=r.t,&w=r.w;Pil q{{0},{}};
 V M(n+1,0.);for(int i=0;i<n;i++)M[i+1]=M[i]+x[i];
 auto ext=[&](int i){return i==0||i+1==m||((w[i-1]<w[i])!=(w[i]<w[i+1]));};
 if(m==1){q.u.push_back(1);q.s.push_back(0);return q;}
 for(int a=0;a+1<m;){int b=a+1;while(!ext(b))b++;double dir=w[a]<w[a+1]?1:-1;
  auto cut=[&](int j){return j<=a?(a?(t[a]+t[a+1])/2:0.):j>b?(b+1==m?1.:(t[b]+t[b+1])/2):t[j];};
  for(int j=a;j<=b;j++){int l=max(a,min(max(j-k,0),max(b-2*k,0))),h=min(b+1,l+2*k+1);double u=cut(l),v=cut(h);
   int i0=lower_bound(x.begin(),x.end(),u)-x.begin(),i1=upper_bound(x.begin(),x.end(),v)-x.begin();double c=i1-i0,d=v-u;
   double fit=12/(d*d*d)*(M[i1]-M[i0]-c*(u+v)/2)/n,se=sqrt(12*c/n/n)/(d*d);
   q.u.push_back(cut(j+1));q.s.push_back(dir*max(0.,dir*fit+z*se));}
  a=b;}
 CHECK(q.u.back()==1);return q;}
// integral of the integral of the slope, at i/G
V twice(const Pil&q,int G){V P(G+1);int i=0;double g=0,p=0;for(int j=0;j<=G;j++){double x=(double)j/G;
  while(i+1<(int)q.s.size()&&q.u[i+1]<=x){double d=q.u[i+1]-q.u[i];p+=g*d+q.s[i]*d*d/2;g+=q.s[i]*d;i++;}
  double d=x-q.u[i];P[j]=p+g*d+q.s[i]*d*d/2;}return P;}
// minimize int H^2 - 2 int H g over the partitions with ends i/G and bins <= cap; P the integral of g
vector<int> fit(const V&N,const V&P,double cap){int G=N.size()-1,W=min((double)G,floor(cap*G+1e-9));CHECK(W>=1);V O(G+1,0.);vector<int>p(G+1);
 for(int j=1;j<=G;j++){double m=1e300;for(int i=max(0,j-W);i<j;i++){double D=N[j]-N[i],v=O[i]+D*G/(j-i)*(D-2*(P[j]-P[i]));if(v<m)m=v,p[j]=i;}O[j]=m;}
 vector<int>e{G};while(e.back()>0)e.push_back(p[e.back()]);reverse(e.begin(),e.end());return e;}
int grid(int n){int G=1;while(G<32*sqrt((double)n))G*=2;return G;}

struct Two{V a,b;Pil q;V cc;int m;}; // integrals of the string slope and of the cosine slope at i/G, and the slopes
Two slopes(const V&x,int G){int n=x.size();Two r;r.q=slope(x,taut(x,.5/sqrt((double)n)),lround(pow(n,1/6.)),1);r.a=twice(r.q,G);
 int K=cbrt(n)+1e-9;r.m=1;r.cc.assign(K+1,0.);double b1=1e300,s1=0;for(int j=1;j<=K;j++){double a=0,b=0;for(double y:x){double z=sqrt(2.)*cos(M_PI*j*y);a+=z;b+=z*z;}
  r.cc[j]=a/n;s1+=1./n-(a*a-b)/(n*(n-1.));if(s1<b1)b1=s1,r.m=j;}
 r.b.resize(G+1);for(int i=0;i<=G;i++){double z=(double)i/G,y=z;for(int j=1;j<=r.m;j++)y+=r.cc[j]*sqrt(2.)*sin(M_PI*j*z)/(M_PI*j);r.b[i]=y;}
 return r;}
V mean(const Two&t){V P=t.a;for(size_t i=0;i<P.size();i++)P[i]=(P[i]+t.b[i])/2;return P;}
// at each point the slope that is larger in absolute value; midpoint rule with D points in a cell
V steeper(const Two&t,int G){const int D=8;V P(G+1,0.);double g=0,p=0,h=1./G/D;int i=0;for(int j=0;j<G*D;j++){double x=(j+.5)*h;while(t.q.u[i+1]<=x)i++;
  double c=0;for(int k=1;k<=t.m;k++)c-=t.cc[k]*sqrt(2.)*M_PI*k*sin(M_PI*k*x);double s=fabs(t.q.s[i])>fabs(c)?t.q.s[i]:c;
  p+=g*h+s*h*h/2;g+=s*h;if(j%D==D-1)P[j/D+1]=p;}return P;}
V counts(const V&x,int G){V N(G+1);for(int i=0;i<=G;i++)N[i]=(lower_bound(x.begin(),x.end(),(double)i/G)-x.begin())/(double)x.size();return N;}
// five-fold cross-validation of the two final histograms: true for the string
bool choose(const V&x,double c,mt19937_64&g){int n=x.size();vector<int>f(n);for(int i=0;i<n;i++)f[i]=i%5;shuffle(f.begin(),f.end(),g);double d=0;
 for(int k=0;k<5;k++){V a,b;for(int i=0;i<n;i++)(f[i]==k?b:a).push_back(x[i]);int G=grid(a.size());V N=counts(a,G),M=counts(b,G);Two t=slopes(a,G);
  for(int w:{0,1}){auto e=fit(N,w?t.b:t.a,c/cbrt((double)a.size()));for(size_t i=1;i<e.size();i++){double D=N[e[i]]-N[e[i-1]],h=D*G/(e[i]-e[i-1]);d+=(w?-1:1)*(h*D-2*h*(M[e[i]]-M[e[i-1]]));}}}
 return d<=0;}

int main(int c,char**v){CHECK(c==6);string dn=v[1];int n=atof(v[2]),R=atoi(v[3]);string dir=v[4];mt19937_64 g(hash<string>{}(dn)+n+1000003ull*atoi(v[5]));uniform_real_distribution<double>U;
 auto ga=[](double x,double m,double s){return exp(-.5*pow((x-m)/s,2))/s;};
 auto f0=[&](double x)->double{auto ramp=[&](double a,double b){return x<a?0.:x>b?1.:(x-a)/(b-a);};
  if(dn=="linear")return 2*x;if(dn=="exponential")return exp(-5*x);if(dn=="normal")return ga(x,.5,.15);
  if(dn=="laplace")return exp(-fabs(x-.5)/.1);if(dn=="cosine")return 1+.8*cos(2*M_PI*x);if(dn=="wave")return 1+.8*cos(4*M_PI*x);
  if(dn=="bimodal")return .6*ga(x,.3,.12)+.4*ga(x,.72,.05);if(dn=="uniform")return 1;
  if(dn=="steps")return .4+1.2*ramp(.3,.4)-.8*ramp(.7,.8);if(dn=="plateau")return 1+2*ramp(.8,1);if(dn=="bump")return 1+2*ga(x,.5,.04)*.04;
  CHECK(dn=="kinks");V X={0,.2,.35,.7,1},Y={.3,1.8,.6,1.6,.4};int i=0;while(i<3&&x>X[i+1])i++;return Y[i]+(Y[i+1]-Y[i])/(X[i+1]-X[i])*(x-X[i]);};
 V C(Z+1,0.);for(int i=0;i<Z;i++)C[i+1]=C[i]+(f0((double)i/Z)+4*f0((i+.5)/Z)+f0((i+1.)/Z))/6/Z;
 double tot=C[Z],n2=0;for(auto&x:C)x/=tot;for(int i=0;i<Z;i++){double a=f0((double)i/Z)/tot,m=f0((i+.5)/Z)/tot,b=f0((i+1.)/Z)/tot;n2+=(a*a+4*m*m+b*b)/6/Z;}
 int G=grid(n);double T=cbrt(n);V F(G+1);for(int i=0;i<=G;i++)F[i]=C[(long)i*Z/G];
 ofstream out(dir+"/"+dn+"_"+to_string(n)+".csv");
 for(int q=0;q<R;q++){V x(n);for(auto&y:x){double u=U(g);int i=min<int>(upper_bound(C.begin(),C.end(),u)-C.begin()-1,Z-1);y=min((i+(u-C[i])/(C[i+1]-C[i]))/Z,1-1e-12);}
  sort(x.begin(),x.end());V N(G+1);for(int i=0;i<=G;i++)N[i]=(lower_bound(x.begin(),x.end(),(double)i/G)-x.begin())/(double)n;
  auto put=[&](string s,const vector<int>&e){double L=n2;for(size_t i=1;i<e.size();i++){double D=N[e[i]]-N[e[i-1]],h=D*G/(e[i]-e[i-1]);L+=h*D-2*h*(F[e[i]]-F[e[i-1]]);}out<<dn<<","<<n<<","<<q<<","<<s<<","<<L*T*T<<","<<e.size()-1<<"\n";};
  put("oracle",fit(N,F,12/T));
  Two t=slopes(x,G);V m=mean(t),l=steeper(t,G);
  for(int c:{1,12}){string e=" c="+to_string(c);auto A=fit(N,t.a,c/T),B=fit(N,t.b,c/T);put("string"+e,A);put("cosine"+e,B);
   put("mean"+e,fit(N,m,c/T));put("steeper"+e,fit(N,l,c/T));mt19937_64 h(q+1);put("choice"+e,choose(x,c,h)?A:B);}}}
