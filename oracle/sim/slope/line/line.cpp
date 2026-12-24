// The slope rule on the whole line, with normal kernel estimates. Arguments: law n samples seed [test].
// Output, one line per sample and rule: law n sample rule cap loss bins bandwidth slope-error.
// With slope g' for a kernel estimate g the criterion is int (H-g)^2 up to a constant.
#include <bits/stdc++.h>
using namespace std; typedef vector<double> V;
#define CHECK(c) if(!(c)){fprintf(stderr,"check failed, line %d\n",__LINE__);exit(1);}
const double PI=M_PI, INF=1e300;
double ph(double z){return exp(-z*z/2)/sqrt(2*PI);} double Ph(double z){return erfc(-z/sqrt(2.))/2;}

struct Law{V w,m,s;bool cauchy=false; // f, F, int f^2 up to x, f'
 double f(double x)const{if(cauchy)return 1/(PI*(1+x*x));double r=0;for(size_t i=0;i<w.size();i++)r+=w[i]*ph((x-m[i])/s[i])/s[i];return r;}
 double d(double x)const{if(cauchy)return -2*x/(PI*(1+x*x)*(1+x*x));double r=0;for(size_t i=0;i<w.size();i++){double z=(x-m[i])/s[i];r-=w[i]*z*ph(z)/s[i]/s[i];}return r;}
 double F(double x)const{if(cauchy)return .5+atan(x)/PI;double r=0;for(size_t i=0;i<w.size();i++)r+=w[i]*Ph((x-m[i])/s[i]);return r;}
 double Q(double x)const{if(cauchy)return (x/(1+x*x)+atan(x))/(2*PI*PI)+1/(4*PI);double r=0;for(size_t i=0;i<w.size();i++)for(size_t j=0;j<w.size();j++){
   double v=s[i]*s[i]+s[j]*s[j],c=(m[i]*s[j]*s[j]+m[j]*s[i]*s[i])/v,t=s[i]*s[j]/sqrt(v);r+=w[i]*w[j]*ph((m[i]-m[j])/sqrt(v))/sqrt(v)*Ph((x-c)/t);}return r;}
 double draw(mt19937_64&g)const{if(cauchy)return cauchy_distribution<double>()(g);double u=uniform_real_distribution<double>()(g);size_t i=0;while(i+1<w.size()&&u>w[i])u-=w[i++];return m[i]+s[i]*normal_distribution<double>()(g);}};
// Marron and Wand (1992), Table 1, as in ../../whole/densities.R
Law law(const string&k){Law l;if(k=="cauchy"){l.cauchy=true;return l;}
 if(k=="gaussian")l={{1},{0},{1}};else if(k=="skewed")l={{.2,.2,.6},{0,.5,13/12.},{1,2/3.,5/9.}};
 else if(k=="strongly_skewed")for(int i=0;i<8;i++){double q=pow(2/3.,i);l.w.push_back(.125);l.m.push_back(3*(q-1));l.s.push_back(q);}
 else if(k=="kurtotic")l={{2/3.,1/3.},{0,0},{1,.1}};else if(k=="outlier")l={{.1,.9},{0,0},{1,.1}};
 else if(k=="bimodal")l={{.5,.5},{-1,1},{2/3.,2/3.}};else if(k=="separated")l={{.5,.5},{-1.5,1.5},{.5,.5}};
 else if(k=="skewed_bimodal")l={{.75,.25},{0,1.5},{1,1/3.}};else if(k=="trimodal")l={{.45,.45,.1},{-1.2,1.2,0},{.6,.6,.25}};
 else{CHECK(k=="claw");l={{.5},{0},{1}};for(int i=0;i<5;i++){l.w.push_back(.1);l.m.push_back(i/2.-1);l.s.push_back(.1);}}
 return l;}

// Kernel sums at nodes b/20 apart, near the data only. The data are shared linearly between two nodes.
struct Nodes{double h;vector<long long>k;V c;};
Nodes nodes(const V&x,double b){Nodes q;q.h=b/20;const int R=170;int n=x.size();
 for(double y:x){long long a=floor(y/q.h),lo=a-R;if(!q.k.empty())lo=max(lo,q.k.back()+1);for(long long i=lo;i<=a+1+R;i++)q.k.push_back(i);}
 q.c.assign(q.k.size(),0.);size_t p=0;for(double y:x){double z=y/q.h;long long a=floor(z);while(q.k[p]<a)p++;q.c[p]+=(1-(z-a))/n;q.c[p+1]+=(z-a)/n;}
 return q;}
V conv(const Nodes&q,const function<double(double)>&K){const int R=170;V t(2*R+1),r(q.k.size(),0.);for(int i=-R;i<=R;i++)t[i+R]=K(i*q.h);
 for(size_t p=0;p<q.k.size();p++)if(q.c[p]>0){double c=q.c[p];double*o=&r[p-R+0];CHECK(p>=(size_t)R);for(int i=0;i<=2*R;i++)o[i]+=c*t[i];}return r;}
double dot(const V&a,const V&b){double r=0;for(size_t i=0;i<a.size();i++)r+=a[i]*b[i];return r;}

struct Est{Nodes q;V g,d,A,B;double b; // value, slope, and the integrals of g and g^2 up to the nodes
 Est(const V&x,double b_):b(b_){q=nodes(x,b);double z=b;g=conv(q,[z](double u){return ph(u/z)/z;});d=conv(q,[z](double u){return -u/z*ph(u/z)/z/z;});
  size_t m=g.size();A.assign(m,0.);B.assign(m,0.);for(size_t i=1;i<m;i++){A[i]=A[i-1];B[i]=B[i-1];if(q.k[i]==q.k[i-1]+1){auto p=part(i-1,1);A[i]+=p.first;B[i]+=p.second;}}
  CHECK(fabs(A[m-1]-1)<1e-7);}
 double val(size_t i,double t)const{double h=q.h,u=1-t;return g[i]*(1+2*t)*u*u+d[i]*h*t*u*u+g[i+1]*t*t*(3-2*t)-d[i+1]*h*t*t*u;}
 pair<double,double>part(size_t i,double t)const{static const double z[3]={-sqrt(.6),0,sqrt(.6)},w[3]={5/18.,8/18.,5/18.};double a=0,b=0;for(int j=0;j<3;j++){double v=val(i,t*(1+z[j])/2);a+=w[j]*v;b+=w[j]*v*v;}return {a*t*q.h,b*t*q.h};}
 void at(double x,double&a,double&s)const{double z=x/q.h;long long k=floor(z);size_t i=upper_bound(q.k.begin(),q.k.end(),k)-q.k.begin();if(!i){a=s=0;return;}i--;a=A[i];s=B[i];if(q.k[i]==k&&i+1<q.k.size()&&q.k[i+1]==k+1){auto p=part(i,z-k);a+=p.first;s+=p.second;}}
 double err(const Law&l)const{double r=0;for(size_t i=0;i<d.size();i++){double e=d[i]-l.d(q.k[i]*q.h);r+=e*e;}return r*q.h;}};

// Unbiased estimates of int (g-f)^2 and int (g'-f')^2 up to constants
void scores(const V&x,double b,double&dens,double&slope){double n=x.size(),z=b;Nodes q=nodes(x,b);V g=conv(q,[z](double u){return ph(u/z)/z;}),d=conv(q,[z](double u){return -u/z*ph(u/z)/z/z;}),e=conv(q,[z](double u){u/=z;return (u*u-1)*ph(u)/z/z/z;});
 auto own=[&](const function<double(double)>&K){double s=0;for(double y:x){double t=y/q.h;t-=floor(t);s+=(t*t+(1-t)*(1-t))*K(0)+2*t*(1-t)*K(q.h);}return s/n;};
 double a=own([z](double u){return ph(u/z)/z;}),c=own([z](double u){u/=z;return (u*u-1)*ph(u)/z/z/z;});
 dens=dot(g,g)*q.h-2*(n*dot(q.c,g)-a)/(n-1);slope=dot(d,d)*q.h+2*(n*dot(q.c,e)-c)/(n-1);}
double robust(const V&x){int n=x.size();double m=0,v=0;for(double y:x)m+=y/n;for(double y:x)v+=(y-m)*(y-m)/(n-1);auto Q=[&](double p){double t=p*(n-1);int i=t;return x[i]+(t-i)*(x[min(i+1,n-1)]-x[i]);};return min(sqrt(v),(Q(.75)-Q(.25))/1.349);}
// Sheather and Jones (1991), solving the equation, as in R's bw.SJ
double sj(const V&x){double n=x.size(),s=robust(x);
 auto D4=[&](double h){Nodes q=nodes(x,h);V r=conv(q,[h](double u){u=u*u/h/h;return (u*u-6*u+3)*exp(-u/2);});return n*n*dot(q.c,r)/(n*(n-1)*pow(h,5)*sqrt(2*PI));};
 double h6=1.23*s*pow(n,-1/9.);Nodes q=nodes(x,h6);V r=conv(q,[h6](double u){u=u*u/h6/h6;return (u*u*u-15*u*u+45*u-15)*exp(-u/2);});double T=-n*n*dot(q.c,r)/(n*(n-1)*pow(h6,7)*sqrt(2*PI));
 double al=1.357*pow(D4(1.24*s*pow(n,-1/7.))/T,1/7.),c=1/(2*sqrt(PI)*n);auto fn=[&](double h){return pow(c/D4(al*pow(h,5/7.)),.2)-h;};
 double hi=1.144*s*pow(n,-.2),lo=.1*hi;while(fn(lo)<0)lo/=2;while(fn(hi)>0)hi*=1.5;for(int i=0;i<18;i++){double m=sqrt(lo*hi);(fn(m)>0?lo:hi)=m;}return sqrt(lo*hi);}

struct Cand{V t,N;}; // possible knots, just left or just right of the observations, and the share of the sample before them
Cand cand(const V&x,const V&caps){int n=x.size();vector<pair<double,double>>c;for(int i=0;i<n;i++)c.push_back({x[i],(double)i}),c.push_back({x[i],i+1.});
 for(double w:caps)for(int i=0;i<=n;i++){double l=i?x[i-1]:-INF,r=i<n?x[i]:INF;if(r-l>w){if(i)c.push_back({l+w,(double)i});if(i<n)c.push_back({r-w,(double)i});}}
 sort(c.begin(),c.end());Cand r;for(auto&p:c){r.t.push_back(p.first);r.N.push_back(p.second/n);}return r;}
// Shortest path for int (H-g)^2. Stretches without observations may have no bin. A and B are the integrals of g and g^2.
// Stops when the loss inside the bin alone exceeds the best cost by M, which is 4 times the largest price r^2/w of a
// single bin over 2^k possible knots, k >= 5. Argument `test` compares with the full search.
double price(const Cand&c,const V&A){double M=0;int m=c.t.size();for(int L=32;L<m;L*=2)for(int i=0;i+L<m;i++){double w=c.t[i+L]-c.t[i],r=c.N[i+L]-c.N[i]-A[i+L]+A[i];if(w>0)M=max(M,r*r/w);}return 4*M;}
double path(const Cand&c,const V&A,const V&B,double cap,double M,vector<pair<int,int>>&bins){int m=c.t.size();V O(m,0.);vector<int>p(m,-1);const int K=128;double v[K],s[K];
 const double*t=c.t.data(),*N=c.N.data(),*a=A.data(),*b=B.data(),*o=O.data();
 for(int j=1;j<m;j++){double best=INF;int q=-1;if(N[j]==N[j-1])best=O[j-1]+b[j]-b[j-1],q=-2-(j-1);double tj=t[j],Nj=N[j],aj=a[j],bj=b[j],w0=cap*(1+1e-9)+1e-12*fabs(tj);
  for(int hi=j;hi>0;hi-=K){int lo=max(0,hi-K),k=hi-lo;
   for(int i=0;i<k;i++){double w=max(tj-t[lo+i],1e-290),g=aj-a[lo+i],r=Nj-N[lo+i]-g,z=bj-b[lo+i]-g*g/w;s[i]=o[lo+i]+z;v[i]=(tj-t[lo+i]<=w0&&tj>t[lo+i])?s[i]+r*r/w:INF;}
   double u=INF,l=INF;for(int i=0;i<k;i++){u=min(u,v[i]);l=min(l,s[i]);}
   if(u<best){best=u;for(int i=0;i<k;i++)if(v[i]==u){q=lo+i;break;}}
   if(tj-t[lo]>w0||l>best+M)break;}
  CHECK(q!=-1||best==INF);O[j]=best;p[j]=q;}
 bins.clear();for(int j=m-1;j>0;){int q=p[j];CHECK(q!=-1);if(q>=0)bins.push_back({q,j}),j=q;else j=-2-q;}reverse(bins.begin(),bins.end());return O[m-1];}

int main(int c,char**v){CHECK(c>=5);string id=v[1];int n=atof(v[2]),R=atoi(v[3]);Law l=law(id);mt19937_64 g(hash<string>{}(id)+n+1000003ull*atoi(v[4]));bool test=c>5;double T=cbrt(n),n2=l.Q(1e12),J=0;
 for(int i=-4000000;i<4000000;i++){double x=(i+.5)*1e-5,y=l.d(x);J+=y*y*1e-5;}
 const V a={1,3,12};
 for(int q=0;q<R;q++){V x(n);for(auto&y:x)y=l.draw(g);sort(x.begin(),x.end());Cand k=cand(x,{1/T,3/T,12/T});int m=k.t.size();
  auto put=[&](string s,double cap,const V&A,const V&B,double b,double e){vector<pair<int,int>>w;double M=price(k,A);double o=path(k,A,B,cap,M,w);
   if(test){vector<pair<int,int>>w2;double o2=path(k,A,B,cap,INF,w2);if(fabs(o2-o)>1e-12)printf("PRUNED %g %g\n",o,o2);}
   double L=n2,tot=0;for(auto&z:w){double W=k.t[z.second]-k.t[z.first],p=k.N[z.second]-k.N[z.first];tot+=p;L+=p/W*(p-2*(l.F(k.t[z.second])-l.F(k.t[z.first])));}CHECK(fabs(tot-1)<1e-9);
   if(s=="oracle")CHECK(fabs(L-(o+B[0]+n2-B[m-1]))<1e-10);
   printf("%s %d %d %s %.4g %.5g %zu %.4g %.4g\n",id.c_str(),n,q,s.c_str(),cap>1e200?INFINITY:cap*T,L*T*T,w.size(),b,e/J);};
  V A(m),B(m);for(int i=0;i<m;i++)A[i]=l.F(k.t[i]),B[i]=l.Q(k.t[i]);put("oracle",INF,A,B,0,0);
  double s=robust(x);vector<pair<string,double>>bw;bw.push_back({"theory",pow(n+1.,-1/6.)});bw.push_back({"slope-ref",pow(.8/n,1/7.)*s});
  double d1=INF,d2=INF,b1=0,b2=0,b3=0,d3=INF;for(int i=0;i<28;i++){double b=1.5*s*pow(2,-i/4.);if(b<s/n)break;double y,z;scores(x,b,y,z);if(y<d1)d1=y,b1=b;if(z<d2&&n*pow(b/s,3)>=log(n))d2=z,b2=b;double e=Est(x,b).err(l);if(e<d3)d3=e,b3=b;}
  bw.push_back({"density-CV",b1});double bs=sj(x);bw.push_back({"SJ",bs});bw.push_back({"SJ-slope",bs*pow(.8/n,1/7.)/pow(4./(3*n),.2)});bw.push_back({"slope-CV",b2});bw.push_back({"slope-best",b3});
  for(auto&w:bw){Est e(x,w.second);for(int i=0;i<m;i++)e.at(k.t[i],A[i],B[i]);double er=e.err(l);
   for(double z:a)if(z==12||n<50000||w.first=="theory")put(w.first,z/T,A,B,w.second,er);if(n<50000)put(w.first,INF,A,B,w.second,er);}
  fflush(stdout);}
}
