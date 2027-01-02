// The rules of the comparison, each from a sorted sample to a histogram. By an AI agent. SPEC.md says what each rule is.
// g++ -O3 -march=native -mprefer-vector-width=512 -ffast-math -std=c++17 -shared -fPIC rules.cpp -o rules.so
// With -ffast-math there are no infinities here: BIG stands for one.
#include "../sim/treepilot/pilot.hpp"
typedef vector<D> V; typedef vector<int> Vi;
const D BIG=1e300;
inline D sq(D x){return x*x;}
// natural logarithm for normal x>0, the formula of fdlibm without its branches, so that loops run in vector form. Error below 3e-16 max(1,|log x|)
inline D ln(D x){long long u;memcpy(&u,&x,8);long long e=(u-0x3FE6A09E667F3BCDLL)>>52;u-=e<<52;D m;memcpy(&m,&u,8);D f=m-1,s=f/(2+f),z=s*s;D R=z*(0.6666666666666735+z*(0.3999999999940942+z*(0.2857142874366239+z*(0.2222219843214978+z*(0.1818357216161805+z*(0.1531383769920937+z*0.1479819860511658))))));return (D)e*0.693147180559945309417+(2*s+s*R);}
inline D Phi(D z){return .5*erfc(-z*M_SQRT1_2);}
// log of the gamma function for x>0, in a form that can be vectorized
inline D lgam(D x){D p=x*(x+1)*(x+2)*(x+3)*(x+4)*(x+5)*(x+6)*(x+7),y=x+8,i=1/y,j=i*i;return (y-.5)*ln(y)-y+.91893853320467274178+i*(1./12-j*(1./360-j*(1./1260-j*(1./1680-j/1188))))-ln(p);}

struct Out{V e,h;void bin(D r,D g){e.push_back(r);h.push_back(g);}};            // right ends of the bins and heights. The first edge is put in by hand

struct S{const D*x;long n;int dom;D a,b,w;V y;                                   // y: the sample in units of the interval [a,b], which is [0,1], [0,max] or [min,max]
  V z;Vi c;                                                                      // distinct values z_1<z_2<..., and c_i = number of observations <= z_i, with c_0=0 in front
  Vi tab;int T;
  S(const D*x,long n,int dom):x(x),n(n),dom(dom),y(n),c(1,0){a=dom==2?x[0]:0;b=dom==0?1:x[n-1];w=b-a;
    for(long i=0;i<n;i++)y[i]=min(1.,max(0.,x[i]/w-a/w));
    for(long i=0;i<n;i++)if(i+1==n||x[i+1]>x[i])z.push_back(x[i]),c.push_back(i+1);
    T=1;while(T<2*n)T*=2;tab.assign(T+2,0);for(D v:y)tab[min(T-1,(int)(v*T))+1]++;for(int i=0;i<=T;i++)tab[i+1]+=tab[i];}
  int below(D t)const{if(t<=0)return 0;if(t>=1)return n;int k=min(T-1,(int)(t*T));int l=tab[k],r=tab[k+1];if(r-l<9){while(l<r&&y[l]<t)l++;return l;}return lower_bound(y.begin()+l,y.begin()+r,t)-y.begin();}
  D at(D t)const{return t<=0?a:t>=1?b:a+t*w;}
  Vi counts(const V&t)const{Vi r(t.size());for(size_t i=0;i<t.size();i++)r[i]=below(t[i]);return r;}
  void hist(const V&t,Out&o)const{o.e={at(t[0])};int p=0;for(size_t i=1;i<t.size();i++){int q=i+1==t.size()?n:below(t[i]);D l=at(t[i-1]),r=at(t[i]);if(r>o.e.back()){o.bin(r,(D)(q-p)/n/(r-l));p=q;}}}
  void equal(D k,Out&o)const{k=max(1.,floor(k));o.e={a};if(k<=4*n){V t((int)k+1);for(int i=0;i<=k;i++)t[i]=i/k;hist(t,o);return;}              // many bins: only those with observations, and the gaps
    // cuts are r+j*u with whole j and r = a modulo u, which is exact, so they are precise near 0 also if a is huge. Where two cuts are the same double, the bin ends at the next double
    D u=w/k,r0=fmod(a,u);auto bin=[&](D v){return floor((v-r0)/u);};D ja=bin(a+u/2),jb=ja+k-1;auto of=[&](D v){return min(jb,max(ja,bin(v)));};
    for(long i=0;i<n;){D j=of(x[i]);long p=i;while(i<n&&of(x[i])==j)i++;D l=max(j==ja?a:r0+j*u,o.e.back()),r=j==jb?b:r0+(j+1)*u;if(r<=l)r=nextafter(l,DBL_MAX);if(l>o.e.back())o.bin(l,0);o.bin(r,(D)(i-p)/n/max(u,r-l));}}
};

// ------------------------------------------------------------------------------------------------ equal bins
// numbers of bins that are tried: all up to 2000, then steps of one percent, up to n/log n
Vi menu(long n){Vi k;int K=max(1,(int)floor(n/log((D)n)));for(int i=1;i<=K;i+=i<2000?1:i/100)k.push_back(i);return k;}
template<class F>void eachk(const S&s,const Vi&ks,F f){Vi N;for(int k:ks){N.assign(k,0);if((D)k*16>s.n)for(D v:s.y)N[min(k-1,(int)(v*k))]++;else{int p=0;for(int j=1;j<=k;j++){int q=j==k?s.n:s.below((D)j/k);N[j-1]=q-p;p=q;}}f(k,N);}}
D loglik(const Vi&N,D k,D n){D l=0;for(int m:N)if(m)l+=m*log(m*k/n);return l;}
int freedman(const S&s,Out&o){auto q=[&](D p){D t=p*(s.n-1);long i=t;return s.x[i]+(t-i)*(s.x[min(s.n-1,i+1)]-s.x[i]);};D h=2*(q(.75)-q(.25))*pow(s.n,-1./3);if(h<=0)return -1;s.equal(ceil(s.w/h),o);return 0;}
// which 2: cross-validation, 3: AIC, 4: Birge and Rozenholc
void penal(const S&s,int which,Out&o){D n=s.n,best=-BIG;int kb=1;eachk(s,menu(s.n),[&](int k,const Vi&N){D v;if(which==2){D q=0;for(int m:N)q+=(D)m*m;v=-k*(2/(n-1)-(n+1)/(n-1)*q/n/n);}else v=loglik(N,k,n)-(k-1)-(which==4?pow(log((D)k),2.5):0);if(v>best)best=v,kb=k;});s.equal(kb,o);}
// least squares linear spline on m equal cells of [0,1]: values at the knots, and its integral
struct Spline{V f,I;int m;void prep(){I.assign(m+1,0);for(int i=0;i<m;i++)I[i+1]=I[i]+(f[i]+f[i+1])/(2*m);}
  D F(D t)const{int i=min(m-1,max(0,(int)(t*m)));D u=t*m-i;return I[i]+(u*f[i]+u*u/2*(f[i+1]-f[i]))/m;}};
Spline solve(const V&y,int m){V B(m+1,0),d(m+1,4./6/m);d[0]=d[m]=2./6/m;for(D v:y){int i=min(m-1,(int)(v*m));D u=v*m-i;B[i]+=1-u;B[i+1]+=u;}D e=1./6/m,n=y.size();for(D&v:B)v/=n;for(int i=1;i<=m;i++){D r=e/d[i-1];d[i]-=r*e;B[i]-=r*B[i-1];}Spline g;g.m=m;g.f.resize(m+1);
  for(int i=m;i>=0;i--)g.f[i]=(B[i]-(i<m?e*g.f[i+1]:0))/d[i];g.prep();return g;}
void splinecount(const S&s,Out&o){D n=s.n;auto g=solve(s.y,ceil(pow(n,.25)-1e-9));D c=pow(n,1./3),l=log(n),best=BIG;Vi ks;for(int k=max(1.,ceil(c/l));k<=c*l;k++)ks.push_back(k);int kb=1;
  eachk(s,ks,[&](int k,const Vi&N){D v=0,p=0;for(int j=0;j<k;j++){D q=g.F((j+1.)/k),a=N[j]/n;v+=a*(a-2*(q-p));p=q;}v*=k;if(v<best)best=v,kb=k;});s.equal(kb,o);}

// ------------------------------------------------------------------------------------------------ fits
// The program `histogram`, type irregular or combined, penalty B, greedy search. The first cut is halfway between the two smallest observations, the others are 1e-7 of the range after an observation. An end that is not known is moved out by the same step
void rmg(const S&s,bool combined,Out&o){const D eps=1e-7;const V&y=s.y;long m=s.n;V g={s.dom==2?-eps:0.};Vi N={0};if(m>1){g.push_back((y[0]+y[1])/2);for(long i=1;i<m;i++)if(y[i]+eps>g.back())g.push_back(y[i]+eps);}
  if(s.dom==0){if(m>1)g.pop_back();while(g.back()>=1)g.pop_back();g.push_back(1);}if(g[1]<=g[0])g.erase(g.begin()+1);for(size_t j=1;j<g.size();j++)N.push_back(j+1==g.size()?m:upper_bound(y.begin()+N[j-1],y.end(),g[j])-y.begin());
  int G=g.size()-1;D n=s.n;auto L=[&](int i,int j)->D{D m=N[j]-N[i],w=g[j]-g[i];return m>0?m*log(m/w/n):0;};Vi b;int most=ceil(min(max(100.,pow((D)G,1./3)),(D)G));
  if(G>most){b={0,G};V inc(G+1,-BIG);auto up=[&](int i,int j){D old=L(i,j),A=g[i],Bb=g[j];int a=N[i],e=N[j];const D*gp=&g[0];const int*Np=&N[0];D*I=&inc[0];for(int k=i+1;k<j;k++){D m=Np[k]-a,q=e-Np[k];I[k]=(m>0?m*ln(max(m,.5)/(gp[k]-A)/n)-old:0)+(q>0?q*ln(max(q,.5)/(Bb-gp[k])/n):0);}};up(0,G);
    while((int)b.size()<most+1){int k=max_element(inc.begin(),inc.end())-inc.begin();if(inc[k]<=0)break;auto it=lower_bound(b.begin(),b.end(),k);int j=*it,i=*(it-1);b.insert(it,k);inc[k]=-BIG;up(i,k);up(k,j);}}
  else for(int i=0;i<=G;i++)b.push_back(i);
  int M=b.size()-1;vector<V>W(M+1,V(M+1)),A(M+1,V(M+1,-BIG));vector<Vi>P(M+1,Vi(M+1,0));for(int i=0;i<M;i++)for(int j=i+1;j<=M;j++)W[j][i]=L(b[i],b[j]);A[0][0]=0;
  for(int d=1;d<=M;d++)for(int j=d;j<=M;j++)for(int i=d-1;i<j;i++){D v=A[d-1][i]+W[j][i];if(v>A[d][j])A[d][j]=v,P[d][j]=i;}
  D best=-BIG,lc=0;int db=1;for(int d=1;d<=M;d++){if(d>1)lc+=log((n-d+1)/(d-1));D v=A[d][M]-lc-(d-1)-pow(log((D)d),2.5);if(v>best)best=v,db=d;}
  if(combined){D br=-BIG;int kb=1;Vi ks;for(int k:menu(s.n))if(k<=1000)ks.push_back(k);eachk(s,ks,[&](int k,const Vi&C){D v=0;for(int m:C)if(m)v+=m*log(m*(D)k/n);v-=k-1+pow(log((D)k),2.5);if(v>br)br=v,kb=k;});if(br>=best){s.equal(kb,o);return;}}
  Vi r;for(int d=db,j=M;d>=0;d--){r.push_back(b[j]);j=P[d][j];}reverse(r.begin(),r.end());o.e={s.a+s.w*g[r[0]]};for(size_t i=1;i<r.size();i++){D e=s.a+s.w*g[r[i]];o.bin(e,(N[r[i]]-N[r[i-1]])/n/(e-o.e.back()));}}
// Bayesian blocks for events, as astropy. Exact: a start that loses now with its price unpaid can never win later. 32 ends are done together, which saves traffic to the memory
void blocks(const S&s,Out&o,D p0){const V&z=s.z;int K=z.size();V g(K+1);g[0]=s.a;g[K]=s.b;for(int i=1;i<K;i++)g[i]=(z[i-1]+z[i])/2;D n=s.n,price=4-log(73.53*p0*pow(n,-.478));V B(K+1);Vi P(K+1,0);B[0]=0;V cb={0},cg={g[0]},cn={0};Vi ci={0};const int T=32,Z=512;D r[Z];
  auto look=[&](int j,int from,int to,D&best,int&arg){D gj=g[j],nj=s.c[j];const D*b=&cb[0]+from,*h=&cg[0]+from,*N=&cn[0]+from;int m=to-from;for(int i=0;i<m;i++){D q=nj-N[i];r[i]=b[i]+q*ln(q/(gj-h[i]));}D v=-BIG;for(int i=0;i<m;i++)v=max(v,r[i]);if(v>best){int i=0;while(r[i]<v)i++;best=v;arg=from+i;}};
  for(int j0=1;j0<=K;j0+=T){int m=ci.size(),t=min(T,K-j0+1);D best[T];int arg[T];for(int i=0;i<t;i++)best[i]=-BIG,arg[i]=0;for(int c=0;c<m;c+=Z)for(int i=0;i<t;i++)look(j0+i,c,min(m,c+Z),best[i],arg[i]);
    for(int i=0;i<t;i++){int j=j0+i;if(i)look(j,m,m+i,best[i],arg[i]);P[j]=ci[arg[i]];B[j]=best[i]-price;cb.push_back(B[j]);cg.push_back(g[j]);cn.push_back(s.c[j]);ci.push_back(j);}
    int j=j0+t-1,k=0,M=ci.size();D gj=g[j],nj=s.c[j];V v(M);for(int i=0;i<M-1;i++){D q=nj-cn[i];v[i]=cb[i]+q*log(q/(gj-cg[i]));}v[M-1]=BIG;for(int i=0;i<M;i++)if(v[i]>=B[j]-1e-9*n){cb[k]=cb[i];cg[k]=cg[i];cn[k]=cn[i];ci[k++]=ci[i];}cb.resize(k);cg.resize(k);cn.resize(k);ci.resize(k);}
  Vi q;for(int j=K;j>0;j=P[j])q.push_back(j);reverse(q.begin(),q.end());o.e={g[0]};int p=0;for(int j:q){o.bin(g[j],(s.c[j]-s.c[p])/n/(g[j]-g[p]));p=j;}}
// Random irregular histogram of Simensen, Christensen and Hjort: a=5, uniform prior for the number of bins, a regular grid, their greedy search to 500 cells
void random_irregular(const S&s,Out&o,D a){D n=s.n;int K=min(n,ceil(4*n/sq(log(n))));V g(K+1);for(int i=0;i<=K;i++)g[i]=(D)i/K;V N(K+1);for(int i=0;i<=K;i++)N[i]=i==K?n:s.below(g[i]);
  auto f=[](D a,D m,D w){return lgam(a*w+m)-lgam(a*w)-m*ln(w);};int most=min(K,max((int)ceil(pow(n,1./3)),500));
  if(most<K){V inc(K+1,-BIG);auto up=[&](int i,int j){D old=f(a,N[j]-N[i],g[j]-g[i]),gi=g[i],gj=g[j],Ni=N[i],Nj=N[j];const D*G=&g[0],*M=&N[0];D*I=&inc[0];
      #pragma GCC ivdep
      for(int k=i+1;k<j;k++)I[k]=f(a,M[k]-Ni,G[k]-gi)+f(a,Nj-M[k],gj-G[k])-old;};set<int>b={0,K};up(0,K);
    struct E{D v;int k,i,j;bool operator<(const E&e)const{return v<e.v;}};priority_queue<E>q;auto add=[&](int i,int j){if(j-i<2)return;int k=max_element(inc.begin()+i+1,inc.begin()+j)-inc.begin();q.push({inc[k],k,i,j});};add(0,K);
    while((int)b.size()-1<most){auto e=q.top();q.pop();b.insert(e.k);up(e.i,e.k);up(e.k,e.j);add(e.i,e.k);add(e.k,e.j);}
    V g2,N2;for(int i:b)g2.push_back(g[i]),N2.push_back(N[i]);g=g2;N=N2;}
  int M=g.size()-1;vector<V>W(M+1);for(int j=1;j<=M;j++){W[j].resize(j);D*w=&W[j][0];const D*G=&g[0],*m=&N[0];
    #pragma GCC ivdep
    for(int i=0;i<j;i++)w[i]=f(a,m[j]-m[i],G[j]-G[i]);}
  V A(M+1,-BIG),A2;A[0]=0;vector<vector<short>>P(M+1);D best=-BIG,lc=0;int db=1;
  for(int d=1;d<=M;d++){A2.assign(M+1,-BIG);P[d].assign(M+1,0);for(int j=d;j<=M;j++){const D*w=&W[j][0],*p=&A[0];D m=-BIG;for(int i=d-1;i<j;i++)m=max(m,p[i]+w[i]);int i=d-1;while(p[i]+w[i]<m)i++;A2[j]=m;P[d][j]=i;}swap(A,A2);if(d>1)lc+=log((D)(K-d+1)/(d-1));if(A[M]-lc>best)best=A[M]-lc,db=d;}
  Vi r;for(int d=db,j=M;d>=0;d--){r.push_back(j);if(d)j=P[d][j];}reverse(r.begin(),r.end());o.e={s.a};for(size_t i=1;i<r.size();i++){D w=g[r[i]]-g[r[i-1]],R=s.at(g[r[i]]);if(R>o.e.back())o.bin(R,(N[r[i]]-N[r[i-1]]+a*w)/(n+a)/w/s.w);}}

// ------------------------------------------------------------------------------------------------ a pilot
// A pilot is given by the candidate cuts t, the sample's share below each, and the pilot's mass below each. The closest histogram may leave out the outer bins if the domain has no end there
struct Pilot{V t;V e,Q;bool l=0,r=0;Vi from;};                                          // from[j]: the first start that is tried for a bin that ends at j
V closest_cuts(const Pilot&p){int m=p.t.size();V A(m);Vi P(m,0);A[0]=0;const D*t=&p.t[0],*e=&p.e[0],*Q=&p.Q[0];V v(m);for(int j=1;j<m;j++){D tj=t[j],ej=e[j],Qj=Q[j];const D*a=&A[0];D*r=&v[0];int f=p.from.empty()?0:min(j-1,p.from[j]);for(int i=f;i<j;i++){D d=ej-e[i];r[i]=a[i]+d*(d-2*(Qj-Q[i]))/(tj-t[i]);}
    D b=BIG;for(int i=f;i<j;i++)b=min(b,r[i]);int i=f;while(r[i]>b)i++;A[j]=b;P[j]=i;if(p.l&&b>=0)A[j]=0,P[j]=-1;}
  int j=m-1;if(p.r)j=min_element(A.begin(),A.end())-A.begin();if(p.r&&(j==0||(p.l&&P[j]<0)))return {t[0],t[m-1]};V r;while(j>0&&P[j]>=0){r.push_back(t[j]);j=P[j];}r.push_back(t[j]);reverse(r.begin(),r.end());return r;}
void shares(const S&s,const V&t,Out&o){o.e={t[0]};auto N=[&](D v){return lower_bound(s.x,s.x+s.n,v)-s.x;};long p=t[0]<=s.a&&s.dom<2?0:N(t[0]);for(size_t i=1;i<t.size();i++){long q=s.dom==0&&i+1==t.size()?s.n:N(t[i]);o.bin(t[i],(D)(q-p)/s.n/(t[i]-t[i-1]));p=q;}}
// candidates for a pilot with means q over m equal cells of the interval: 4096 equal steps, and 4096 points that share the variation of q evenly
Pilot candidates(const S&s,const V&q){int m=q.size(),K=min(4096,m),st=m/K;D T=0;for(int i=1;i<m;i++)T+=fabs(q[i]-q[i-1]);vector<char>use(m+1,0);for(int i=0;i<=m;i+=st)use[i]=1;D v=0,nx=T/K,c=0;for(int i=1;i<m;i++){v+=fabs(q[i]-q[i-1]);if(T>0&&v>=nx){use[i]=1;nx=(floor(v*K/T)+1)*T/K;}}
  Pilot p;for(int i=0;i<=m;i++){if(use[i]){D t=(D)i/m;p.t.push_back(t);p.Q.push_back(c);p.e.push_back(i==m?1:(D)s.below(t)/s.n);}if(i<m)c+=q[i]/m;}return p;}
// linear spline on 1,2,4,... equal cells, at most 4 times the power of 2 with 2^(3j)<=n, by leave-one-out cross-validation in squared error
Spline cvspline(const V&y){D n=y.size();int top=1;while(8.*top*top*top<=n)top*=2;top*=4;D best=BIG;Spline r;for(int m=1;m<=top;m*=2){auto g=solve(y,m);
    V d(m+1),u(m+1),w(m+1);D I=0;for(int i=0;i<m;i++)I+=(sq(g.f[i])+g.f[i]*g.f[i+1]+sq(g.f[i+1]))/(3*m);                                       // the integral of g^2, which is also the mean of g over the sample
    // diagonal and next diagonal of the inverse of the tridiagonal Gram matrix, from the two pivot sequences
    V a(m+1,4./6/m),l(m+1),r2(m+1);a[0]=a[m]=2./6/m;D e=1./6/m;l[0]=a[0];for(int i=1;i<=m;i++)l[i]=a[i]-e*e/l[i-1];r2[m]=a[m];for(int i=m-1;i>=0;i--)r2[i]=a[i]-e*e/r2[i+1];for(int i=0;i<=m;i++)d[i]=1/(l[i]+r2[i]-a[i]);for(int i=0;i<m;i++)u[i]=-d[i]*e/r2[i+1];
    D q=0;for(D v:y){int i=min(m-1,(int)(v*m));D z=v*m-i;q+=sq(1-z)*d[i]+2*z*(1-z)*u[i]+z*z*d[i+1];}
    D cv=I-2*(n*I-q/n)/(n-1);if(cv<best)best=cv,r=g;}return r;}
Pilot spline_pilot(const S&s,const Spline&g){int m=max(16384,g.m*64);V q(m);D p=0;for(int i=0;i<m;i++){D c=g.F((i+1.)/m);q[i]=(c-p)*m;p=c;}return candidates(s,q);}
// Gaussian kernel, reflected at 0 on [0,inf), bandwidths sd*2^-j, j=-1..12, with sd=IQR/1.349, by leave-one-out cross-validation. The sample is rounded to cells of b/H, with H=64 up to n=2000 and 16 after that. Cuts lie between cells, from 2*10^5 observations on only at every fourth
Pilot kernel_pilot(const S&s){D n=s.n;auto quant=[&](D p){D t=p*(n-1);long i=t;return s.x[i]+(t-i)*(s.x[min(s.n-1,i+1)]-s.x[i]);};D sd=(quant(.75)-quant(.25))/1.349;if(sd<=0)sd=s.w/4;const int H=s.n<=2000?64:16,st=s.n<200000?1:4;bool half=s.dom==1;
  auto cells=[&](D b,V&u,V&c){u.clear();c.clear();D d=b/H;for(long i=0;i<s.n;i++){D k=floor(s.x[i]/d);if(u.empty()||k>u.back())u.push_back(k),c.push_back(0);c.back()++;}};
  D best=BIG,bb=sd;V u,c,k1(8*H+2),k2(8*H+2);for(int i=0;i<8*H+2;i++){D z=(D)i/H;k1[i]=exp(-z*z/2)/sqrt(2*M_PI);k2[i]=exp(-z*z/4)/sqrt(4*M_PI);}
  for(int j=-1;j<=12;j++){D b=sd*pow(2.,-j);cells(b,u,c);int m=u.size(),R=8*H;D A=0,B=0;
    for(int i=0;i<m;i++){D a1=0,a2=0;for(int l=i+1;l<m&&u[l]-u[i]<=R;l++){int t=u[l]-u[i];a1+=c[l]*k1[t];a2+=c[l]*k2[t];}A+=2*c[i]*a1+c[i]*(c[i]-1)*k1[0];B+=2*c[i]*a2+c[i]*c[i]*k2[0];}
    if(half)for(int i=0;i<m&&2*u[i]+1<=R;i++)for(int l=i;l<m&&u[l]+u[i]+1<=R;l++){int t=u[l]+u[i]+1;D f=l>i?2*c[i]*c[l]:c[i]*c[i],g=l>i?f:c[i]*(c[i]-1);A+=g*k1[t];B+=f*k2[t];}
    D cv=(B/n-2*A/(n-1))/n/b;if(cv<best)best=cv,bb=b;}
  cells(bb,u,c);int m=u.size();V ph(12*H+2);const int R=6*H;for(int i=0;i<=2*R+1;i++)ph[i]=Phi((i-R-.5)/H);                                     // ph[i]: mass below the point that is i-R-1/2 cells above an observation
  V L;D last=-BIG;for(int i=0;i<m;i++){if(fabs(u[i])>1e15){D z=fabs(u[i])*1e-12;if(u[i]-z>last)L.push_back(u[i]-z);if(u[i]+z>last)L.push_back(last=u[i]+z);continue;}D l=st*floor((u[i]-R)/st),r=st*ceil((u[i]+R+1)/st);if(half)l=max(l,0.);if(l>last)L.push_back(l);else l=last;for(D t=l+st;t<=r;t+=st)L.push_back(t);last=max(last,r);}
  int M=L.size();V q(M);int i0=0;D low=0;for(int j=0;j<M;j++){while(i0<m&&L[j]-u[i0]>R)low+=c[i0++];D a=low;for(int i=i0;i<m&&L[j]-u[i]>=-R;i++)a+=c[i]*ph[(int)(L[j]-u[i])+R];if(half)for(int i=0;i<m&&L[j]+u[i]+1<=R;i++)a+=c[i]*(ph[(int)(L[j]+u[i])+1+R]-1);q[j]=a/n;}
  D d=bb/H;V f(M,0);D TV=0,p=0;for(int j=1;j<M;j++){f[j]=(q[j]-q[j-1])/(L[j]-L[j-1]);TV+=fabs(f[j]-p);p=f[j];}TV+=p;const int K=4096;vector<char>use(M,0);use[0]=use[M-1]=1;D v=0,nx=TV/K,mx=1./K;p=0;
  for(int j=1;j<M;j++){v+=fabs(f[j]-p);p=f[j];if(v>=nx){use[j-1]=1;nx=(floor(v*K/TV)+1)*TV/K;}if(q[j]>=mx){use[j]=1;mx=(floor(q[j]*K)+1)/K;}}
  Pilot o;o.l=!half;o.r=1;for(int j=0;j<M;j++)if(use[j]){D t=L[j]*d;if(o.t.size()&&t<=o.t.back())continue;o.t.push_back(t);o.Q.push_back(q[j]);o.e.push_back((D)(lower_bound(s.x,s.x+s.n,t)-s.x)/n);}return o;}
Pilot smooth_pilot(const S&s){return s.dom==0?spline_pilot(s,cvspline(s.y)):kernel_pilot(s);}
void pilot_hist(const S&s,Pilot p,Out&o,bool scaled){V t=closest_cuts(p);if(scaled)s.hist(t,o);else shares(s,t,o);}

// ------------------------------------------------------------------------------------------------ least width
// cuts on multiples of w/16, where 1/w is a multiple of 1/16. Likelihood with a price per bin in units of 2 log-likelihood
void least_width(const S&s,Out&o,D c,D price){D n=s.n;int G=max(1.,floor(16/(c*pow(n,-1./3))+1e-9)),W=min(16,G);V N(G+1),A(G+1,-BIG),lw(G+1),t(G+1);Vi P(G+1,0);for(int i=0;i<=G;i++)t[i]=(D)i/G,N[i]=i==G?n:s.below(t[i]),lw[i]=log(n*max(i,1)/G);A[0]=0;V v(G+1),L(G+1);
  for(int j=W;j<=G;j++){D Nj=N[j];for(int i=0;i<=j-W;i++){D m=Nj-N[i];v[i]=A[i]+m*(ln(max(m,.5))-lw[j-i]);}D b=-BIG;int k=0;for(int i=0;i<=j-W;i++)b=max(b,v[i]);while(v[k]<b)k++;A[j]=b-price/2;P[j]=k;}
  V r;for(int j=G;j>0;j=P[j])r.push_back(t[j]);r.push_back(0);reverse(r.begin(),r.end());s.hist(r,o);}
// the same width, least squares, and for each number of bins the best fit. The pilot chooses the number
void least_width_pilot(const S&s,Out&o,D c){D n=s.n;int G=max(1.,floor(16/(c*pow(n,-1./3))+1e-9)),W=min(16,G),K=G/W;vector<float>A(G+1,-1e30f),B(G+1),N(G+1),iw(G+1);V t(G+1);for(int i=0;i<=G;i++)t[i]=(D)i/G,N[i]=i==G?1:s.below(t[i])/n,iw[G-i]=(float)G/max(i,1);
  Pilot p=smooth_pilot(s);V Q(G+1);for(int i=0;i<=G;i++){D x=s.dom==0?t[i]:s.at(t[i]);int k=upper_bound(p.t.begin(),p.t.end(),x)-p.t.begin();Q[i]=k==0?0:k==(int)p.t.size()?p.Q.back():p.Q[k-1]+(x-p.t[k-1])/(p.t[k]-p.t[k-1])*(p.Q[k]-p.Q[k-1]);}
  vector<vector<short>>P(K+1,vector<short>(G+1,0));A[0]=0;D best=BIG;V rb;vector<float>v(G+1);for(int k=1;k<=K;k++){fill(B.begin(),B.end(),-1e30f);for(int j=k*W;j<=G;j++){if(j<G&&G-j<W)continue;int lo=(k-1)*W,hi=j-W;float Nj=N[j],m=-1e30f;const float*a=&A[0],*M=&N[0],*q=&iw[G-j];float*r=&v[0];for(int i=lo;i<=hi;i++){float d=Nj-M[i];r[i]=a[i]+d*d*q[i];}for(int i=lo;i<=hi;i++)m=max(m,r[i]);int i=lo;while(r[i]<m)i++;B[j]=m;P[k][j]=i;}swap(A,B);
    V r;int j=G;D sc=0;for(int d=k;d>0;d--){int i=P[d][j];D a=(D)N[j]-N[i];sc+=a*(a-2*(Q[j]-Q[i]))*G/(j-i);r.push_back(t[j]);j=i;}r.push_back(0);if(j==0&&sc<best)best=sc,rb=r;}
  reverse(rb.begin(),rb.end());s.hist(rb,o);}

// ------------------------------------------------------------------------------------------------ strings
// The taut string in the tube around the empirical distribution function, fixed at both ends. Bins at its knots, with the shares of the sample. An observation at a knot belongs to the side where the string is steeper
void string_hist(const S&s,Out&o,D ce){D n=s.n,eps=ce/sqrt(n);V t={s.a},up={0},lo={0},U={0},L={0};for(size_t i=0;i<s.z.size();i++)if(s.z[i]>s.a&&s.z[i]<s.b){t.push_back(s.z[i]);U.push_back(s.c[i]/n);L.push_back(s.c[i+1]/n);up.push_back(U.back()+eps);lo.push_back(L.back()-eps);}t.push_back(s.b);up.push_back(1);lo.push_back(1);U.push_back(1);L.push_back(1);
  int m=t.size(),k=0;D y=0,sh=0;o.e={s.a};while(k<m-1){D A=-BIG,B=BIG;int iA=k,iB=k,i=k,nk;D ny,ns;for(;;){i++;D d=t[i]-t[k],a=(lo[i]-y)/d,b=(up[i]-y)/d;if(a>B){nk=iB;ny=up[nk];ns=U[nk];break;}if(b<A){nk=iA;ny=lo[nk];ns=L[nk];break;}if(a>=A)A=a,iA=i;if(b<=B)B=b,iB=i;if(i==m-1){nk=i;ny=1;ns=1;break;}}
    o.bin(t[nk],(ns-sh)/(t[nk]-t[k]));k=nk;y=ny;sh=ns;}}
// pmden of Davies and Kovac (program ftnonpar 0.1-88), with its defaults. The sample gets the known ends of the domain as two more points
#include "pmden.hpp"
int pmden_hist(const S&s,Out&o){V x;if(s.dom<2)x.push_back(0);x.insert(x.end(),s.x,s.x+s.n);if(s.dom==0)x.push_back(1);return pmden(x,o.e,o.h);}

// ------------------------------------------------------------------------------------------------ trees
struct Cart{struct N{D a,b;int i,j,l=-1,r=-1,up=-1;D gain=0;};vector<N>t;V z;Vi c;D n;int mo;V mid;                                                       // node: (a,b] with distinct values i..j-1. c[i]: observations before value i
  Cart(const V&z,const Vi&c,D a,D b,int mo):z(z),c(c),n(c.back()),mo(mo){int K=z.size();mid.resize(K);for(int k=1;k<K;k++)mid[k]=(z[k-1]+z[k])/2;t.push_back({a,b,0,K});V v(K+1);
    for(size_t q=0;q<t.size();q++){N x=t[q];int A=c[x.i],B=c[x.j];if(B-A<2*mo)continue;int lo=lower_bound(c.begin()+x.i,c.begin()+x.j,A+mo)-c.begin(),hi=upper_bound(c.begin()+x.i,c.begin()+x.j+1,B-mo)-c.begin()-1;lo=max(lo,x.i+1);hi=min(hi,x.j-1);if(lo>hi)continue;
      const D*m=&mid[0];const int*C=&c[0];D*r=&v[0];D xa=x.a,xb=x.b;for(int k=lo;k<=hi;k++){D p=C[k]-A,s=B-C[k];r[k]=p*p/(m[k]-xa)+s*s/(xb-m[k]);}D best=-BIG;for(int k=lo;k<=hi;k++)best=max(best,r[k]);int k=lo;while(r[k]<best)k++;
      D g=(best-sq(B-A)/(x.b-x.a))/n/n;if(!(g>0))continue;int L=t.size();t.push_back({x.a,mid[k],x.i,k});t.push_back({mid[k],x.b,k,x.j});t[L].up=t[L+1].up=q;t[q].l=L;t[q].r=L+1;t[q].gain=g;}}
  // weakest links: the price at which each cut goes, in the order in which they go. The tree for the price least comes first, in one pass
  void links(vector<pair<D,int>>&o,D least){int m=t.size();V G(m,0);Vi K(m,0);vector<char>gone(m,0);for(int q=m-1;q>=0;q--)if(t[q].l>=0){D g=t[q].gain+G[t[q].l]+G[t[q].r];int k=1+K[t[q].l]+K[t[q].r];if(g>least*k)G[q]=g,K[q]=k;}
    for(int q=0;q<m;q++){int u=t[q].up;if(u>=0&&(gone[u]||!K[u]))gone[q]=1,K[q]=0;else if(t[q].l>=0&&!K[q])o.push_back({least,q});}typedef pair<D,int>E;priority_queue<E,vector<E>,greater<E>>h;for(int q=0;q<m;q++)if(K[q])h.push({G[q]/K[q],q});D last=least;
    // a cut that goes raises the price of all cuts above it, so an old price is a lower bound and can wait until it is on top
    while(h.size()){auto[g,q]=h.top();h.pop();if(!K[q])continue;D now=G[q]/K[q];if(now>g*(1+1e-14)){h.push({now,q});continue;}last=max(last,now);o.push_back({last,q});D dG=G[q];int dK=K[q];Vi st={t[q].l,t[q].r};K[q]=0;G[q]=0;while(st.size()){int u=st.back();st.pop_back();if(K[u]){K[u]=0;st.push_back(t[u].l);st.push_back(t[u].r);}}for(int u=t[q].up;u>=0;u=t[u].up)G[u]-=dG,K[u]-=dK;}}
};
// Grown with at least 5 observations per leaf, cost-complexity pruning with the price by ten-fold cross-validation. Prices below 1/(2n(b-a)) are not tried. stop: growth stops at the first cut that gains less than the price
struct Priced{Cart T;vector<pair<D,int>>L;D price;};
Priced price_by_cv(const S&s){D n=s.n,least=.5/n/s.w;Priced Z{Cart(s.z,s.c,s.a,s.b,5),{},0};Z.T.links(Z.L,least);V al={least};for(auto&p:Z.L)if(p.first>al.back())al.push_back(p.first);int A=al.size();V at(A);for(int k=0;k<A;k++)at[k]=k==A-1?2*al[k]:sqrt(al[k]*al[k+1]);
  Vi fold(s.n);for(long i=0;i<s.n;i++)fold[i]=i%10;mt19937_64 g(20270102);for(long i=s.n-1;i>0;i--)swap(fold[i],fold[g()%(i+1)]);V cv(A,0);
  for(int f=0;f<10;f++){V x,h;for(long i=0;i<s.n;i++)(fold[i]==f?h:x).push_back(s.x[i]);V z;Vi c={0};for(size_t i=0;i<x.size();i++)if(i+1==x.size()||x[i+1]>x[i])z.push_back(x[i]),c.push_back(i+1);Cart U(z,c,s.a,s.b,5);int m=U.t.size();D N=x.size(),H=h.size();
    V r(m);auto cnt=[&](D v){return upper_bound(h.begin(),h.end(),v)-h.begin();};for(int q=0;q<m;q++){auto&u=U.t[q];D w=u.b-u.a,p=(c[u.j]-c[u.i])/N,k=((u.b>=s.b?(long)h.size():cnt(u.b))-(u.a<=s.a?0:cnt(u.a)))/H;r[q]=p*(p-2*k)/w;}
    vector<pair<D,int>>M;U.links(M,least);V sub(r);for(int q=m-1;q>=0;q--)if(U.t[q].l>=0)sub[q]=sub[U.t[q].l]+sub[U.t[q].r];vector<pair<D,int>>first;size_t i=0;for(auto&e:M)if(e.first<=least)sub[e.second]=r[e.second];for(int q=m-1;q>=0;q--)if(U.t[q].l>=0&&sub[q]!=r[q])sub[q]=sub[U.t[q].l]+sub[U.t[q].r];while(i<M.size()&&M[i].first<=least)i++;
    D now=sub[0];for(int k=0;k<A;k++){while(i<M.size()&&M[i].first<=at[k]){int q=M[i++].second;D d=r[q]-sub[q];now+=d;for(int u=q;u>=0;u=U.t[u].up)sub[u]+=d;}cv[k]+=now*H/n;}}
  D lowest=*min_element(cv.begin(),cv.end());int kb=0;for(int k=0;k<A;k++)if(cv[k]<=lowest+1e-11*fabs(lowest))kb=k;Z.price=at[kb];return Z;}
void cart(const S&s,bool stop,Out&o){static unique_ptr<Priced>Z;static V key;V k(s.x,s.x+min(s.n,200L));k.push_back(s.n);k.push_back(s.dom);k.push_back(s.x[s.n-1]);if(!Z||k!=key)Z.reset(new Priced(price_by_cv(s))),key=k;                                                                     // rule 15 uses what rule 14 found for the same sample
  auto&T=Z->T;vector<char>leaf(T.t.size(),0);for(auto&p:Z->L)if(p.first<=Z->price)leaf[p.second]=1;D n=s.n;V e={s.a};Vi cc={0};vector<int>st={0};while(st.size()){int q=st.back();st.pop_back();auto&x=T.t[q];if(x.l<0||(stop?x.gain<=Z->price:leaf[q])){e.push_back(x.b);cc.push_back(T.c[x.j]);}else st.push_back(x.r),st.push_back(x.l);}
  o.e={e[0]};for(size_t i=1;i<e.size();i++)o.bin(e[i],(cc[i]-cc[i-1])/n/(e[i]-e[i-1]));}
// only halving. A cut of an interval of length h with N observations gains (N+ - N-)^2/(n^2 h) and costs lambda N/(n^2 h). Intervals with N<K log n or h<n^-2 stay whole
void dyadic(const S&s,Out&o,D lam,D K){D n=s.n;V cut;function<D(D,D,int,int,V&)>go=[&](D a,D h,int i,int j,V&c)->D{D N=j-i;if(N<K*log(n)||h<1/n/n)return 0;D m=a+h/2;int k=lower_bound(s.y.begin()+i,s.y.begin()+j,m)-s.y.begin();V l,r;D g=(sq(2.*k-i-j)-lam*N)/h+go(a,h/2,i,k,l)+go(m,h/2,k,j,r);if(g<=0)return 0;c=l;c.push_back(m);c.insert(c.end(),r.begin(),r.end());return g;};
  go(0,1,0,s.n,cut);V t={0};t.insert(t.end(),cut.begin(),cut.end());t.push_back(1);s.hist(t,o);}
void tree_mean(const S&s,Out&o,D al,int shifts,D th){Opt p;p.al=al;p.S=shifts;p.theta0=th;V q=firstEstimate(s.y,p);pilot_hist(s,candidates(s,q),o,1);}

// ------------------------------------------------------------------------------------------------ averaged shifted histogram
// mean of 32 histograms with K/32 bins per unit. On [0,1] the end bins are cut off at 0 and 1, as in forest/sim/learn.py. On the other domains a bin reaches past the sample, but not below 0 on [0,inf). Numbers of bins 2^(j/4) up to n/log n, by leave-one-out cross-validation
void ash(const S&s,Out&o){const int T=32;D n=s.n,most=n/log(n),best=BIG;V he,ee;for(int j=0;pow(2.,j/4.)<=most||j==0;j++){int K=rint(T*pow(2.,j/4.));
    // cells between the points (i+1/2)/K. If the domain is open to the right (and left) there are T more cells there
    V x;int left=s.dom==2?T:0;for(int i=-left;i<0;i++)x.push_back((i+.5)/K);if(s.dom<2)x.push_back(0);for(int i=0;i<K;i++)x.push_back((i+.5)/K);if(s.dom==0)x.push_back(1);else for(int i=0;i<T;i++)x.push_back((K+i+.5)/K);
    int M=x.size();Vi R(M);for(int i=0;i<M;i++)R[i]=s.below(x[i]);R[M-1]=s.n;V P(M-1+T+1,0);D sc=0;int B=M-2+T;                       // bin i is from point max(i+1-T,0) to min(i+1,M-1)
    for(int i=0;i<B;i++){int l=max(i+1-T,0),r=min(i+1,M-1);D c=R[r]-R[l],h=c/n/(x[r]-x[l]);P[i+1]=P[i]+h;sc+=(c-1)*h;}V h(M-1);D nn=0;for(int i=0;i<M-1;i++){h[i]=(P[i+T]-P[i])/T;nn+=h[i]*h[i]*(x[i+1]-x[i]);}D v=nn-2*sc/(n-1)/T;if(v<best)best=v,he=h,ee=x;}
  o.e.resize(ee.size());for(size_t i=0;i<ee.size();i++)o.e[i]=s.dom==0?ee[i]:s.a+ee[i]*s.w;o.h=he;for(D&v:o.h)v/=s.w;}

// ------------------------------------------------------------------------------------------------ the two references, which know f
struct Table{const D*t,*F,*A;int m;};                                                                       // A: natural lengths to the left of t. No bin of the best partition is tried that is longer than 20 of them
void best_partition(const S&s,const Table&T,Out&o){Pilot p;p.t.assign(T.t,T.t+T.m);p.Q.assign(T.F,T.F+T.m);p.l=s.dom==2;p.r=s.dom>0;p.e.resize(T.m);for(int i=0;i<T.m;i++)p.e[i]=(D)(lower_bound(s.x,s.x+s.n,p.t[i])-s.x)/s.n;if(s.dom==0)p.e.back()=1;p.from.resize(T.m);for(int i=0,f=0;i<T.m;i++){while(T.A[i]-T.A[f]>20)f++;p.from[i]=f;}shares(s,closest_cuts(p),o);}
void best_equal(const S&s,const Table&T,Out&o){D best=BIG;int kb=1;eachk(s,menu(s.n),[&](int k,const Vi&N){D v=0,p=0;if(s.dom==2){int i=upper_bound(T.t,T.t+T.m,s.a)-T.t;i=min(max(i,1),T.m-1);p=T.F[i-1]+(s.a-T.t[i-1])/(T.t[i]-T.t[i-1])*(T.F[i]-T.F[i-1]);}int i=1;
    for(int j=0;j<k;j++){D x=s.at((j+1.)/k);if(k<64)i=max(1,(int)(upper_bound(T.t+i-1,T.t+T.m,x)-T.t));else while(i<T.m-1&&T.t[i]<=x)i++;i=min(i,T.m-1);D u=(x-T.t[i-1])/(T.t[i]-T.t[i-1]),q=T.F[i-1]+min(1.,max(0.,u))*(T.F[i]-T.F[i-1]),a=(D)N[j]/s.n;v+=a*(a-2*(q-p));p=q;}v*=k;if(v<best)best=v,kb=k;});s.equal(kb,o);}

// Rules 1 to 19 of the README, 101: best partition, 102: best equal bins. x sorted. dom 0: [0,1], 1: [0,inf), 2: R. par: the constants of the rule. Returns the number of bins, or -1
extern "C" int run(int rule,const D*x,long n,int dom,const D*par,const D*t,const D*F,const D*A,int m,D*edges,D*heights,int cap){S s(x,n,dom);Out o;if(!(s.w>0))return -1;int bad=0;Table T{t,F,A,m};
  switch(rule){case 1:bad=freedman(s,o);break;case 2:case 3:case 4:penal(s,rule,o);break;case 5:splinecount(s,o);break;case 6:rmg(s,0,o);break;case 7:rmg(s,1,o);break;case 8:blocks(s,o,.05);break;case 9:random_irregular(s,o,5);break;case 10:least_width(s,o,par[0],par[1]);break;case 11:least_width_pilot(s,o,par[0]);break;
    case 12:string_hist(s,o,par[0]);break;case 13:bad=pmden_hist(s,o);break;case 14:cart(s,0,o);break;case 15:cart(s,1,o);break;case 16:dyadic(s,o,par[0],par[1]);break;case 17:pilot_hist(s,smooth_pilot(s),o,dom==0);break;case 18:tree_mean(s,o,par[0],(int)par[1],par[2]);break;case 19:ash(s,o);break;
    case 101:best_partition(s,T,o);break;case 102:best_equal(s,T,o);break;default:return -1;}
  int k=o.h.size();if(bad||k<1||k+1>cap||(int)o.e.size()!=k+1)return -1;copy(o.e.begin(),o.e.end(),edges);copy(o.h.begin(),o.h.end(),heights);return k;}
