// By an AI agent, for practical-first-estimate.md. ./study n samples seed density mode [first]: samples number first, first+1, ... of this seed (default 0)
// density: slope bump box normal jumps wave uniform. mode "trees": the rule and its variants. "numerics": 4 and 64 shifts, no shortcut. "others": best partition, kernel rule, RMG, dyadic histogram. The samples are the same for both.
// Prints for each sample n, density, rule, number of the sample, loss of the histogram, loss of the first estimate, bins. merge.py makes the means. Losses over n^(-2/3) int (f|f'|)^(2/3), for the uniform density times n.
#include "pilot.hpp"
const D PI=acos(-1.);string den;
struct Den{D s=0,a=.5,b=1,c=0,l=0,r=0,g=0,mu=0,sg=1,G0=0;D f(D x)const{D z=(x-mu)/sg;return a+b*x+(s?s*sin(3*PI*x):0)+(x>=l&&x<r?c:0)+(g?g*exp(-z*z/2)/sg/sqrt(2*PI):0);}
 D ph(D x)const{return .5*erfc((mu-x)/sg/sqrt(2.));}D F(D x)const{return a*x+b*x*x/2+(s?s*(1-cos(3*PI*x))/(3*PI):0)+c*min(r-l,max(0.,x-l))+(g?g*(ph(x)-G0):0);}}f;
D FF,unit;long n;
void setup(){if(den=="bump")f={0,.475,.95,0,0,0,.05,.4,.005};if(den=="box")f={0,.49,.98,4,.3717,.3767};if(den=="normal")f={0,0,0,0,0,0,1,.5,.15};if(den=="jumps"){D z=1.25+.9*.33;f={0,1/z,.5/z,.9/z,.31,.64};}if(den=="wave"){D z=1+.5*2/(3*PI)+.8*.38;f={.5/z,1/z,0,.8/z,.23,.61};}if(den=="uniform")f={0,1,0};
 f.G0=f.g?f.ph(0):0;if(f.g&&!f.a)f.g=1/(f.ph(1)-f.ph(0));int m=1<<22;D I=0;FF=0;vector<D>br={0,f.l,f.r,1};sort(br.begin(),br.end());for(int s=0;s<3;s++)for(int i=0;i<m/4;i++){D w=(br[s+1]-br[s])/(m/4),x=br[s]+(i+.5)*w,v=f.f(x);FF+=w*v*v;D z=(x-f.mu)/f.sg,d=f.b+f.s*3*PI*cos(3*PI*x)-(f.g?f.g*exp(-z*z/2)/f.sg/sqrt(2*PI)*z/f.sg:0);I+=w*pow(v*fabs(d),2./3);}
 unit=den=="uniform"?1./n:I*pow(n,-2./3);}
D draw(mt19937_64&g){uniform_real_distribution<D>U;if(f.s){while(1){D x=U(g);if(U(g)*2.4<f.f(x))return x;}}normal_distribution<D>Z;while(1){D u=U(g);if(f.g&&u<(f.a?f.g:1)){D x=f.mu+f.sg*Z(g);if(x>=0&&x<1)return x;continue;}D pc=f.c*(f.r-f.l),v=U(g),t=f.a+f.b/2+pc;if(v*t<pc)return f.l+(f.r-f.l)*U(g);D w=U(g);return f.b?(-f.a+sqrt(f.a*f.a+2*f.b*w*(f.a+f.b/2)))/f.b:w;}}
vector<D>y;int upto(D t){return t>=1?y.size():t<=0?0:lower_bound(y.begin(),y.end(),t)-y.begin();}
D loss(const vector<D>&t){D s=FF;int a=0;for(size_t i=1;i<t.size();i++){int b=upto(t[i]);D w=t[i]-t[i-1],h=(D)(b-a)/n/w;a=b;s+=h*h*w-2*h*(f.F(t[i])-f.F(t[i-1]));}return s;}
template<class G>vector<D> dp(const vector<D>&t,G c){int m=t.size();vector<D>V(m,1e18);vector<int>P(m);V[0]=0;for(int j=1;j<m;j++){D b=1e18;int p=0;for(int i=0;i<j;i++){D v=V[i]+c(i,j);if(v<b)b=v,p=i;}V[j]=b;P[j]=p;}vector<D>r;for(int j=m-1;j>0;j=P[j])r.push_back(t[j]);r.push_back(0);reverse(r.begin(),r.end());return r;}
// closest histogram to a step function q on m cells. Cuts: multiples of 1/K, and K points that share the variation of q equally
vector<D> closest(const vector<D>&q,int K=4096){int m=q.size();vector<D>t;K=min(K,m);int st=m/K;D V=0;for(int i=1;i<m;i++)V+=fabs(q[i]-q[i-1]);vector<D>Q;D c=0,v=0,nx=V/K;vector<char>use(m+1,0);for(int i=0;i<=m;i+=st)use[i]=1;for(int i=1;i<m;i++){v+=fabs(q[i]-q[i-1]);if(v>=nx&&V>0){use[i]=1;while(nx<=v)nx+=V/K;}}
 for(int i=0;i<=m;i++){if(use[i])t.push_back((D)i/m),Q.push_back(c);if(i<m)c+=q[i]/m;}int M=t.size();vector<D>e(M);for(int i=0;i<M;i++)e[i]=(D)upto(t[i])/n;
 return dp(t,[&](int i,int j){D a=e[j]-e[i];return a*(a-2*(Q[j]-Q[i]))/(t[j]-t[i]);});}
vector<D> oracle(int K=4096){vector<D>t;for(int i=0;i<=K;i++)t.push_back((D)i/K);if(f.c)t.push_back(f.l),t.push_back(f.r);if(f.g&&f.a)for(int i=-2000;i<=2000;i++)t.push_back(f.mu+4*f.sg*i/2000.);sort(t.begin(),t.end());t.erase(unique(t.begin(),t.end()),t.end());int M=t.size();vector<D>e(M),Q(M);for(int i=0;i<M;i++)e[i]=(D)upto(t[i])/n,Q[i]=f.F(t[i]);return dp(t,[&](int i,int j){D a=e[j]-e[i];return a*(a-2*(Q[j]-Q[i]))/(t[j]-t[i]);});}
D qloss(const vector<D>&q){int m=q.size();D s=FF;for(int i=0;i<m;i++)s+=q[i]*q[i]/m-2*q[i]*(f.F((i+1.)/m)-f.F((D)i/m));return s;}
vector<D> kernel(){int K=4600;vector<D>a(2*K+1,0);int G=1<<16;vector<D>cn(G,0);for(D x:y)cn[min(G-1,(int)(x*G))]++;const int B=512;for(int s=0;s<G;s+=B){D q[B],c0[B],c1[B];for(int i=0;i<B;i++)q[i]=cos(PI*(s+i+.5)/G),c0[i]=cn[s+i],c1[i]=cn[s+i]*q[i];for(int k=1;k<=2*K;k++){D z=0;for(int i=0;i<B;i++){z+=c1[i];D c2=2*q[i]*c1[i]-c0[i];c0[i]=c1[i];c1[i]=c2;}a[k]+=z;}}for(auto&t:a)t/=n;
 D bb=1,best=1e18;for(D b=1;b>=max(1./2048,1./n);b/=2){D s=0,u=0,dg=1;for(int k=1;k<=K;k++){D z=PI*k*b,e=exp(-z*z/2);if(e<1e-14)break;s+=2*a[k]*a[k]*e*e;u+=2*a[k]*a[k]*e;dg+=e*(1+a[2*k]);}D q=1+s-2*((D)n*(1+u)-dg)/(n-1);if(q<best)best=q,bb=b;}
 int m=16384;vector<D>q(m,1),x0(m,1),x1(m),cs(m);for(int i=0;i<m;i++)x1[i]=cs[i]=cos(PI*(i+.5)/m);for(int k=1;k<=K;k++){D z=PI*k*bb,e=2*a[k]*exp(-z*z/2);if(z*z/2>32)break;for(int i=0;i<m;i++){q[i]+=e*x1[i];D x2=2*cs[i]*x1[i]-x0[i];x0[i]=x1[i];x1[i]=x2;}}return q;}
// search of the R package "histogram": greedy to 100 bins, then the best sub-partition; penalties of RMG and of Birge and Rozenholc
D br(int d){return d-1+pow(log((D)d),2.5);}
void rmg(vector<D>&irr,vector<D>&com){int K=n;vector<D>c(K+1);c[0]=0;for(int i=0;i<K-1;i++)c[i+1]=y[i];c[K]=1;auto g=[&](int i,int j)->D{D m=j-i;return m*log(m/(n*(c[j]-c[i])));};vector<int>b={0,K};vector<D>inc(K+1,-1e18);auto up=[&](int i,int j){D z=g(i,j);for(int k=i+1;k<j;k++)inc[k]=g(i,k)+g(k,j)-z;};up(0,K);
 while((int)b.size()<min(100,K)+1){int m=max_element(inc.begin(),inc.end())-inc.begin();if(inc[m]<=0)break;auto it=lower_bound(b.begin(),b.end(),m);int j=*it,i=*(it-1);b.insert(it,m);inc[m]=-1e18;up(i,m);up(m,j);}
 int G=b.size()-1;vector<vector<D>>V(G+1,vector<D>(G+1,-1e18));vector<vector<int>>P(G+1,vector<int>(G+1,-1));V[0][0]=0;for(int d=1;d<=G;d++)for(int j=d;j<=G;j++)for(int i=d-1;i<j;i++)if(c[b[j]]-c[b[i]]>=1./n&&V[d-1][i]>-1e17){D v=V[d-1][i]+g(b[i],b[j]);if(v>V[d][j])V[d][j]=v,P[d][j]=i;}
 auto pen=[&](int d){return lgamma((D)n)-lgamma((D)d)-lgamma((D)n-d+1)+br(d);};int bd=1;for(int d=1;d<=G;d++)if(V[d][G]-pen(d)>V[bd][G]-pen(bd))bd=d;D pv=V[bd][G]-pen(bd);irr.clear();for(int d=bd,j=G;d>=0;d--){irr.push_back(j==G?1:j?nextafter(c[b[j]],2.):0);if(d)j=P[d][j];}reverse(irr.begin(),irr.end());
 D bb=-1e18;vector<D>eq;for(int m=1;m<=min(1500.,n/log(n));m++){vector<int>h(m,0);if(n<=100000)for(D x:y)h[min(m-1,(int)(x*m))]++;else{int p=0;for(int i=0;i<m;i++){int r=upto((i+1.)/m);h[i]=r-p;p=r;}}D l=0;for(int k:h)if(k)l+=k*log((D)k*m/n);if(l-br(m)>bb){bb=l-br(m);eq.assign(m+1,0);for(int i=0;i<=m;i++)eq[i]=(D)i/m;}}com=bb>=pv?eq:irr;}
int main(int a,char**v){n=atol(v[1]);int R=atoi(v[2]);mt19937_64 g(atoi(v[3]));den=v[4];string mode=v[5];int first=a>6?atoi(v[6]):0,r;setup();auto add=[&](string s,D l,D q,D b){printf("%ld,%s,\"%s\",%d,%.5f,%.5f,%.0f\n",n,den.c_str(),s.c_str(),r,l/unit,q/unit,b);};
 for(r=0;r<first+R;r++){y.resize(n);for(D&x:y)x=draw(g);sort(y.begin(),y.end());g.discard((long)ceil(n/19.)); // an older version drew extra points here. The jump keeps its samples
  if(r<first)continue;
  auto both=[&](string s,const vector<D>&q){auto t=closest(q);add(s,loss(t),qloss(q),t.size()-1);};
  if(mode=="trees"){Opt o;int z;both("trees",firstEstimate(y,o,&z));add("cells above the cap",z*unit,0,0);
   o.theta0=.05;both("trees, theta0=0.05",firstEstimate(y,o));o.theta0=0;both("trees, theta0=0",firstEstimate(y,o));o.theta0=.01;
   o.weights=0;both("best tree",firstEstimate(y,o));o.weights=1;o.al=1;both("trees, alpha=1",firstEstimate(y,o));}
  else if(mode=="numerics"){Opt o;o.S=4;both("trees, 4 shifts",firstEstimate(y,o));o.S=64;both("trees, 64 shifts",firstEstimate(y,o));o.S=16;if(n<=10000)o.exact=1,both("trees, no shortcut",firstEstimate(y,o));}
  else{auto t=oracle(n<100000?4096:16384);add("best partition",loss(t),NAN,t.size()-1);both("kernel",kernel());vector<D>i,c;rmg(i,c);add("RMG irregular",loss(i),NAN,i.size()-1);add("RMG combined",loss(c),NAN,c.size()-1);
   Opt d;d.S=1;d.line=0;d.bayes=0;d.weights=0;d.theta0=0;d.al=1;auto q=firstEstimate(y,d);vector<D>e={0};for(size_t i=1;i<q.size();i++)if(fabs(q[i]-q[i-1])>1e-7*(q[i]+q[i-1]))e.push_back((D)i/q.size());e.push_back(1);add("dyadic histogram, price 6",loss(e),NAN,e.size()-1);}}}
