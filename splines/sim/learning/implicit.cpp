// Rules that use the order-s derivative only, one number per block. Separate pieces of order s = 1, 2. Blocks are m equal parts of [0,1], and every block end is a cut.
// On a block let Q be the projection on polynomials of degree s. Fitting to a number t means: the pieces closest to t x^s/s!, where lower terms do not matter.
//  true-m     t = the order-s derivative of Qf            (f known: shows what the blocks cost)
//  explicit-m t = the order-s derivative of Q(sample)     (a pilot by blocks)
//  own-m-e    no pilot: minimize |g|^2-(1+e/100)|Qg|^2 over the fits g. The minimum is found by fitting to 61 values of t, and then iterating t <- (1+e/100)(Qg)^(s).
// Usage: ./implicit s density n G samples seed. G must be a multiple of 240. Same samples as learn.cpp for the same seed. Oracle: best pieces on the grid, f known.
#define main learn_main
#include "learn.cpp"
#undef main
int main(int c,char**v){s=atoi(v[1]);int k=atoi(v[2]);long n=atol(v[3]);G=atoi(v[4]);int R=atoi(v[5]);mt19937_64 r(atoi(v[6])+1000*k);
 auto Nm=[](double x,double m,double d){return exp(-(x-m)*(x-m)/(2*d*d))/d/sqrt(2*M_PI);};
 function<double(double)>f0=[&](double x){return k==0?140*pow(x*(1-x),3):k==1?.7*Nm(x,.3,.1)+.3*Nm(x,.75,.03):k==2?exp(-4*fabs(x-.5)):(x<.4?1.8:.6)*(1+.5*sin(6*x));};
 double z=1,top=0;{double a=0;for(int i=0;i<10000;i++)for(int j=0;j<q;j++){double y=f0((i+gx[j])/1e4);a+=gw[j]/1e4*y;top=max(top,y);}z=1/a;top*=1.01*z;}
 auto f=[&](double x){return z*f0(x);};T F=prim(f);uniform_real_distribution<double>U(0,1);
 for(int rep=0;rep<R;rep++){V N0(G+1,0),N1(G+1,0);
  for(long i=0;i<n;){double x=U(r);if(U(r)*top>=f(x))continue;int g=min(G-1,(int)(x*G));N0[g+1]+=1.L/n;N1[g+1]+=(D)x/n;i++;}for(int i=0;i<G;i++){N0[i+1]+=N0[i];N1[i+1]+=N1[i];}
  auto say=[&](string w,const vector<int>&p){double L=0;for(size_t i=1;i<p.size();i++)L+=dist(F,N0,N1,p[i-1],p[i]);printf("%d %d %ld %s %.6e %d\n",s,k,n,w.c_str(),L,(int)p.size()-1);};
  say("oracle",dp([&](int i,int j){return dist(F,N0,N1,i,j);}));
  for(int m:{2,3,4,5,6,8,10,12,15,20,24,30}){int g=G/m;if(g<20)continue;double W=1./m,norm=pow(W,s+.5)/(s==1?sqrt(12):sqrt(720));
   const int E=3;double eta[E]={.05,.2,.5};vector<vector<int>>P(2+E,vector<int>{0});
   for(int b=0;b<m;b++){int o=b*g;double x0=(o+g/2.)/G;
    vector<Cell>e((g+1)*(g+1)),M((g+1)*(g+1));
    for(int i=0;i<g;i++)for(int j=i+1;j<=g;j++){e[i*(g+1)+j]=co(N0,N1,o+i,o+j);double h=(double)(j-i)/G,u=(2.*o+i+j)/(2*G)-x0;M[i*(g+1)+j]=s==1?Cell{sqrt(h)*u,0}:Cell{sqrt(h)*(u*u+h*h/12)/2,u*sqrt(h*h*h/12)};}
    double low=e[g].f0*M[g].f0+e[g].f1*M[g].f1;
    struct Fit{vector<int>p;double x,sq;};
    auto fit=[&](double t){vector<double>B(g+1,1e300);vector<int>p(g+1,0);B[0]=0;for(int j=1;j<=g;j++)for(int i=0;i<j;i++){auto&a=e[i*(g+1)+j];auto&d=M[i*(g+1)+j];double y=B[i]+a.f0*(a.f0-2*t*d.f0)+a.f1*(a.f1-2*t*d.f1);if(y<B[j]){B[j]=y;p[j]=i;}}
     Fit F;double in=0;F.sq=0;for(int j=g;j>0;j=p[j]){F.p.push_back(j);auto&a=e[p[j]*(g+1)+j];auto&d=M[p[j]*(g+1)+j];F.sq+=a.f0*a.f0+a.f1*a.f1;in+=a.f0*d.f0+a.f1*d.f1;}reverse(F.p.begin(),F.p.end());F.x=(in-low)/norm;return F;};
    // coefficient of the normalized Legendre polynomial of degree s: for f by the primitives on grid cells, for the sample on the grid
    auto coef=[&](const V&a0,const V&a1){double in=0;for(int i=0;i<g;i++){double w=a0[o+i+1]-a0[o+i],y=a1[o+i+1]-a1[o+i],u=(o+i+.5)/G-x0;in+=s==1?y-w*x0:(u*u/2*w+u*(y-w*(u+x0)));}Cell a=co(a0,a1,o,o+g);return (in-a.f0*M[g].f0-a.f1*M[g].f1)/norm;};
    double tf=coef(F.a0,F.a1)/norm,te=coef(N0,N1)/norm;auto add=[&](int w,const vector<int>&p){for(int j:p)P[w].push_back(o+j);};
    add(0,fit(tf).p);add(1,fit(te).p);
    double sd=sqrt((N0[o+g]-N0[o]+1./n)/(n*W))/norm,top=2*fabs(te)+4*sd;vector<Fit>A;for(int i=-30;i<=30;i++)A.push_back(fit(top*i/30));
    for(int w=0;w<E;w++){auto S=[&](const Fit&a){return a.sq-(1+eta[w])*a.x*a.x;};Fit best=A[0];for(auto&a:A)if(S(a)<S(best))best=a;
     for(int it=0;it<20;it++){Fit a=fit((1+eta[w])*best.x/norm);if(S(a)>=S(best)-1e-15)break;best=a;}add(2+w,best.p);}}
   string t=to_string(m);say("true-"+t,P[0]);say("explicit-"+t,P[1]);for(int w=0;w<E;w++)say("own-"+t+"-"+to_string((int)lround(100*eta[w])),P[2+w]);}
  fflush(stdout);}}
