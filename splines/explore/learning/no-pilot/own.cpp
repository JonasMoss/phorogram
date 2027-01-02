// The rule of ../no-pilot.md, section 1: closest to its own pieces of degree s. Separate pieces of order s = 1, 2.
// Blocks: m equal parts of [0,1]. Each block is cut in t equal parts, and the ends of these parts are always cuts.
// Minimize |g|^2-|Qg|^2 over the fits g. In a block this is the minimum over one number u of min_g |g - u phi|^2, phi the normalized Legendre polynomial of degree s.
// The minimum over u is found on a grid of 61 values, then by iterating u <- int g phi. So it is the exact minimum only up to this search.
// own-m-t: fixed m, t.   autoa: m by the criterion (s+1)m/n - U_n, t as in the theorem, K the largest power of two below a n^{1/(2s+1)}, a = 1, 4.   eps-m-e: the older rule, t=1, with |g|^2-(1+e/100)|Qg|^2.
// Usage: ./own s density n G samples seed (as in ../../../sim/learning/learn.cpp). G a power of two times 3. Output: s density n rule loss cells.
#define main learn_main
#include "../../../sim/learning/learn.cpp"
#undef main
int main(int c,char**v){s=atoi(v[1]);int k=atoi(v[2]);long n=atol(v[3]);G=atoi(v[4]);int R=atoi(v[5]);mt19937_64 r(atoi(v[6])+1000*k);
 auto Nm=[](double x,double m,double d){return exp(-(x-m)*(x-m)/(2*d*d))/d/sqrt(2*M_PI);};
 function<double(double)>f0=[&](double x){return k==0?140*pow(x*(1-x),3):k==1?.7*Nm(x,.3,.1)+.3*Nm(x,.75,.03):k==2?exp(-4*fabs(x-.5)):(x<.4?1.8:.6)*(1+.5*sin(6*x));};
 double z=1,top=0;{double a=0;for(int i=0;i<10000;i++)for(int j=0;j<q;j++){double y=f0((i+gx[j])/1e4);a+=gw[j]/1e4*y;top=max(top,y);}z=1/a;top*=1.01*z;}
 auto f=[&](double x){return z*f0(x);};T F=prim(f);uniform_real_distribution<double>U(0,1);
 auto Kof=[&](int a){int K=1;while(pow(2.*K/a,2*s+1)<=n)K*=2;return K;};int K=Kof(4);
 for(int rep=0;rep<R;rep++){V N0(G+1,0),N1(G+1,0);
  map<int,vector<array<double,4>>>A;for(int m=1;m<=K/2;m*=2)A[m].assign(m,{0,0,0,0}); // sums of phi_0..phi_s and of sum phi^2, for the criterion
  for(long i=0;i<n;){double x=U(r);if(U(r)*top>=f(x))continue;int g=min(G-1,(int)(x*G));N0[g+1]+=1.L/n;N1[g+1]+=(D)x/n;i++;
   for(auto&[m,a]:A){int b=min(m-1,(int)(x*m));double y=2*(x*m-b)-1,p[3]={1,sqrt(3)*y,sqrt(5)*(3*y*y-1)/2};for(int j=0;j<=s;j++){a[b][j]+=p[j];a[b][3]+=p[j]*p[j];}}}
  for(int i=0;i<G;i++){N0[i+1]+=N0[i];N1[i+1]+=N1[i];}
  auto say=[&](string w,const vector<int>&p){double L=0;for(size_t i=1;i<p.size();i++)L+=dist(F,N0,N1,p[i-1],p[i]);printf("%d %d %ld %s %.6e %d\n",s,k,n,w.c_str(),L,(int)p.size()-1);};
  say("oracle",dp([&](int i,int j){return dist(F,N0,N1,i,j);}));
  auto rule=[&](int m,int t,double eta){int g=G/m,sub=g/t;double W=1./m,norm=pow(W,s+.5)/(s==1?sqrt(12):sqrt(720));vector<int>out{0};
   for(int b=0;b<m;b++){int o=b*g;double x0=(o+g/2.)/G;
    vector<Cell>e((g+1)*(g+1)),M((g+1)*(g+1));
    auto fill=[&](int i,int j){e[i*(g+1)+j]=co(N0,N1,o+i,o+j);double h=(double)(j-i)/G,u=(2.*o+i+j)/(2*G)-x0;M[i*(g+1)+j]=s==1?Cell{sqrt(h)*u,0}:Cell{sqrt(h)*(u*u+h*h/12)/2,u*sqrt(h*h*h/12)};};
    fill(0,g);for(int a=0;a<g;a+=sub)for(int i=a;i<a+sub;i++)for(int j=i+1;j<=a+sub;j++)fill(i,j);
    double low=e[g].f0*M[g].f0+e[g].f1*M[g].f1;struct Fit{vector<int>p;double x,sq;};
    auto fit=[&](double u){vector<double>B(g+1,1e300);vector<int>p(g+1,0);B[0]=0;for(int j=1;j<=g;j++)for(int i=(j-1)/sub*sub;i<j;i++){auto&a=e[i*(g+1)+j];auto&d=M[i*(g+1)+j];double y=B[i]+a.f0*(a.f0-2*u*d.f0)+a.f1*(a.f1-2*u*d.f1);if(y<B[j]){B[j]=y;p[j]=i;}}
     Fit F;double in=0;F.sq=0;for(int j=g;j>0;j=p[j]){F.p.push_back(j);auto&a=e[p[j]*(g+1)+j];auto&d=M[p[j]*(g+1)+j];F.sq+=a.f0*a.f0+a.f1*a.f1;in+=a.f0*d.f0+a.f1*d.f1;}reverse(F.p.begin(),F.p.end());F.x=(in-low)/norm;return F;};
    double in=0;for(int i=0;i<g;i++){double w=N0[o+i+1]-N0[o+i],y=N1[o+i+1]-N1[o+i],u=(o+i+.5)/G-x0;in+=s==1?y-w*x0:(u*u/2*w+u*(y-w*(u+x0)));}
    double te=(in-e[g].f0*M[g].f0-e[g].f1*M[g].f1)/norm/norm,sd=sqrt((N0[o+g]-N0[o]+1./n)/(n*W))/norm,top=2*fabs(te)+4*sd;
    auto S=[&](const Fit&a){return a.sq-(1+eta)*a.x*a.x;};Fit best=fit(0);for(int i=-30;i<=30;i++){Fit a=fit(top*i/30);if(S(a)<S(best))best=a;}
    for(int it=0;it<20;it++){Fit a=fit((1+eta)*best.x/norm);if(S(a)>=S(best)-1e-15)break;best=a;}for(int j:best.p)out.push_back(o+j);}
   return out;};
  for(int m:{1,2,3,4,6,8,12,16,24,32})for(int t:{2,3,4,6})if(G%(m*t)==0&&G/(m*t)>=12)say("own-"+to_string(m)+"-"+to_string(t),rule(m,t,0));
  for(int m:{2,3,4,6,8,12,16,24,32})if(G%m==0&&G/m>=12)say("eps-"+to_string(m)+"-20",rule(m,1,.2));
  for(int a:{1,4}){int K=Kof(a);double bc=1e300;int bm=1;for(auto&[m,a]:A)if(m<=K/2){double u=0;for(auto&b:a){for(int j=0;j<=s;j++)u+=b[j]*b[j];u-=b[3];}double cr=(s+1.)*m/n-u*m/n/(n-1.);if(cr<bc){bc=cr;bm=m;}}
   int t=2;while(4*t*t*bm<=K)t*=2;if(K>1){say("auto"+to_string(a),rule(bm,t,0));printf("%d %d %ld chosen%d-%d-%d 0 0\n",s,k,n,a,bm,t);}}
  fflush(stdout);}}
