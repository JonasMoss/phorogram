// All rules except the residual ones. The slopes are those of ../slope/duel/string_rule.cpp.
// slopes check | slopes dir law n widths...     (rows to standard output)
// With SHOW=r only draw r is fitted, and the edges of each histogram go to standard error.
// A width a means bins of at most max(a n^{-1/3}, 2/B); 0 means no limit on the length.
#define main duel_main
#include "../slope/duel/string_rule.cpp"
#undef main
// minimize int H^2 - 2 int H g with at most B bins of at most W cells; P the integral of g at i/G
vector<int> capped(const V&N,const V&P,int B,int W){int G=N.size()-1;B=min(B,G);CHECK((long)B*W>=G);
 vector<V> O(B+1,V(G+1,1e300));vector<vector<int>> p(B+1,vector<int>(G+1));O[0][0]=0;
 for(int b=1;b<=B;b++)for(int j=1;j<=G;j++){double m=1e300;for(int i=max(0,j-W);i<j;i++)if(O[b-1][i]<1e299){double D=N[j]-N[i],v=O[b-1][i]+D*G/(j-i)*(D-2*(P[j]-P[i]));if(v<m)m=v,p[b][j]=i;}O[b][j]=m;}
 int b=1;for(int c=2;c<=B;c++)if(O[c][G]<O[b][G])b=c;CHECK(O[b][G]<1e299);
 vector<int>e{G};while(e.back()>0)e.push_back(p[b--][e.back()]);CHECK(b==0);reverse(e.begin(),e.end());return e;}
double cost(const V&N,const V&P,const vector<int>&e){int G=N.size()-1;double s=0;for(size_t i=1;i<e.size();i++){double D=N[e[i]]-N[e[i-1]];s+=D*G/(e[i]-e[i-1])*(D-2*(P[e[i]]-P[e[i-1]]));}return s;}
void check(){mt19937_64 g(1);uniform_real_distribution<double>U;for(int t=0;t<3000;t++){int G=4+t%9,B=1+g()%G,W=(G+B-1)/B+g()%G;V N(G+1,0.),P(G+1,0.);
  for(int i=1;i<=G;i++)N[i]=N[i-1]+(int)(4*U(g)),P[i]=P[i-1]+2*U(g)-.5;for(auto&z:N)z/=max(1.,N[G]);
  double best=1e300;for(int s=0;s<1<<(G-1);s++){vector<int>e{0};for(int i=1;i<G;i++)if(s>>(i-1)&1)e.push_back(i);e.push_back(G);bool ok=(int)e.size()-1<=B;for(size_t i=1;i<e.size();i++)ok&=e[i]-e[i-1]<=W;if(ok)best=min(best,cost(N,P,e));}
  auto e=capped(N,P,B,W);CHECK(fabs(cost(N,P,e)-best)<1e-10);CHECK((int)e.size()-1<=B);
  if(B==G){auto f=fit(N,P,(double)W/G);CHECK(fabs(cost(N,P,f)-best)<1e-10);}}
 puts("3000 exhaustive comparisons passed");}

int budget(double lam,int n){int B=max(1.,floor(lam*cbrt(n)));while((B+1.)*(B+1)*(B+1)<=lam*lam*lam*n)B++;while(B>1&&1.*B*B*B>lam*lam*lam*n)B--;return B;}
int main(int c,char**v){if(c==2){check();return 0;}CHECK(c>=4);string dir=v[1],law=v[2];int n=atoi(v[3]);V wid;for(int i=4;i<c;i++)wid.push_back(atof(v[i]));
 const int M=16384;double n2;V F(M+1);{ifstream f(dir+"/law_"+law,ios::binary);f.read((char*)&n2,8);f.read((char*)F.data(),8*(M+1));CHECK(f.good());}
 auto cdf=[&](double x){double z=x*M;int i=min((int)z,M-1);return F[i]+(z-i)*(F[i+1]-F[i]);};
 ifstream f(dir+"/x_"+law+"_"+to_string(n),ios::binary);double h[2];f.read((char*)h,16);int R=h[0],G0=h[1];const int G=128;CHECK(G0==256);double T=cbrt(n);
 auto now=[](){return chrono::duration<double,milli>(chrono::steady_clock::now().time_since_epoch()).count();};
 for(int q=0;q<R;q++){V x(n),S0(G0+1),S,S2=S0;double tm;f.read((char*)x.data(),8*n);f.read((char*)S0.data(),8*(G0+1));for(int i=0;i<=G0;i+=2)S.push_back(S0[i]);S2=S0;f.read((char*)&tm,8);CHECK(f.good());sort(x.begin(),x.end());
  const char*show=getenv("SHOW");if(show&&atoi(show)!=q+1)continue;
  // loss of the histogram with given edges and empirical heights, bins [a,b)
  auto put=[&](string lam,string s,V t,double ms,int forced){double L=n2,mass=0,w=0;for(size_t i=1;i<t.size();i++){int a=lower_bound(x.begin(),x.end(),t[i-1])-x.begin(),b=i+1==t.size()?n:lower_bound(x.begin(),x.end(),t[i])-x.begin();
    double D=(b-a)/(double)n,d=t[i]-t[i-1];CHECK(d>0);L+=D/d*(D-2*(cdf(t[i])-cdf(t[i-1])));mass+=D;w=max(w,d);}if(show){fprintf(stderr,"%s,%s",lam.c_str(),s.c_str());for(double z:t)fprintf(stderr,",%.6g",z);fprintf(stderr,"\n");}CHECK(fabs(mass-1)<1e-12&&L>-1e-9);
   printf("%s,%d,%d,%s,%s,%.10g,%zu,%.5f,%d,%.4g\n",law.c_str(),n,q+1,lam.c_str(),s.c_str(),L,t.size()-1,w,forced,ms);return L;};
  auto ed=[](const vector<int>&e,int G){V t;for(int i:e)t.push_back((double)i/G);return t;};
  auto cdfs=[&](int G){V r(G+1);for(int i=0;i<=G;i++)r[i]=cdf((double)i/G);return r;};
  double ts=0;
  auto all=[&](const char*l,string lab,int G,const V&S){V N=counts(x,G),C=cdfs(G);N[G]=1;double t0=now();Two t=slopes(x,G);ts=now()-t0;V m=mean(t);int B=budget(atof(l),n);double o=put(lab,"oracle",ed(capped(N,C,B,G),G),0,0);
   auto go=[&](string s,const V&P,int W,double pre){double u=now();auto e=capped(N,P,B,W);u=now()-u+pre;CHECK(put(lab,s,ed(e,G),u,W*B<G+B)>=o-1e-9);};
   go("spline",S,G,1000*tm);
   for(double a:wid){int W=a==0?G:min((double)G,max(ceil((double)G/B),floor(max(a/T,2./B)*G+1e-9)));char b[16]="";if(wid.size()>1)sprintf(b," %g",a);
    go(string("string slope")+b,t.a,W,ts);go(string("mixed slope")+b,m,W,ts);go(string("cosine slope")+b,t.b,W,ts);}
   V r;for(int i=0;i<=B;i++)r.push_back((double)i/B);put(lab,"equal bins",r,0,1);};
  for(const char*l:{"0.5","1","2"})all(l,l,G,S);
  all("1","1 (256 cells)",G0,S2);
  // no limit on the number of bins: the slope rules as in ../slope/duel, and context
  {int g2=grid(n);V N2=counts(x,g2);N2[g2]=1;double s0=now();Two t2=slopes(x,g2);V m2=mean(t2);ts=now()-s0;double o=put("free","oracle",ed(fit(N2,cdfs(g2),1),g2),0,0);
   for(int k=0;k<3;k++){double u=now();auto e=fit(N2,k==0?t2.a:k==1?m2:t2.b,1/T);CHECK(put("free",k==0?"string slope":k==1?"mixed slope":"cosine slope",ed(e,g2),now()-u+ts,0)>=o-1e-9);}
   double u=now();Str st=taut(x,.5/sqrt((double)n));put("free","taut string",st.t,now()-u,0);
   auto qu=[&](double p){double z=(n-1)*p;int i=z;return x[i]+(z-i)*(x[min(i+1,n-1)]-x[i]);};
   double w=2*(qu(.75)-qu(.25))/T;int k=max(1.,ceil(1/w-1e-12));V r;for(int i=0;i<=k;i++)r.push_back((double)i/k);put("free","Freedman-Diaconis",r,0,0);}
 }}
