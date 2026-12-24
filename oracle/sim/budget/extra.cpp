// Exploratory, after the results: x and x^2 added to the cosines, and a whole-line kernel, on the samples of the benchmark.
// extra dir law n     Output: law, n, mean loss over that of `spline` for the seven rules of extra.txt, lambda = 1.
#define main ends_main
#include "../slope/duel/ends.cpp"
#undef main
// minimize int H^2 - 2 int H g with at most B bins of at most W cells; P the integral of g at i/G
vector<int> capped(const V&N,const V&P,int B,int W){int G=N.size()-1;B=min(B,G);CHECK((long)B*W>=G);
 vector<V> O(B+1,V(G+1,1e300));vector<vector<int>> p(B+1,vector<int>(G+1));O[0][0]=0;
 for(int b=1;b<=B;b++)for(int j=1;j<=G;j++){double m=1e300;for(int i=max(0,j-W);i<j;i++)if(O[b-1][i]<1e299){double D=N[j]-N[i],v=O[b-1][i]+D*G/(j-i)*(D-2*(P[j]-P[i]));if(v<m)m=v,p[b][j]=i;}O[b][j]=m;}
 int b=1;for(int c=2;c<=B;c++)if(O[c][G]<O[b][G])b=c;CHECK(O[b][G]<1e299);
 vector<int>e{G};while(e.back()>0)e.push_back(p[b--][e.back()]);CHECK(b==0);reverse(e.begin(),e.end());return e;}

// whole-line Gaussian kernel, bandwidth by leave-one-out least squares on 1024 cells; P its cdf
V kern(const V&x,int G){const int m=1024;int n=x.size();vector<int>c(m);for(double y:x)c[min(m-1,(int)(y*m))]++;V lag(m,0.);for(int i=0;i<m;i++)if(c[i])for(int j=i;j<m;j++)lag[j-i]+=(i==j?1.:2.)*c[i]*c[j];
 auto ph=[](double d,double b){return exp(-.5*d*d/b/b)/b/sqrt(2*M_PI);};double best=1e300,bb=0;
 for(double b=.3/cbrt(n);b<.5;b*=1.15){double a=0,l=0;for(int d=0;d<m;d++){a+=lag[d]*ph((double)d/m,b*sqrt(2.));l+=lag[d]*ph((double)d/m,b);}l-=n*ph(0,b);double q=a/n/n-2*l/n/(n-1);if(q<best)best=q,bb=b;}
 V P(G+1);for(int i=0;i<=G;i++){double z=(double)i/G,p=0;for(int j=0;j<m;j++)if(c[j])p+=c[j]*.5*erfc(-(z-(j+.5)/m)/bb/sqrt(2.));P[i]=p/n;}return P;}
int main(int c,char**v){string dir=v[1],law=v[2];int n=atoi(v[3]);const int M=16384,G=128;double n2;V F(M+1);{ifstream f(dir+"/law_"+law,ios::binary);f.read((char*)&n2,8);f.read((char*)F.data(),8*(M+1));}
 ifstream f(dir+"/x_"+law+"_"+to_string(n),ios::binary);double h[2];f.read((char*)h,16);int B=n==500?7:12;double T=cbrt(n);map<string,double>L;
 for(int q=0;q<500;q++){V x(n),S0(258);f.read((char*)x.data(),8*n);f.read((char*)S0.data(),8*258);V S;for(int i=0;i<=256;i+=2)S.push_back(S0[i]);sort(x.begin(),x.end());V N=counts(x,G);N[G]=1;
  Two t=slopes(x,G);V p2=series(x,G,2).P,k=kern(x,G);int W=min((double)G,max(ceil((double)G/B),floor(max(3/T,2./B)*G+1e-9)));
  auto go=[&](string s,const V&P,int W){auto e=capped(N,P,B,W);double l=n2;for(size_t i=1;i<e.size();i++){double D=N[e[i]]-N[e[i-1]],H=D*G/(e[i]-e[i-1]);l+=H*D-2*H*(F[e[i]*M/G]-F[e[i-1]*M/G]);}L[s]+=l/500;};
  auto av=[&](const V&a){V P=t.a;for(int i=0;i<=G;i++)P[i]=(P[i]+a[i])/2;return P;};
  go("spline",S,G);go("string",t.a,W);go("cos",t.b,W);go("xx2",p2,W);go("kern",k,W);go("mcos",av(t.b),W);go("mxx2",av(p2),W);go("mkern",av(k),W);}
 printf("%s %d",law.c_str(),n);for(string s:{"string","cos","xx2","kern","mcos","mxx2","mkern"})printf(" %.2f",L[s]/L["spline"]);puts("");}
