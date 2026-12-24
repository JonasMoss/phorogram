// fit check | fit dir law n     Rows: law,n,rep,rule,loss,bins. Slopes from ../slope/duel/ends.cpp, budget floor(n^{1/3}).
#define main ends_main
#include "../slope/duel/ends.cpp"
#undef main
// minimize int H^2 - 2 int H g with at most B bins of at most W cells; P the integral of g at i/G (as in ../budget/slopes.cpp)
vector<int> capped(const V&N,const V&P,int B,int W){int G=N.size()-1;B=min(B,G);CHECK((long)B*W>=G);
 vector<V> O(B+1,V(G+1,1e300));vector<vector<int>> p(B+1,vector<int>(G+1));O[0][0]=0;
 for(int b=1;b<=B;b++)for(int j=1;j<=G;j++){double m=1e300;for(int i=max(0,j-W);i<j;i++)if(O[b-1][i]<1e299){double D=N[j]-N[i],v=O[b-1][i]+D*G/(j-i)*(D-2*(P[j]-P[i]));if(v<m)m=v,p[b][j]=i;}O[b][j]=m;}
 int b=1;for(int c=2;c<=B;c++)if(O[c][G]<O[b][G])b=c;CHECK(O[b][G]<1e299);
 vector<int>e{G};while(e.back()>0)e.push_back(p[b--][e.back()]);CHECK(b==0);reverse(e.begin(),e.end());return e;}
double cost(const V&N,const V&P,const vector<int>&e){int G=N.size()-1;double s=0;for(size_t i=1;i<e.size();i++){double D=N[e[i]]-N[e[i-1]];s+=D*G/(e[i]-e[i-1])*(D-2*(P[e[i]]-P[e[i-1]]));}return s;}
int main(int c,char**v){
 if(c==2){mt19937_64 g(1);uniform_real_distribution<double>U;for(int t=0;t<3000;t++){int G=4+t%9,B=1+g()%G,W=(G+B-1)/B+g()%G;V N(G+1,0.),P(G+1,0.);
   for(int i=1;i<=G;i++)N[i]=N[i-1]+(int)(4*U(g)),P[i]=P[i-1]+2*U(g)-.5;for(auto&z:N)z/=max(1.,N[G]);double best=1e300;
   for(int s=0;s<1<<(G-1);s++){vector<int>e{0};for(int i=1;i<G;i++)if(s>>(i-1)&1)e.push_back(i);e.push_back(G);bool ok=(int)e.size()-1<=B;for(size_t i=1;i<e.size();i++)ok&=e[i]-e[i-1]<=W;if(ok)best=min(best,cost(N,P,e));}
   auto e=capped(N,P,B,W);CHECK(fabs(cost(N,P,e)-best)<1e-10);}puts("3000 exhaustive comparisons passed");return 0;}
 CHECK(c==4);string dir=v[1],law=v[2];int n=atoi(v[3]);const int M=16384,G=128;double n2;V F(M+1),C(G+1);
 {ifstream f(dir+"/law_"+law,ios::binary);f.read((char*)&n2,8);f.read((char*)F.data(),8*(M+1));CHECK(f.good());}for(int i=0;i<=G;i++)C[i]=F[i*(M/G)];
 ifstream f(dir+"/x_"+law+"_"+to_string(n),ios::binary);double h[2];f.read((char*)h,16);CHECK(h[1]==256);
 int B=1;while((B+1)*(B+1)*(B+1)<=n)B++;int W=min((double)G,max(ceil((double)G/B),floor(max(3/cbrt(n),2./B)*G+1e-9)));
 for(int q=1;q<=h[0];q++){V x(n),S0(257),S;f.read((char*)x.data(),8*n);f.read((char*)S0.data(),8*257);CHECK(f.good());for(int i=0;i<=256;i+=2)S.push_back(S0[i]);
  sort(x.begin(),x.end());V N=counts(x,G);N[G]=1;Two t=slopes(x,G);V p=series(x,G,2).P;double best=0;
  auto go=[&](const char*s,const V&P,int W){auto e=capped(N,P,B,W);double l=n2+cost(N,C,e);if(!best)best=l;CHECK(l>=best-1e-9&&l>-1e-9&&(int)e.size()-1<=B);printf("%s,%d,%d,%s,%.10g,%zu\n",law.c_str(),n,q,s,l,e.size()-1);};
  auto av=[&](const V&a){V P=t.a;for(int i=0;i<=G;i++)P[i]=(P[i]+a[i])/2;return P;};
  go("oracle",C,G);go("spline",S,G);go("string",t.a,W);go("cosine",t.b,W);go("cosine+x+x2",p,W);go("mixed",av(t.b),W);go("mixed+x+x2",av(p),W);}
}
