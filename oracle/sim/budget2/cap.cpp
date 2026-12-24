// Exploratory, after the results: at most c n^{1/3} cosines instead of n^{1/3}. Otherwise as fit.cpp.
// cap dir law n first     Rows: law,n,rep,rule,loss,bins. first = 1 for samples of ../budget/data.R, 0 for ours.
// Rules `c cosine` and `c mixed` have x and x^2. A row `c full` means that all allowed terms were used.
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
 CHECK(c==5);bool first=atoi(v[4]);string dir=v[1],law=v[2];int n=atoi(v[3]);const int M=16384,G=128;double n2;V F(M+1),C(G+1);
 {ifstream f(dir+"/law_"+law,ios::binary);f.read((char*)&n2,8);f.read((char*)F.data(),8*(M+1));CHECK(f.good());}for(int i=0;i<=G;i++)C[i]=F[i*(M/G)];
 ifstream f(dir+"/x_"+law+"_"+to_string(n),ios::binary);double h[2];f.read((char*)h,16);CHECK(h[1]==256);
 int B=1;while((B+1)*(B+1)*(B+1)<=n)B++;int W=min((double)G,max(ceil((double)G/B),floor(max(3/cbrt(n),2./B)*G+1e-9)));
 for(int q=1;q<=h[0];q++){V x(n),S0(257),S;f.read((char*)x.data(),8*n);f.read((char*)S0.data(),8*257);if(first){double tm;f.read((char*)&tm,8);}CHECK(f.good());for(int i=0;i<=256;i+=2)S.push_back(S0[i]);
  sort(x.begin(),x.end());V N=counts(x,G);N[G]=1;Two t=slopes(x,G);double best=0;
  auto go=[&](const char*s,const V&P,int W){auto e=capped(N,P,B,W);double l=n2+cost(N,C,e);if(!best)best=l;CHECK(l>=best-1e-9&&l>-1e-9&&(int)e.size()-1<=B);printf("%s,%d,%d,%s,%.10g,%zu\n",law.c_str(),n,q,s,l,e.size()-1);};
  auto av=[&](const V&a){V P=t.a;for(int i=0;i<=G;i++)P[i]=(P[i]+a[i])/2;return P;};
  go("oracle",C,G);go("spline",S,G);go("string",t.a,W);
  for(int k:{1,2,4,6}){Ser z=series(x,G,2,k);string l=to_string(k);go((l+" cosine").c_str(),z.P,W);go((l+" mixed").c_str(),av(z.P),W);if(z.m==(int)(k*cbrt(n)+1e-9))go((l+" full").c_str(),z.P,W);}}
}
