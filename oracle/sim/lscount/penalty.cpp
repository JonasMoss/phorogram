// Maximum likelihood partitions with cuts at 0, the observations and 1, and bins of width >= w. Price lam per bin (chi^2 units, half of it on the log likelihood scale), exact with pruning.
// ./penalty n reps seed density w     density: 0 = 1/2+x, 1 = .9+.1*100exp(-100x)    w: least width times n
// Prints loss / (n^(-2/3) int (f|f'|)^(2/3)), its standard error, mean number of bins.
// ./penalty file w : reads a sorted sample on [0,1] with ends 0 and 1 and prints the penB choice (for the check against the R package)
#include <bits/stdc++.h>
using namespace std;typedef double D;int den;
D F(D x){return den?.9*x+.1*(1-exp(-100*x)):.5*x+.5*x*x;}
D F2(D x){if(!den){D a=.5+x;return a*a*a/3;}return .81*x+.18*(1-exp(-100*x))+.5*(1-exp(-200*x));}
int n;vector<D>c;vector<int>cnt; // cut positions, observations up to the cut
D lgc(int N,int k){return lgamma(N+1.)-lgamma(k+1.)-lgamma(N-k+1.);}
D penB(int d){return lgc(n-1,d-1)+(d-1)+pow(log((D)d),2.5);}
struct R{vector<int>k;D ll;};
R fit(D lam,D w){int K=c.size()-1;vector<D>V(K+1,1e18);vector<int>P(K+1,-1);V[0]=0;vector<int>al;vector<int>dead;vector<pair<int,int>>dq;vector<D>val;
 vector<int>kill(K+1,INT_MAX);int nxt=0; // cuts at least w before the current one
 for(int j=1;j<=K;j++){while(nxt<j&&c[j]-c[nxt]>=w)al.push_back(nxt++);
  D b=1e18;int p=-1;int q=al.size();val.resize(q);for(int a=0;a<q;a++){int i=al[a];D m=cnt[j]-cnt[i];val[a]=V[i]+(m>0?-m*log(m/(n*(c[j]-c[i]))):0);if(val[a]<b)b=val[a],p=i;}
  V[j]=b+lam/2;P[j]=p;
  // i can go once a cut at j is itself allowed as a start
  int s=0;for(int a=0;a<q;a++){int i=al[a];if(kill[i]==INT_MAX&&val[a]>V[j])kill[i]=lower_bound(c.begin(),c.end(),c[j]+w)-c.begin();if(kill[i]>j+1)al[s++]=i;}al.resize(s);}
 R r;for(int j=K;j>0;j=P[j])r.k.push_back(j);r.k.push_back(0);reverse(r.k.begin(),r.k.end());r.ll=-(V[K]-lam/2*(r.k.size()-1));return r;}
D loss(const vector<int>&k){D s=F2(1)-F2(0);for(size_t a=1;a<k.size();a++){D w=c[k[a]]-c[k[a-1]],h=(cnt[k[a]]-cnt[k[a-1]])/(n*w);s+=h*h*w-2*h*(F(c[k[a]])-F(c[k[a-1]]));}return s;}
// the search of the R package: greedy to 100 bins without a least width, then the best partition from those cuts for every number of bins
R package(D w){int K=c.size()-1;auto g=[&](int i,int j)->D{D m=cnt[j]-cnt[i];return m>0?m*log(m/(n*(c[j]-c[i]))):0;};vector<int>b={0,K};vector<D>inc(K+1,-1e18);auto up=[&](int i,int j){for(int k=i+1;k<j;k++)inc[k]=g(i,k)+g(k,j)-g(i,j);};up(0,K);
 while((int)b.size()<min(100,K)+1){int m=max_element(inc.begin(),inc.end())-inc.begin();if(inc[m]<=0)break;auto it=lower_bound(b.begin(),b.end(),m);int j=*it,i=*(it-1);b.insert(it,m);inc[m]=-1e18;up(i,m);up(m,j);}
 int G=b.size()-1;vector<vector<D>>V(G+1,vector<D>(G+1,-1e18));vector<vector<int>>P(G+1,vector<int>(G+1,-1));V[0][0]=0;for(int d=1;d<=G;d++)for(int j=d;j<=G;j++)for(int i=d-1;i<j;i++)if(c[b[j]]-c[b[i]]>=w&&V[d-1][i]>-1e17){D v=V[d-1][i]+g(b[i],b[j]);if(v>V[d][j])V[d][j]=v,P[d][j]=i;}
 int bd=1;for(int d=1;d<=G;d++)if(V[d][G]-penB(d)>V[bd][G]-penB(bd))bd=d;R r;r.ll=V[bd][G];for(int d=bd,j=G;d>=0;d--){r.k.push_back(b[j]);if(d)j=P[d][j];}reverse(r.k.begin(),r.k.end());return r;}
int main(int a,char**v){
 if(a==3){ifstream f(v[1]);D x;vector<D>y;while(f>>x)y.push_back(x);n=y.size();c={0-1e-7,(y[0]+y[1])/2};cnt={0,1};for(int i=1;i<n;i++)c.push_back(y[i]+1e-7),cnt.push_back(i+1);D w=atof(v[2])/n,best=-1e18;R B;for(D l=.5;l<60;l*=1.02){R r=fit(l,w);D t=r.ll-penB(r.k.size()-1);if(t>best)best=t,B=r;}R q=package(w);
  for(auto r:{B,q}){printf("%d %.6f :",(int)r.k.size()-1,r.ll-penB(r.k.size()-1));for(int k:r.k)printf(" %d",cnt[k]);puts("");}return 0;}
 n=atoi(v[1]);int reps=atoi(v[2]);mt19937_64 g(atoi(v[3]));den=atoi(v[4]);D w=atof(v[5])/n;uniform_real_distribution<D>U;
 D I=0;for(int i=0;i<1000000;i++){D x=(i+.5)/1e6,f=den?.9+10*exp(-100*x):.5+x,d=den?1000*exp(-100*x):1;I+=pow(f*d,2./3)/1e6;}D unit=I*pow(n,-2./3);
 map<string,array<D,4>>A;auto add=[&](string s,D l,D m){auto&x=A[s];l/=unit;x[0]+=l;x[1]+=l*l;x[2]+=m;x[3]++;};
 D ln=log(n);vector<pair<string,D>>pr={{"AIC",2},{"BIC",ln}};for(D m:{.5,.75,1.125,1.25,1.375,1.5,1.625,1.75,1.875,2.,2.25,2.5,3.,4.})pr.push_back({"",ln*m});
 for(int r=0;r<reps;r++){vector<D>y(n);for(D&x:y){if(!den)x=(-1+sqrt(1+8*U(g)))/2;else if(U(g)<.9)x=U(g);else x=-log(1-U(g))/100;if(x>1)x=U(g);}sort(y.begin(),y.end());
  c={0};cnt={0};for(int i=0;i<n-1;i++)c.push_back(y[i]),cnt.push_back(i+1);c.push_back(1);cnt.push_back(n);
  D o=1e18,om=0,bp=-1e18,bl=0,bm=0;for(auto&q:pr){R f=fit(q.second,w);int m=f.k.size()-1;D l=loss(f.k);if(q.first!="")add(q.first,l,m);else{char s[40];sprintf(s,"price %.3f log n",q.second/ln);add(s,l,m);}if(l<o)o=l,om=m;D t=f.ll-penB(m);if(t>bp)bp=t,bl=l,bm=m;}
  add("oracle over prices",o,om);add("penB, full search",bl,bm);D pv=-1e18,pl=0,pm=0;if(w*n<=1){R f=package(w);pl=loss(f.k);pm=f.k.size()-1;pv=f.ll-penB(pm);add("penB, package search",pl,pm);}
  // equal bins: oracle and Birge-Rozenholc
  D eo=1e18,em=0,bb=-1e18,brl=0,brm=0;for(int m=1;m<=min(1500.,n/ln);m++){vector<int>h(m);for(D x:y)h[min(m-1,(int)(x*m))]++;D l=F2(1)-F2(0),L=0;for(int i=0;i<m;i++)if(h[i]){D z=(D)h[i]*m/n;l+=z*z/m-2*z*(F((i+1.)/m)-F((D)i/m));L+=h[i]*log(z);}if(l<eo)eo=l,em=m;D t=L-(m-1)-pow(log((D)m),2.5);if(t>bb)bb=t,brl=l,brm=m;}
  if(w*n<=1)add("combined, package search",bb>=pv?brl:pl,bb>=pv?brm:pm);add("equal bins, oracle",eo,em);add("equal bins, Birge-Rozenholc",brl,brm);}
 for(auto&x:A){auto z=x.second;D R=z[3];printf("%d,%d,%s,%s,%.3f,%.3f,%.1f,%d\n",n,den,v[5],x.first.c_str(),z[0]/R,sqrt(max(0.,z[1]/R-z[0]*z[0]/R/R)/max(1.,R-1)),z[2]/R,(int)R);}}
