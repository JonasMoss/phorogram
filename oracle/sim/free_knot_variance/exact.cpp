// best histograms with free knots found by refinement of all places whose excess is small. No fixed grid.
#include <bits/stdc++.h>
using namespace std; typedef long double L;
typedef function<L(L)> Fn;
struct Den{string nm;Fn su,xs,Fs,fs;L lo,hi;bool z0,inf;}; // s as a function of u; x,F,f as functions of s; range of s
struct Nd{L s,x,V,nf;int c;bool fr;};
struct Res{vector<int>first;L cost;int M;vector<pair<L,int>>kn;};
Res solve(const vector<L>&S,const Den&d,int n,int g,L tau0,int rounds,bool most){int N=S.size();
 vector<vector<L>>in(N+1);auto Lo=[&](int k){return k?S[k-1]:(d.z0?-INFINITY:d.lo);};auto Hi=[&](int k){return k<N?S[k]:(d.inf?S[N-1]+40:d.hi);};
 for(int k=0;k<=N;k++){L a=Lo(k),b=Hi(k);if(k==0&&d.z0){for(int j=1;j<=8*g;j++)in[k].push_back(S[0]+logl((L)j/(8*g+1)));continue;}
  // points at a distance of at most 1/g, up to 12 units from the ends of the gap, and some in the middle
  L st=1.L/g;if(b-a<=24){int gg=max(g,(int)ceill((b-a)/st));for(int j=1;j<=gg;j++)in[k].push_back(a+(b-a)*j/(gg+1));}
  else{L A0=d.Fs(a),B0=d.Fs(b);for(int j=1;j<=8*g;j++){L t=A0+(B0-A0)*j/(8*g+1),p=a,q=b;for(int z=0;z<60;z++){L y=(p+q)/2;(d.Fs(y)<t?p:q)=y;}in[k].push_back((p+q)/2);}
   for(int j=1;j<=12*g;j++)in[k].push_back(a+st*j),in[k].push_back(b-st*j);for(int j=1;j<=8*g;j++)in[k].push_back(a+12+(b-a-24)*j/(8*g+1));sort(in[k].begin(),in[k].end());}}
 vector<Nd>a;vector<L>B,A;vector<int>nx,m;Res R;L tau=tau0;
 for(int it=0;;it++){a.clear();auto add=[&](L s,int c,bool fr){a.push_back({s,d.xs(s),n*d.Fs(s),n*d.fs(s),c,fr});};
  if(d.z0)a.push_back({-INFINITY,0,0,INFINITY,0,false});else add(d.lo,0,false);
  for(int k=0;k<=N;k++){if(k)add(S[k-1],k-1,false),add(S[k-1],k,false);for(L s:in[k])add(s,k,true);}
  if(d.inf)a.push_back({INFINITY,INFINITY,(L)n,0,N,false});else add(d.hi,N,false);
  int M=a.size();B.assign(M,0);nx.assign(M,-1);m.assign(M,0);bool fin=it==rounds;
  auto w=[&](int i,int j)->L{int k=a[j].c-a[i].c;if(!k)return 0;L h=a[j].x-a[i].x;if(isinf(h))return 0;return k*(k-2*(a[j].V-a[i].V))/h;};
  auto ht=[&](int i,int j)->L{int k=a[j].c-a[i].c;if(!k)return 0;L h=a[j].x-a[i].x;return isinf(h)?0:k/h;};
  for(int i=M-2;i>=0;i--){L b=0;int bj=-1,bm=0;for(int j=i+1;j<M;j++){if(a[j].c>a[i].c&&!(a[j].x>a[i].x))continue;L v=w(i,j)+B[j];int mm=m[j]+(a[j].c>a[i].c);
    L eps=fin?(bj>=0?1e-10L*min(ht(i,j),ht(i,bj)):0):0;if(bj<0||v<b-eps||(v<=b+eps&&(most?mm>bm:mm<bm))){if(bj<0||v<b)b=v;bj=j;bm=mm;}}
   B[i]=b;nx[i]=bj;m[i]=bm;}
  if(fin){R.cost=B[0];R.M=M;R.first.clear();for(int j=0;nx[j]>=0;j=nx[j]){R.kn.push_back({a[j].s,a[j].c});if(a[nx[j]].c>a[j].c)R.first.push_back(a[j].c);}return R;}
  // excess of the best histogram through each node
  A.assign(M,INFINITY);vector<L>Al(M,INFINITY),Ar(M,INFINITY),Hl(M,0),Hr(M,0);A[0]=0;for(int i=0;i<M-1;i++)if(isfinite(A[i]))for(int j=i+1;j<M;j++){if(a[j].c>a[i].c&&!(a[j].x>a[i].x))continue;L e=max((L)0,w(i,j)+B[j]-B[i]),r=A[i]+e;if(r<A[j])A[j]=r;if(a[j].c>a[i].c){L ht=(a[j].c-a[i].c)/(a[j].x-a[i].x);if(r<Al[j])Al[j]=r,Hl[j]=ht;if(r<Ar[i]&&isfinite(a[j].x))Ar[i]=r,Hr[i]=ht;}}
  // keep good places, halve the distance to their neighbours
  vector<vector<L>>nw(N+1);
  for(int q=0;q<M;q++)if(a[q].fr&&(Al[q]<=tau*Hl[q]||Ar[q]<=tau*Hr[q])){int k=a[q].c;nw[k].push_back(a[q].s);
     L l=(a[q-1].fr&&a[q-1].c==k)?a[q-1].s:Lo(k),h=(a[q+1].fr&&a[q+1].c==k)?a[q+1].s:Hi(k);auto mid=[&](L y,L z){return k==0&&d.z0?logl((expl(y)+expl(z))/2):(y+z)/2;};nw[k].push_back(mid(a[q].s,l));nw[k].push_back(mid(a[q].s,h));nw[k].push_back(l);nw[k].push_back(h);}
  for(int k=0;k<=N;k++){auto&v=nw[k];sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());while(!v.empty()&&v.back()>=Hi(k))v.pop_back();while(!v.empty()&&v[0]<=Lo(k))v.erase(v.begin());in[k]=v;}
  if(getenv("DBG")){int bk=0;for(int k=0;k<=N;k++)if(in[k].size()>in[bk].size())bk=k;fprintf(stderr,"%d(gap %d of %d: %d, s %.6Lg..%.6Lg in %.6Lg %.6Lg) ",M,bk,N,(int)in[bk].size(),in[bk].empty()?0:in[bk][0],in[bk].empty()?0:in[bk].back(),Lo(bk),Hi(bk));}tau/=4;}
}
int main(int ac,char**av){string wh=av[1];int n=atoi(av[2]),RR=atoi(av[3]),g=atoi(av[4]);L tau=atof(av[5]);int rounds=atoi(av[6]);bool most=atoi(av[7]);int seed=atoi(av[8]);bool cmp=ac>9;
 Fn id=[](L s){return s;},ex=[](L s){return expl(s);};vector<Den>D={
 {"unif",id,id,id,[](L){return 1.L;},0,1,false,false},
 {"lin",[](L u){return sqrtl(u);},id,[](L s){return s*s;},[](L s){return 2*s;},0,1,false,false},
 {"pareto.2",[](L u){return -5*log1pl(-u);},[](L s){return expm1l(s);},[](L s){return -expm1l(-s/5);},[](L s){return .2L*expl(-1.2L*s);},0,0,false,true},
 {"beta.1",[](L u){return 10*logl(u);},ex,[](L s){return expl(s/10);},[](L s){return .1L*expl(-.9L*s);},0,0,true,false},
 {"log2tail",[](L u){return 1/(1-u);},ex,[](L s){return 1-1/s;},[](L s){return expl(-s)/(s*s);},1,0,false,true},
 {"log2pole",[](L u){return 1-1/u;},ex,[](L s){return 1/(1-s);},[](L s){return expl(-s)/((1-s)*(1-s));},0,0,true,false}};
 for(auto&d:D)if(wh==d.nm){mt19937_64 rng(seed);uniform_real_distribution<double>U(0,1);int Lv=7;vector<vector<double>>s1(Lv+1),s2(Lv+1);for(int l=0;l<=Lv;l++)s1[l].assign(1<<l,0),s2[l]=s1[l];double a1=0,a2=0,x=0;int same=0,mm=0;auto t0=clock();
  for(int r=0;r<RR;r++){int N=poisson_distribution<int>(n)(rng);vector<L>u;while((int)u.size()<N){L v=U(rng);if((v>2e-4&&v<1-2e-4)||wh=="unif"||wh=="lin")u.push_back(v);}sort(u.begin(),u.end());
   vector<L>S;for(L v:u)S.push_back(d.su(v));Res o=solve(S,d,n,g,tau,rounds,most);mm=max(mm,o.M);
   if(cmp){Res o2=solve(S,d,n,2*g,3*tau,rounds+3,!most);same+=o.first.size()==o2.first.size();if(getenv("KN")&&fabsl(o.cost-o2.cost)>1e-6*fabsl(o2.cost)){printf("r=%d cost %.9Le %.9Le S0..:",r,o.cost,o2.cost);for(int i=0;i<4;i++)printf(" %.8Lg",S[i]);puts("");for(auto*q:{&o,&o2}){for(int i=0;i<6&&i<(int)q->kn.size();i++)printf(" (%.10Lg,%d)",q->kn[i].first,q->kn[i].second);puts("");}}x=max(x,(double)(fabsl(o.cost-o2.cost)/fabsl(o2.cost)));}
   vector<vector<int>>c(Lv+1);for(int l=0;l<=Lv;l++)c[l].assign(1<<l,0);int alt=0;
   for(int i:o.first)for(int l=0;l<=Lv;l++){int b=min((int)(u[i]*(1<<l)),(1<<l)-1);c[l][b]++;if(l==5&&b%2)alt++;}
   for(int l=0;l<=Lv;l++)for(int b=0;b<(1<<l);b++){s1[l][b]+=c[l][b];s2[l][b]+=(double)c[l][b]*c[l][b];}a1+=alt;a2+=(double)alt*alt;}
  printf("%s n=%d R=%d g=%d tau=%.2Lg rounds=%d %s mean=%.2f",d.nm.c_str(),n,RR,g,tau,rounds,most?"max":"min",s1[0][0]/RR);
  for(int l:{0,3,7}){double mx=0;for(int b=0;b<(1<<l);b++)mx=max(mx,(s2[l][b]/RR-pow(s1[l][b]/RR,2))/((double)n/(1<<l))*RR/(RR-1));printf(" %d:%.3f",l,mx);}
  printf(" alt=%.3f M=%d time %.1fs",(a2/RR-pow(a1/RR,2))/(n/2.),mm,(double)(clock()-t0)/CLOCKS_PER_SEC);
  if(cmp)printf("  same count %d of %d, largest rel cost diff %.1e",same,RR,x);puts("");fflush(stdout);}
}
