// Choosing k for the chords of the taut string from the data. usage: choose density n reps seed [tube factor]
// Output: density,n,method,loss,se,pilot error,mean of the chosen k or 1000*width. Scaled by n^{2/3}/int (f|f'|)^{2/3}.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <string>
#include <random>
#include <algorithm>
using namespace std; typedef vector<double> V;
const int N=4096,M=1<<17; int G; const double PI=acos(-1.);
double raw(int d,double x){
  if(d==1) return 1-.9*cos(2*PI*x);
  if(d==2) return 1-.8*cos(4*PI*x);
  auto g=[](double x,double m,double s){return exp(-.5*pow((x-m)/s,2))/s/sqrt(2*PI);};
  if(d==3) return .2+.5*g(x,.3,.1)+.3*g(x,.7,.04);
  return .1+.5*g(x,.3,.12)+.4*g(x,.75,.01);               // wide and very narrow
}
V Ft; double Z,If2,tube=1;
double F(double x){double u=x*M;int i=min(M-1,(int)u);return Ft[i]+(u-i)*(Ft[i+1]-Ft[i]);}
V smooth(const V&m,double h){int R=ceil(5*h*N);V w(R+1),o(N);double s=0;for(int i=0;i<=R;i++){w[i]=exp(-.5*pow(i/(h*N),2));s+=i?2*w[i]:w[i];}
  V p(N+2*R);for(int i=0;i<N+2*R;i++){int j=i-R;while(j<0||j>=N)j=j<0?-1-j:2*N-1-j;p[i]=m[j];}
  for(int k=-R;k<=R;k++){double u=w[abs(k)]/s*N;const double*z=&p[R+k];for(int i=0;i<N;i++)o[i]+=u*z[i];}return o;}
double fitloss(const V&C,const V&P,const V&T){static V B;static vector<int> A;B.assign(G+1,1e18);A.assign(G+1,0);B[0]=0;
  for(int j=1;j<=G;j++)for(int i=0;i<j;i++){double m=C[j]-C[i],c=B[i]+m*(m-2*(P[j]-P[i]))*G/(j-i);if(c<B[j]){B[j]=c;A[j]=i;}}
  double L=If2;for(int j=G;j;j=A[j]){int i=A[j];double m=C[j]-C[i];L+=m*(m-2*(T[j]-T[i]))*G/(j-i);}return L;}
struct Str{V x,y;vector<int> sd;};
Str str(const V&X){int n=X.size(),mm=n+2;double e=tube/sqrt(n);V t(mm),lo(mm),up(mm);t[mm-1]=lo[mm-1]=up[mm-1]=1;
  for(int i=0;i<n;i++){t[i+1]=X[i];up[i+1]=(double)i/n+e;lo[i+1]=(i+1.)/n-e;}
  Str S;S.x={0};S.y={0};S.sd={0};int k=0;double y=0;
  while(k<mm-1){double L=-1e300,U=1e300;int iL=k,iU=k,i=k,s;
    for(;;){i++;double D=t[i]-t[k],a=(lo[i]-y)/D,b=(up[i]-y)/D;if(a>U){k=iU;y=up[k];s=1;break;}if(b<L){k=iL;y=lo[k];s=-1;break;}
      if(a>=L){L=a;iL=i;}if(b<=U){U=b;iU=i;}if(i==mm-1){k=i;y=1;s=0;break;}}
    S.x.push_back(t[k]);S.sd.push_back(s);S.y.push_back(s==1?(k-1.)/n:s==-1?(double)k/n:1.);}return S;}
// chords over k bins, runs stop at peaks and dips. own (if given): the weight of an observation at x in g(x), times n
V chords(const Str&S,int k,V*own=0){const V&kx=S.x,&ky=S.y;int J=kx.size()-1,from=0;V X,Y,A,B,g(N);if(own)own->assign(N,0);
  for(int z=0;z<J;z++)if(z==J-1||S.sd[z]*S.sd[z+1]==-1){int to=z+1;for(int e=from+1;e<to+k;e++){int a=max(from,e-k),b=min(to,e);double m=(kx[a]+kx[b])/2;
    if(X.size()&&m<=X.back())continue;X.push_back(m);Y.push_back((ky[b]-ky[a])/(kx[b]-kx[a]));A.push_back(kx[a]);B.push_back(kx[b]);}from=z;}
  int q=X.size();for(int i=0,j=0;i<N;i++){double x=(i+.5)/N;while(j<q&&X[j]<x)j++;int u=max(0,j-1),v=min(q-1,j);double w=u==v?1:(X[v]-x)/(X[v]-X[u]);
    g[i]=w*Y[u]+(1-w)*Y[v];if(own)(*own)[i]=(x>=A[u]&&x<=B[u]?w/(B[u]-A[u]):0)+(x>=A[v]&&x<=B[v]?(1-w)/(B[v]-A[v]):0);}
  return g;}
int main(int c,char**v){int d=atoi(v[1]),n=atoi(v[2]),reps=atoi(v[3]);mt19937_64 r(atoi(v[4])+1000*d+n);uniform_real_distribution<double>U;if(c>5)tube=atof(v[5]);
  G=n<5000?1024:2048;int q=N/G;Ft.assign(M+1,0);for(int i=0;i<M;i++)Ft[i+1]=Ft[i]+raw(d,(i+.5)/M)/M;Z=Ft[M];for(double&x:Ft)x/=Z;
  double Af=0;If2=0;for(int i=0;i<M;i++){double f=(Ft[i+1]-Ft[i])*M;If2+=f*f/M;double g=(raw(d,(i+1.)/M)-raw(d,(double)i/M))*M/Z;Af+=pow(f*fabs(g),2./3)/M;}
  double sc=pow(n,2./3)/Af;V T(G+1),fc(N);for(int i=0;i<=G;i++)T[i]=F((double)i/G);for(int i=0;i<N;i++)fc[i]=(F((i+1.)/N)-F((double)i/N))*N;
  V H={.0025,.004,.0065,.01,.015,.022,.033,.05,.075};vector<int> ks={1,2,3,4,6,8,12,16,24,32};int nk=ks.size(),nh=H.size();const int W=10;
  vector<string> nm={"oracle","string","k=1","k=n^(2/15)","k by 10-fold","k by leave-one-out","best k","kernel by leave-one-out","kernel by 10-fold","best kernel","string or kernel by 10-fold"};
  int K=nm.size();V S(K),S2(K),E(K),Q(K);
  for(int rep=0;rep<reps;rep++){
    V X(n);for(double&x:X){double u=U(r);int i=upper_bound(Ft.begin(),Ft.end(),u)-Ft.begin()-1;i=min(i,M-1);x=(i+(u-Ft[i])/(Ft[i+1]-Ft[i]))/M;}
    vector<V> hold(W,V(N)),tr(W,V(N));vector<V> XT(W);V m(N),C(G+1);
    vector<pair<double,int>> P(n);for(int i=0;i<n;i++)P[i]={X[i],i%W};sort(P.begin(),P.end());
    for(int i=0;i<n;i++){double x=X[i]=P[i].first;int b=min(N-1,(int)(x*N));m[b]+=1./n;for(int a=0;a<W;a++)if(a==P[i].second)hold[a][b]+=1;else{XT[a].push_back(x);tr[a][b]+=1;}}
    for(int i=0;i<N;i++)C[i/q+1]+=m[i];for(int i=0;i<G;i++)C[i+1]+=C[i];
    int w=0;auto rec=[&](double L,double er,double p){S[w]+=L*sc;S2[w]+=L*sc*L*sc;E[w]+=er*sc;Q[w]+=p;w++;};
    auto err=[&](const V&g){double e=0;for(int i=0;i<N;i++)e+=pow(g[i]-fc[i],2)/N;return e;};
    auto fit=[&](const V&g,double p){V Pc(G+1);for(int i=0;i<N;i++)Pc[i/q+1]+=g[i]/N;for(int i=0;i<G;i++)Pc[i+1]+=Pc[i];rec(fitloss(C,Pc,T),err(g),p);};
    rec(fitloss(C,T,T),0,0);Str st=str(X);double Ls=If2;for(size_t j=1;j<st.x.size();j++){double l=st.x[j]-st.x[j-1],p=st.y[j]-st.y[j-1];Ls+=p*(p-2*(F(st.x[j])-F(st.x[j-1])))/l;}rec(Ls,Ls,0);
    V ck(nk),lk(nk),ek(nk),ch(nh),lh(nh),eh(nh);vector<V> gk,gh;
    for(int a=0;a<W;a++){Str sa=str(XT[a]);double nt=XT[a].size();for(double&x:tr[a])x/=nt;
      auto score=[&](const V&g){double s=0;for(int i=0;i<N;i++)s+=g[i]*g[i]/N-2*hold[a][i]*g[i]/(n-nt);return s/W;};
      for(int i=0;i<nk;i++)ck[i]+=score(chords(sa,ks[i]));for(int i=0;i<nh;i++)ch[i]+=score(smooth(tr[a],H[i]));}
    for(int i=0;i<nk;i++){V o;V g=chords(st,ks[i],&o);for(int j=0;j<N;j++)lk[i]+=g[j]*g[j]/N-2*m[j]*(n*g[j]-o[j])/(n-1);ek[i]=err(g);gk.push_back(g);}
    for(int i=0;i<nh;i++){V g=smooth(m,H[i]);double h=H[i],k0=1/(h*sqrt(2*PI));for(int j=0;j<N;j++){double x=(j+.5)/N;lh[i]+=g[j]*g[j]/N-2*m[j]*(n*g[j]-k0*(1+exp(-2*x*x/h/h)+exp(-2*(1-x)*(1-x)/h/h)))/(n-1);}eh[i]=err(g);gh.push_back(g);}
    auto am=[](const V&a){return int(min_element(a.begin(),a.end())-a.begin());};
    auto fk=[&](int i){fit(gk[i],ks[i]);};auto fh=[&](int i){fit(gh[i],1000*H[i]);};
    fk(0);{int kk=lround(pow(n,2./15));fit(chords(st,kk),kk);}int a=am(ck);fk(a);fk(am(lk));fk(am(ek));fh(am(lh));int b=am(ch);fh(b);fh(am(eh));
    if(ck[a]<ch[b])fit(gk[a],1);else fit(gh[b],0);                    // last column: share of samples with the string
  }
  for(int i=0;i<K;i++){double a=S[i]/reps;printf("%d,%d,%s,%.4f,%.4f,%.4f,%.3f\n",d,n,nm[i].c_str(),a,sqrt(max(0.,S2[i]/reps-a*a)/reps),E[i]/reps,Q[i]/reps);}
}
