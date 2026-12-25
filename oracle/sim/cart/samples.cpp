// CART on samples: grown on empirical masses by the empirical gain in squared error, pruned with a penalty per bin.
// ./samples density n reps seed minobs    density 0: f=2x, 1: one peak, 2: two peaks (as sim/stringpilot).
// Cuts on a grid of G cells, every bin keeps >= minobs observations. Penalties: "flat" lambda/n (classical, times the
// mean height 1), "height" lambda*(height)/n. Output: density,n,minobs,method,parameter,loss*n^{2/3}/int(f|f'|)^{2/3},se,bins
#include <bits/stdc++.h>
using namespace std; typedef vector<double> V; const int M=1<<17; int G,mo; const double PI=acos(-1.);
double raw(int d,double x){return d==0?x:d==1?1-.9*cos(2*PI*x):1-.8*cos(4*PI*x);}
struct Node{int a,b,l,r;}; struct Tree{vector<Node> t;const vector<int>*C;double n;
  double mass(int a,int b)const{return ((*C)[b]-(*C)[a])/n;}
  double emp(int a,int b)const{double m=mass(a,b);return -m*m*G/(b-a);}
  int grow(int a,int b){int i=t.size();t.push_back({a,b,-1,-1});const auto&c=*C;double k=b-a,D=c[b]-c[a],bs=-1;int cut=-1;
    for(int j=a+1;j<b;j++){int m=c[j]-c[a];if(m<mo)continue;if(c[b]-c[j]<mo)break;double p=(j-a)/k,T=m-p*D,s=T*T/(p*(1-p));if(s>bs)bs=s,cut=j;}
    if(cut>0){int x=grow(a,cut);t[i].l=x;x=grow(cut,b);t[i].r=x;}return i;}
  template<class A>vector<int> prune(A cost)const{int m=t.size();V B(m);vector<char>k(m,0);for(int i=m-1;i>=0;i--){B[i]=cost(t[i].a,t[i].b);if(t[i].l>=0&&B[t[i].l]+B[t[i].r]<B[i]){B[i]=B[t[i].l]+B[t[i].r];k[i]=1;}}
    vector<int> e{0};function<void(int)> f=[&](int i){if(k[i]){f(t[i].l);f(t[i].r);}else e.push_back(t[i].b);};f(0);return e;}
  vector<int> stop(double lam)const{vector<int> e{0};function<void(int)> f=[&](int i){auto&x=t[i];double h=mass(x.a,x.b)*G/(x.b-x.a);
      if(x.l>=0&&emp(x.a,x.b)-emp(x.a,t[x.l].b)-emp(t[x.l].b,x.b)>lam*h/n){f(x.l);f(x.r);}else e.push_back(x.b);};f(0);return e;}};
int main(int c,char**v){int d=atoi(v[1]),n=atoi(v[2]),R=atoi(v[3]);mt19937_64 r(atoi(v[4])+1000*d+n);mo=atoi(v[5]);uniform_real_distribution<double>U;G=n<5000?1024:n<50000?2048:4096;
  V Ft(M+1,0.);for(int i=0;i<M;i++)Ft[i+1]=Ft[i]+raw(d,(i+.5)/M)/M;double Z=Ft[M];for(double&x:Ft)x/=Z;double A=0,I2=0;
  for(int i=0;i<M;i++){double f=(Ft[i+1]-Ft[i])*M,g=(raw(d,(i+1.)/M)-raw(d,(double)i/M))*M/Z;I2+=f*f/M;A+=pow(f*fabs(g),2./3)/M;}double sc=pow(n,2./3)/A;
  V F(G+1);for(int i=0;i<=G;i++)F[i]=Ft[(long)i*M/G];V Ls={1,2,3,4,5,6,8,10,13,17,22};int K=Ls.size();const int W=10;
  map<string,array<double,3>> o;vector<string> ord;
  for(int q=0;q<R;q++){vector<vector<int>> H(W,vector<int>(G+1,0));vector<int> C(G+1,0);for(int i=0;i<n;i++){double u=U(r);int j=upper_bound(Ft.begin(),Ft.end(),u)-Ft.begin()-1;j=min(j,M-1);double x=(j+(u-Ft[j])/(Ft[j+1]-Ft[j]))/M;int b=min(G-1,(int)(x*G));H[i%W][b+1]++;C[b+1]++;}
    for(int i=0;i<G;i++){C[i+1]+=C[i];for(auto&h:H)h[i+1]+=h[i];}
    auto put=[&](string s,const vector<int>&e){double L=I2;for(size_t i=1;i<e.size();i++){double m=(C[e[i]]-C[e[i-1]])/(double)n;L+=m*(m-2*(F[e[i]]-F[e[i-1]]))*G/(e[i]-e[i-1]);}L*=sc;if(!o.count(s))ord.push_back(s);auto&a=o[s];a[0]+=L;a[1]+=L*L;a[2]+=e.size()-1;};
    {V B(G+1,1e18);vector<int>P(G+1,0);B[0]=0;for(int j=1;j<=G;j++)for(int i=0;i<j;i++){double m=(C[j]-C[i])/(double)n,b=B[i]+m*(m-2*(F[j]-F[i]))*G/(j-i);if(b<B[j])B[j]=b,P[j]=i;}vector<int>e{G};while(e.back())e.push_back(P[e.back()]);reverse(e.begin(),e.end());put("free,0",e);}
    Tree T{{},&C,(double)n};T.grow(0,G);
    put("subtree,0",T.prune([&](int a,int b){double m=T.mass(a,b);return m*(m-2*(F[b]-F[a]))*G/(b-a);}));
    auto pen=[](const Tree&t,double l,bool hs){double s=l/t.n;return t.prune([&](int a,int b){return t.emp(a,b)+s*(hs?t.mass(a,b)*G/(b-a):1);});};
    V cv[3];for(auto&x:cv)x.assign(K,0);
    for(auto&h:H){vector<int> D(G+1);for(int i=0;i<=G;i++)D[i]=C[i]-h[i];Tree t{{},&D,(double)D[G]};t.grow(0,G);
      for(int w=0;w<3;w++)for(int k=0;k<K;k++){auto e=w==2?t.stop(Ls[k]):pen(t,Ls[k],w);double s=0;for(size_t i=1;i<e.size();i++){double m=t.mass(e[i-1],e[i]),g=G/(double)(e[i]-e[i-1]);s+=m*m*g-2*m*g*(h[e[i]]-h[e[i-1]])/h[G];}cv[w][k]+=s;}}
    const char*nm[]={"prune flat","prune height","stop height"};
    for(int w=0;w<3;w++){auto f=[&](int k){return w==2?T.stop(Ls[k]):pen(T,Ls[k],w);};for(int k=0;k<K;k++){ostringstream s;s<<nm[w]<<","<<Ls[k];put(s.str(),f(k));}
      put(string(nm[w])+" by 10-fold,0",f(min_element(cv[w].begin(),cv[w].end())-cv[w].begin()));}}
  for(auto&s:ord){auto a=o[s];double m=a[0]/R;printf("%d,%d,%d,%s,%.4f,%.4f,%.1f\n",d,n,mo,s.c_str(),m,sqrt(max(0.,a[1]/R-m*m)/R),a[2]/R);}}
