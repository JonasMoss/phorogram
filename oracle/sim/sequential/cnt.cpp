// number of occupied bins on data, f = 1/2 + x. ./cnt split n sec seed : greedy splitting, exact zero of the bridge in each gap is a candidate
// ./cnt look n sec seed : oracle and look-ahead with the same q=20 candidates per gap
#include <bits/stdc++.h>
using namespace std;typedef vector<double> D;double F(double x){return(x+x*x)/2;}double Fi(double u){return(-1+sqrt(1+8*u))/2;}
int n;D X;struct K{double x;int c;};
double co(K a,K b){double w=b.x-a.x,d=double(b.c-a.c)/n;if(w<1e-14)return d>0?1e9:0;double H=d/w;return H*(d-2*(F(b.x)-F(a.x)));}
void split(K a,K b,vector<K>&o){double w=b.x-a.x,c=co(a,b),be=c-1e-12/n;K s{-1,0};if(b.c-a.c<1||w<1e-12){o.push_back(b);return;}double sl=double(b.c-a.c)/n/w,g=(F(b.x)-F(a.x))/w;
 auto tr=[&](double x,int k){if(x<=a.x+1e-13||x>=b.x-1e-13)return;K m{x,k};double y=co(a,m)+co(m,b);if(y<be){be=y;s=m;}};
 double p=a.x;for(int i=a.c;i<=b.c;i++){double e=i<b.c?X[i]:b.x;tr(p,i);
  // noise bridge at x in the gap: (i-a.c)/n-(F(x)-F(a)) - (x-a)(sl-g) ; decreasing where f+sl-g>0. solve x^2/2+(1/2+sl-g)x = R
  double A=.5+sl-g,R=double(i-a.c)/n+F(a.x)+a.x*(sl-g),q=A*A+2*R;if(q>0){double z=-A+sqrt(q);if(z>p&&z<e)tr(z,i);}
  tr(e,i);p=e;}
 if(s.x<0){o.push_back(b);return;}split(a,s,o);split(s,b,o);}
int main(int c,char**v){string mo=v[1];n=atoi(v[2]);double sec=atof(v[3]);mt19937_64 g(atoi(v[4]));uniform_real_distribution<double>U;auto t0=chrono::steady_clock::now();map<string,array<double,5>>S;
 auto rec=[&](string s,const vector<K>&k){double m=0,o1=0,o2=0,l=0;for(size_t i=1;i<k.size();i++){int d=k[i].c-k[i-1].c;m+=d>0;o1+=d==1;o2+=d==2;l+=co(k[i-1],k[i]);}auto&e=S[s];e[0]++;e[1]+=m;e[2]+=m*m;e[3]+=o1;e[4]+=l+(1.5*1.5*1.5-.125)/3;};
 while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<sec){X.resize(n);for(auto&x:X)x=Fi(U(g));sort(X.begin(),X.end());
  if(mo=="split"){vector<K>o{{0,0}};split({0,0},{1,n},o);rec("splitting",o);}
  else{int q=20;vector<K>T{{0,0}};double p=0;for(int i=0;i<=n;i++){double e=i<n?X[i]:1;for(int k=1;k<=q;k++)T.push_back({p+(e-p)*k/q,i});if(i<n)T.push_back({e,i+1});p=e;}int M=T.size();
   auto opt=[&](int a,int b){int m=b-a;D V(m+1,1e18),x(m+1),d(m+1),G(m+1);vector<int>P(m+1);for(int i=0;i<=m;i++){x[i]=T[a+i].x;d[i]=double(T[a+i].c)/n;G[i]=F(x[i]);}V[0]=0;
    for(int j=1;j<=m;j++){int lo=lower_bound(x.begin(),x.begin()+j,x[j]-.4)-x.begin();double mi=1e18;const double*xx=x.data(),*dd=d.data(),*GG=G.data(),*VV=V.data();double xj=x[j],dj=d[j],Gj=G[j];
     #pragma omp simd reduction(min:mi)
     for(int i=lo;i<j;i++){double w=xj-xx[i]+1e-14,e=dj-dd[i],y=VV[i]+e/w*(e-2*(Gj-GG[i]));mi=mi<y?mi:y;}
     V[j]=mi;for(int i=j-1;i>=lo;i--){double w=xj-x[i]+1e-14,e=dj-d[i];if(V[i]+e/w*(e-2*(Gj-G[i]))<=mi+1e-13){P[j]=i;break;}}}
    vector<int>k;for(int j=m;j>0;j=P[j])k.push_back(a+j);k.push_back(a);reverse(k.begin(),k.end());return k;};
   auto ks=[&](const vector<int>&k){vector<K>o;for(int i:k)o.push_back(T[i]);return o;};rec("oracle",ks(opt(0,M-1)));
   for(int l:{2,3,4}){vector<int>k{0};int a=0;while(a<M-1){double e=T[a].x+l*pow((.5+T[a].x)/n,1./3);int b=upper_bound(T.begin(),T.end(),e,[](double u,const K&t){return u<t.x;})-T.begin()-1;b=max(b,a+1);b=min(b,M-1);a=opt(a,b)[1];k.push_back(a);}rec("look-ahead "+to_string(l),ks(k));}}}
 double I=.75*(pow(1.5,4./3)-pow(.5,4./3)),J=.6*(pow(1.5,5./3)-pow(.5,5./3)),s=pow(n,2./3);
 for(auto&[k,e]:S){double m=e[1]/e[0];printf("n=%d reps %.0f %-13s bins %.1f  /(n^(2/3) I) %.3f +- %.3f  singletons %.3f  loss %.3f\n",n,e[0],k.c_str(),m,m/s/I,sqrt((e[2]/e[0]-m*m)/e[0])/s/I,e[3]/e[1],e[4]/e[0]*s/J);}}
