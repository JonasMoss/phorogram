// The taut string as a pilot. usage: pilot density n reps seed [chords]
// With a fifth argument the smoothed pilots are replaced by chords over k bins of the string.
// Losses are scaled by n^{2/3}/int (f|f'|)^{2/3}. Limits: oracle 0.22, string 0.664.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <string>
#include <random>
#include <algorithm>
using namespace std; typedef vector<double> V;
const int N=4096; int G; const double PI=acos(-1.);
double raw(int d,double x){
  if(d==1) return 1-.9*cos(2*PI*x);                       // one peak
  if(d==2) return 1-.8*cos(4*PI*x);                       // two peaks
  auto g=[](double x,double m,double s){return exp(-.5*pow((x-m)/s,2))/s/sqrt(2*PI);};
  return .2+.5*g(x,.3,.1)+.3*g(x,.7,.04);                 // uneven peaks
}
V Ft; double Z,If2; const int M=1<<17;
double F(double x){double u=x*M;int i=min(M-1,(int)u);return Ft[i]+(u-i)*(Ft[i+1]-Ft[i]);}
V smooth(const V&m,double h){                             // cell averages, Gaussian kernel, reflection at 0 and 1
  int R=ceil(5*h*N);V w(R+1),o(N);double s=0;for(int i=0;i<=R;i++){w[i]=exp(-.5*pow(i/(h*N),2));s+=i?2*w[i]:w[i];}
  for(int i=0;i<N;i++){double a=0;for(int k=-R;k<=R;k++){int j=i+k;while(j<0||j>=N)j=j<0?-1-j:2*N-1-j;a+=w[abs(k)]*m[j];}o[i]=a/s*N;}
  return o;}
double fitloss(const V&C,const V&P,const V&T){            // best grid histogram for the pilot with cumulative P, true loss
  static V B;static vector<int> A;B.assign(G+1,1e18);A.assign(G+1,0);B[0]=0;
  for(int j=1;j<=G;j++)for(int i=0;i<j;i++){double m=C[j]-C[i],c=B[i]+m*(m-2*(P[j]-P[i]))*G/(j-i);if(c<B[j]){B[j]=c;A[j]=i;}}
  double L=If2;for(int j=G;j;j=A[j]){int i=A[j];double m=C[j]-C[i];L+=m*(m-2*(T[j]-T[i]))*G/(j-i);}return L;}
int main(int c,char**v){
  bool ch=c>5;vector<int> ks={1,2,3,4,6,8,12,16};int d=atoi(v[1]),n=atoi(v[2]),reps=atoi(v[3]);mt19937_64 r(atoi(v[4])+1000*d+n);uniform_real_distribution<double>U;
  G=n<5000?1024:2048;int q=N/G;
  Ft.assign(M+1,0);for(int i=0;i<M;i++)Ft[i+1]=Ft[i]+raw(d,(i+.5)/M)/M;Z=Ft[M];for(double&x:Ft)x/=Z;
  double A=0;If2=0;for(int i=0;i<M;i++){double f=(Ft[i+1]-Ft[i])*M;If2+=f*f/M;double g=(raw(d,(i+1.)/M)-raw(d,(double)i/M))*M/Z;A+=pow(f*fabs(g),2./3)/M;}
  double sc=pow(n,2./3)/A;V T(G+1),fc(N);for(int i=0;i<=G;i++)T[i]=F((double)i/G);for(int i=0;i<N;i++)fc[i]=(F((i+1.)/N)-F((double)i/N))*N;
  V H={.01,.015,.022,.033,.05,.075,.11};int nh=H.size();
  vector<string> nm={"oracle","string","pilot=string","pilot=polygon"};
  if(ch)for(int k:ks)nm.push_back("chords over "+to_string(k));
  if(ch)for(int k:ks)nm.push_back("chords over "+to_string(k)+" stopping at peaks");
  else for(auto s:{"smoothed string","kernel"}){for(double h:H){char b[60];sprintf(b,"%s h=%.3f",s,h);nm.push_back(b);}nm.push_back(string(s)+" h by CV");}
  int K=nm.size();V S(K),S2(K),E(K);
  for(int rep=0;rep<reps;rep++){
    V X(n);for(double&x:X){double u=U(r);int i=upper_bound(Ft.begin(),Ft.end(),u)-Ft.begin()-1;i=min(i,M-1);x=(i+(u-Ft[i])/(Ft[i+1]-Ft[i]))/M;}
    sort(X.begin(),X.end());
    V m(N),C(G+1);for(double x:X)m[min(N-1,(int)(x*N))]+=1./n;for(int i=0;i<N;i++)C[i/q+1]+=m[i];for(int i=0;i<G;i++)C[i+1]+=C[i];
    // taut string, tube n^{-1/2}; bins at its knots with the observed shares
    double e=1/sqrt(n);int mm=n+2;V t(mm),lo(mm),up(mm);t[mm-1]=lo[mm-1]=up[mm-1]=1;
    for(int i=0;i<n;i++){t[i+1]=X[i];up[i+1]=(double)i/n+e;lo[i+1]=(i+1.)/n-e;}
    V kx={0},ky={0};vector<int> sd={0};int k=0;double y=0;
    while(k<mm-1){double L=-1e300,Up=1e300;int iL=k,iU=k,i=k,s;
      for(;;){i++;double D=t[i]-t[k],a=(lo[i]-y)/D,b=(up[i]-y)/D;
        if(a>Up){k=iU;y=up[k];s=1;break;} if(b<L){k=iL;y=lo[k];s=-1;break;}
        if(a>=L){L=a;iL=i;} if(b<=Up){Up=b;iU=i;} if(i==mm-1){k=i;y=1;s=0;break;}}
      kx.push_back(t[k]);sd.push_back(s);ky.push_back(s==1?(k-1.)/n:s==-1?(double)k/n:1.);}
    int J=kx.size()-1;V ht(J);double Ls=If2;for(int j=0;j<J;j++){double l=kx[j+1]-kx[j],p=ky[j+1]-ky[j];ht[j]=p/l;Ls+=p*(p-2*(F(kx[j+1])-F(kx[j])))/l;}
    V sm(N),pg(N);
    auto cum=[&](double x){int j=upper_bound(kx.begin(),kx.end(),x)-kx.begin()-1;j=min(j,J-1);return ky[j]+(x-kx[j])*ht[j];};
    double pv=0;for(int i=0;i<N;i++){double z=cum((i+1.)/N);sm[i]=z-pv;pv=z;}
    for(int i=0,j=0;i<N;i++){double x=(i+.5)/N;auto mid=[&](int j){return (kx[j]+kx[j+1])/2;};while(j<J&&mid(j)<x)j++;
      pg[i]=j==0?ht[0]:j==J?ht[J-1]:ht[j-1]+(ht[j]-ht[j-1])*(x-mid(j-1))/(mid(j)-mid(j-1));}
    int w=0;auto rec=[&](double L,double er){S[w]+=L*sc;S2[w]+=L*sc*L*sc;E[w]+=er*sc;w++;};
    auto pilot=[&](const V&g){V P(G+1);double er=0;for(int i=0;i<N;i++){P[i/q+1]+=g[i]/N;er+=pow(g[i]-fc[i],2)/N;}for(int i=0;i<G;i++)P[i+1]+=P[i];
      double L=fitloss(C,P,T);rec(L,er);return make_pair(L,er);};
    rec(fitloss(C,T,T),0);rec(Ls,Ls);V sh(sm);for(double&x:sh)x*=N;pilot(sh);pilot(pg);
    // stretches of bins without a change of direction. Neighbouring stretches share the bin at the peak or dip.
    if(ch){for(int stop=0;stop<2;stop++)for(int k:ks){V X1,Y1,g(N);int from=0;
      for(int z=0;z<J;z++)if(z==J-1||(stop&&sd[z]*sd[z+1]==-1)){int to=z+1;for(int e=from+1;e<to+k;e++){int a=max(from,e-k),b=min(to,e);double mid=(kx[a]+kx[b])/2;
          if(X1.size()&&mid<=X1.back())continue;X1.push_back(mid);Y1.push_back((ky[b]-ky[a])/(kx[b]-kx[a]));}from=z;}
      size_t j=0;for(int i=0;i<N;i++){double x=(i+.5)/N;while(j<X1.size()&&X1[j]<x)j++;g[i]=j==0?Y1[0]:j==X1.size()?Y1.back():Y1[j-1]+(Y1[j]-Y1[j-1])*(x-X1[j-1])/(X1[j]-X1[j-1]);}
      pilot(g);}continue;}
    vector<V> kg;double bc=1e300;int bh=0;
    for(int a=0;a<nh;a++){kg.push_back(smooth(m,H[a]));double h=H[a],s=0,k0=1/(h*sqrt(2*PI));
      for(int i=0;i<N;i++){double x=(i+.5)/N,self=k0*(1+exp(-2*x*x/h/h)+exp(-2*(1-x)*(1-x)/h/h));s+=kg[a][i]*kg[a][i]/N-2*m[i]*(n*kg[a][i]-self)/(n-1);}
      if(s<bc){bc=s;bh=a;}}
    pair<double,double> z;for(int a=0;a<nh;a++){auto p=pilot(smooth(sm,H[a]));if(a==bh)z=p;}rec(z.first,z.second);
    for(int a=0;a<nh;a++){auto p=pilot(kg[a]);if(a==bh)z=p;}rec(z.first,z.second);
  }
  for(int i=0;i<K;i++){double a=S[i]/reps;printf("%d,%d,%s,%.3f,%.3f,%.3f\n",d,n,nm[i].c_str(),a,sqrt(max(0.,S2[i]/reps-a*a)/reps),E[i]/reps);}
}
