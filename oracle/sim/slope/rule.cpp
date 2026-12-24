// Real samples on [0,1]. Histograms on a grid of G cells minimizing |H-g|^2. Only g' matters.
#include <bits/stdc++.h>
using namespace std; typedef vector<double> V;
int main(int c,char**v){string dn=v[1];int n=atof(v[2]),G=atoi(v[3]),R=atoi(v[4]);mt19937_64 g(atoi(v[5]));uniform_real_distribution<double>U;
 V X={0,.2,.35,.7,1},Y={.3,1.8,.6,1.6,.4};double ar=0;for(int i=0;i<4;i++)ar+=(X[i+1]-X[i])*(Y[i]+Y[i+1])/2;for(auto&y:Y)y/=ar;
 auto f=[&](double x){if(dn=="cosine")return 1+.8*cos(2*M_PI*x);int i=0;while(i<3&&x>X[i+1])i++;return Y[i]+(Y[i+1]-Y[i])/(X[i+1]-X[i])*(x-X[i]);};
 double T=cbrt(n),d=1./G;V F(G+1,0.),sl(G);double n2=0,I=0;for(int i=0;i<G;i++){double a=f(i*d),m=f((i+.5)*d),b=f((i+1)*d);F[i+1]=F[i]+d*(a+4*m+b)/6;n2+=d*(a*a+4*m*m+b*b)/6;sl[i]=(b-a)/d;I+=d*pow(m*fabs(sl[i]),2./3);}
 vector<string> nm;map<string,pair<double,double>>S;map<string,double>B;double os=0;map<string,double>cr;
 for(int q=0;q<R;q++){V N(G+1,0.),M1(G+1,0.);vector<int>k(G,0);for(int i=0;i<n;){double x=U(g);if(U(g)*2.2<f(x)){k[min(G-1,(int)(x*G))]++;i++;}}
  for(int i=0;i<G;i++){N[i+1]=N[i]+k[i]/(double)n;M1[i+1]=M1[i]+k[i]*(i+.5)*d/(double)n;}
  auto fit=[&](const V&s,double cap){V a(G+1,0.),Ga(G+1,0.);for(int i=0;i<G;i++){a[i+1]=a[i]+s[i]*d;Ga[i+1]=Ga[i]+d*(a[i]+a[i+1])/2;}
   int W=max(1,min(G,(int)(cap*G)));V O(G+1,1e300);vector<int>p(G+1);O[0]=0;
   for(int j=1;j<=G;j++){double b=1e300;for(int i=max(0,j-W);i<j;i++){double h=(N[j]-N[i])/((j-i)*d);double z=O[i]+h*(N[j]-N[i])-2*h*(Ga[j]-Ga[i]);b=min(b,z);O[j]=b;}
     for(int i=max(0,j-W);i<j;i++){double h=(N[j]-N[i])/((j-i)*d);if(O[i]+h*(N[j]-N[i])-2*h*(Ga[j]-Ga[i])<=b+1e-14){p[j]=i;break;}}}
   double L=n2;int m=0;for(int j=G;j>0;j=p[j]){double h=(N[j]-N[p[j]])/((j-p[j])*d);L+=h*(N[j]-N[p[j]])-2*h*(F[j]-F[p[j]]);m++;}return make_pair(L,(double)m);};
  double cap0=min(1.,12/T);vector<pair<string,pair<double,double>>>res;
  auto put=[&](string s,pair<double,double>x){res.push_back({s,x});};
  put("oracle",fit(sl,cap0));
  V s(G);for(int i=0;i<G;i++)s[i]=1000*sl[i];put("sign only (slope x1000)",fit(s,cap0));
  // rule of Theorem 3 with Lambda=infinity started and stopped at the cosine series
  {int K=T+1e-9,mh=1;double cum=0,best=1e300;V cc(K+1);for(int j=1;j<=K;j++){double a=0,b=0;for(int i=0;i<G;i++)if(k[i]){double z=sqrt(2.)*cos(M_PI*j*(i+.5)*d);a+=k[i]*z;b+=k[i]*z*z;}cc[j]=a/n;cum+=(a*a-b)/(n*(n-1.));if(j/(double)n-cum<best){best=j/(double)n-cum;mh=j;}}
   fill(s.begin(),s.end(),0.);for(int j=1;j<=mh;j++)for(int i=0;i<G;i++)s[i]-=cc[j]*sqrt(2.)*M_PI*j*sin(M_PI*j*(i+.5)*d);put("cosine pilot, U-stat m",fit(s,pow(T/mh,.25)/T));put("cosine pilot, no cap",fit(s,cap0));}
  // window with a fixed number of nominal knots <=> slope is z standard errors from zero
  for(double z:{4.,6.,8.,11.}){for(int i=0;i<G;i++){double bz=-1,bs=0;for(double w=1/T;;w*=1.15){if(w>1)w=1;int m=max(2,(int)(w*G));int a=min(max(0,i+1-m/2),G-m),b=a+m;double ww=m*d,p=N[b]-N[a],mm=M1[b]-M1[a]-p*(a+b)/2*d,ss=12*mm/(ww*ww*ww),se=sqrt(12*max(p/ww,1./n)/(n*ww*ww*ww));double t=fabs(ss)/se;if(t>bz){bz=t;bs=ss;}if(t>=z||w>=1)break;}s[i]=bs;}
   put("knot-count window z="+to_string((int)z),fit(s,cap0));}
  for(auto&r:res){auto&x=S[r.first];if(!q)nm.push_back(r.first);x.first+=r.second.first;x.second+=r.second.first*r.second.first;B[r.first]+=r.second.second;cr[r.first]+=r.second.first*res[0].second.first;}}
 double o=S["oracle"].first/R,oo=S["oracle"].second/R;for(auto&s:nm){double m=S[s].first/R,r=m/o,var=S[s].second/R-2*r*cr[s]/R+r*r*oo;printf("%s n=%d %-26s scaled %.3f ratio %.3f (%.3f) bins %.1f\n",dn.c_str(),n,s.c_str(),m*T*T/I,r,sqrt(max(0.,var)/R)/o,B[s]/R);}
}
