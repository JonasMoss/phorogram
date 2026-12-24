// Rules for histograms on the same samples from densities on [0,1]. Every fit is a shortest path on a grid of G cells.
#include <bits/stdc++.h>
using namespace std; typedef vector<double> V;const int Z=65536;
int main(int c,char**v){string dn=v[1];int n=atof(v[2]),G=atoi(v[3]),R=atoi(v[4]);string dir=v[5];mt19937_64 g(hash<string>{}(dn)+n);uniform_real_distribution<double>U;
 auto ga=[](double x,double m,double s){return exp(-.5*pow((x-m)/s,2))/s;};
 V X={0,.2,.35,.7,1},Y={.3,1.8,.6,1.6,.4};
 auto f0=[&](double x)->double{if(dn=="linear")return 2*x;if(dn=="exponential")return exp(-5*x);if(dn=="normal")return ga(x,.5,.15);if(dn=="laplace")return exp(-fabs(x-.5)/.1);if(dn=="cosine")return 1+.8*cos(2*M_PI*x);if(dn=="wave")return 1+.8*cos(4*M_PI*x);if(dn=="bimodal")return .6*ga(x,.3,.12)+.4*ga(x,.72,.05);
  int i=0;while(i<3&&x>X[i+1])i++;return Y[i]+(Y[i+1]-Y[i])/(X[i+1]-X[i])*(x-X[i]);};
 V C(Z+1,0.);for(int i=0;i<Z;i++)C[i+1]=C[i]+(f0((double)i/Z)+4*f0((i+.5)/Z)+f0((i+1.)/Z))/6/Z;double tot=C[Z],n2=0;for(auto&x:C)x/=tot;for(int i=0;i<Z;i++){double a=f0((double)i/Z)/tot,m=f0((i+.5)/Z)/tot,b=f0((i+1.)/Z)/tot;n2+=(a*a+4*m*m+b*b)/6/Z;}
 string base=dir+"/"+dn+"_"+to_string(n);{ofstream o(base+".cdf",ios::binary);o.write((char*)C.data(),8*(Z+1));o.write((char*)&n2,8);}ofstream sx(base+".x",ios::binary);
 double T=cbrt(n),d=1./G;V F(G+1);for(int i=0;i<=G;i++)F[i]=C[i*(Z/G)];ofstream out(base+".csv");
 for(int q=0;q<R;q++){V N(G+1,0.),x(n);vector<int>k(G,0);for(auto&y:x){double u=U(g);int i=upper_bound(C.begin(),C.end(),u)-C.begin()-1;i=min(i,Z-1);y=min((i+(u-C[i])/(C[i+1]-C[i]))/Z,1-1e-12);k[(int)(y*G)]++;}sx.write((char*)x.data(),8*n);
  for(int i=0;i<G;i++)N[i+1]=N[i]+k[i]/(double)n;
  // minimize a int H^2 - 2 b int H g, P = integral of g
  V O(G+1),pen;vector<int>p(G+1);V inv(G+1);for(int i=1;i<=G;i++)inv[i]=1/(i*d);double crit;
  auto fit=[&](const V&P,double cap,double a=1,double b=1){int W=max(1,min(G,(int)(cap*G)));O[0]=0;for(int j=1;j<=G;j++){double m=1e300,Nj=N[j],Pj=P[j];int lo=max(0,j-W);for(int i=lo;i<j;i++){double D=Nj-N[i],z=O[i]+D*inv[j-i]*(a*D-2*b*(Pj-P[i]));m=min(m,z);}O[j]=m;for(int i=lo;i<j;i++){double D=Nj-N[i],z=O[i]+D*inv[j-i]*(a*D-2*b*(Pj-P[i]));if(z<=m+1e-13){p[j]=i;break;}}}
   crit=O[G];vector<int>e{G};while(e.back()>0)e.push_back(p[e.back()]);reverse(e.begin(),e.end());return e;};
  auto loss=[&](const vector<int>&e){double L=n2;for(size_t i=1;i<e.size();i++){double D=N[e[i]]-N[e[i-1]],h=D*inv[e[i]-e[i-1]];L+=h*D-2*h*(F[e[i]]-F[e[i-1]]);}return L;};
  auto put=[&](string s,const vector<int>&e){out<<dn<<","<<n<<","<<q<<","<<s<<","<<loss(e)*T*T<<","<<e.size()-1<<"\n";};
  double cap=min(1.,12/T);put("oracle",fit(F,cap));
  // cosine coefficients on the grid cells
  int K=T+1e-9;V cc(K+1,0.),uk(K+1,0.),vk(K+1,0.);for(int j=1;j<=K;j++){double a=0,b=0;for(int i=0;i<G;i++)if(k[i]){double z=sqrt(2.)*cos(M_PI*j*(i+.5)*d);a+=k[i]*z;b+=k[i]*z*z;}cc[j]=a/n;uk[j]=(a*a-b)/(n*(n-1.));vk[j]=b/n;}
  auto cosP=[&](const V&a,int m,double st){V P(G+1);for(int i=0;i<=G;i++){double z=i*d,y=z;for(int j=1;j<=m;j++)y+=st*a[j]*sqrt(2.)*sin(M_PI*j*z)/(M_PI*j);P[i]=y;}return P;};
  int m1=1,m2=1;{double b1=1e300,b2=1e300,s1=0,s2=0;for(int j=1;j<=K;j++){s1+=1./n-uk[j];s2+=M_PI*M_PI*j*j*(vk[j]/n-uk[j]);if(s1<b1)b1=s1,m1=j;if(s2<b2)b2=s2,m2=j;}}
  put("cosine pilot (level)",fit(cosP(cc,m1,1),cap));put("cosine pilot (slope)",fit(cosP(cc,m2,1),cap));
  {int m=pow(n,1./9)+1e-9,M=pow(n,.375)+1e-9;double w=0;for(int j=m+1;j<=M;j++){double a=0,b=0;for(int i=0;i<G;i++)if(k[i]){double z=sqrt(2.)*cos(M_PI*j*(i+.5)*d);a+=k[i]*z;b+=k[i]*z*z;}w+=M_PI*M_PI*j*j*(a*a-b)/(n*(n-1.));}double be=max(1.,pow(max(w,0.)+pow(n,-1/32.),-1/8.));put("Theorem 2 literally",fit(cosP(cc,m,1),min(1.,be/T)));}
  // penalized rule: Theorem 3, alternating from the cosine series
  {double be=T/m1,Lam=4*be,cp=pow(be,.25)/T,old=1e300;V a=cc;vector<int>best;for(int it=0;it<30;it++){auto e=fit(cosP(a,m1,1),cp,Lam-1,Lam);double E=0;V b(m1+1,0.);for(size_t i=1;i<e.size();i++){double D=N[e[i]]-N[e[i-1]],h=D*inv[e[i]-e[i-1]];E+=h*D;for(int j=1;j<=m1;j++)b[j]+=h*sqrt(2.)*(sin(M_PI*j*e[i]*d)-sin(M_PI*j*e[i-1]*d))/(M_PI*j);}double s=0;for(int j=1;j<=m1;j++)s+=b[j]*b[j];double cr=-E+Lam*(E-1-s);if(cr>=old-1e-12)break;old=cr;best=e;a=b;}put("penalized",best);}
  // continuous linear spline, pieces by leave-one-out
  {double bs=1e300;V P,Pst;for(int r:{1,2,3,4,6,8,12,16,24,32,48}){if(r>T)break;int s=r+1;vector<V>M(s,V(2*s,0.));V b(s,0.);auto hat=[&](int i,int&B,double&u){double z=(i+.5)/G*r;B=min(r-1,(int)z);u=z-B;};
    for(int i=0;i<G;i++){int B;double u;hat(i,B,u);double w[2]={1-u,u};for(int x=0;x<2;x++){for(int y=0;y<2;y++)M[B+x][B+y]+=w[x]*w[y]*d;b[B+x]+=w[x]*k[i]/(double)n;}}
    for(int i=0;i<s;i++)M[i][s+i]=1;for(int i=0;i<s;i++){double pv=M[i][i];for(auto&y:M[i])y/=pv;for(int j=0;j<s;j++)if(j!=i){double h=M[j][i];if(h)for(int l=0;l<2*s;l++)M[j][l]-=h*M[i][l];}}
    V a(s,0.);double nb=0,dg=0;for(int i=0;i<s;i++){for(int j=0;j<s;j++)a[i]+=M[i][s+j]*b[j];nb+=a[i]*b[i];}
    for(int i=0;i<G;i++)if(k[i]){int B;double u;hat(i,B,u);dg+=k[i]*((1-u)*(1-u)*M[B][s+B]+2*u*(1-u)*M[B][s+B+1]+u*u*M[B+1][s+B+1]);}
    double cv=nb-2*(n*(double)n*nb-dg)/(n*(n-1.));if(cv<bs){bs=cv;P.assign(G+1,0.);for(int i=0;i<G;i++){int B;double u;hat(i,B,u);P[i+1]=P[i]+d*((1-u)*a[B]+u*a[B+1]);}}}
   put("spline",fit(P,cap));Pst=P;for(auto&y:Pst)y*=1.15;put("spline, slope x1.15",fit(Pst,cap));}
  // taut string on the grid, tube n^{-1/2}
  {double ep=1/sqrt(n);vector<int>e{0};double y0=0;int s=0;while(s<G){double L=-1e300,H=1e300;int iL=s,iH=s;bool cut=false;for(int j=s+1;j<=G;j++){double lo=N[j]-ep,hi=N[j]+ep;if(j==G)lo=hi=1;double a=(lo-y0)/(j-s),b=(hi-y0)/(j-s);if(a>H){s=iH;y0=N[s]+ep;cut=true;break;}if(b<L){s=iL;y0=N[s]-ep;cut=true;break;}if(a>=L){L=a;iL=j;}if(b<=H){H=b;iH=j;}}if(!cut)s=G;e.push_back(s);}put("taut string",e);}
 }}
