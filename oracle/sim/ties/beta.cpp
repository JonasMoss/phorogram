// Beta(a,b), bins on [0,1]: share of samples whose optimal histogram has a free cut. See oracle/notes/free-cuts.md, sections 5 and 6.
// Dynamic programming on a grid with the observations, then missing meetings are inserted and all knots are polished.
// A free cut is a meeting at which f has the same mean on both sides (tolerance 1e-8).
// Usage: beta a b n samples.  -1 < b < 0: solve F(-b) = -b for the second parameter instead.
// -2 < b < -1 (needs a > 1): solve x*(a,.) = -b-1, the relative crossing on the best one-bin interval [l,r].
// Build: g++ -O3 -march=native -fno-math-errno -o beta beta.cpp
#include <bits/stdc++.h>
using namespace std; double A_,B_,lB;
double cf(double a,double b,double x){double c=1,d=1-(a+b)*x/(a+1);if(fabs(d)<1e-300)d=1e-300;d=1/d;double h=d;for(int m=1;m<500;m++){double m2=2*m,aa=m*(b-m)*x/((a+m2-1)*(a+m2));d=1+aa*d;c=1+aa/c;d=1/d;h*=d*c;aa=-(a+m)*(a+b+m)*x/((a+m2)*(a+m2+1));d=1+aa*d;c=1+aa/c;d=1/d;double e=d*c;h*=e;if(fabs(e-1)<1e-15)break;}return h;}
double F(double x){if(x<=0)return 0;if(x>=1)return 1;double bt=exp(A_*log(x)+B_*log1p(-x)-lB);return x<(A_+1)/(A_+B_+2)?bt*cf(A_,B_,x)/A_:1-bt*cf(B_,A_,1-x)/B_;}
double f(double x){return exp((A_-1)*log(x)+(B_-1)*log1p(-x)-lB);}
double Q(double u){double l=0,h=1;for(int k=0;k<52;k++){double m=(l+h)/2;(F(m)<u?l:h)=m;}return l;}
int main(int a,char**v){A_=atof(v[1]);double b0=atof(v[2]);int n=atoi(v[3]),R=atoi(v[4]);
 auto setb=[&](double b){B_=b;lB=lgamma(A_)+lgamma(B_)-lgamma(A_+B_);};
 if(b0<-1){double rr=-b0-1;auto cr=[&](double b){setb(b);auto sol=[&](){double l=1e-6,h=1-1e-6;double md=(A_-1)/(A_+B_-2);for(int it=0;it<200;it++){double P=F(h)-F(l),w=h-l,tg=P/w-1/(2*w);double x=1e-15,y=md;for(int k=0;k<60;k++){double m=(x+y)/2;(f(m)<tg?x:y)=m;}double nl=x;x=md;y=1-1e-15;for(int k=0;k<60;k++){double m=(x+y)/2;(f(m)>tg?x:y)=m;}double nh=x;l=(l+nl)/2;h=(h+nh)/2;}return make_pair(l,h);};auto e=sol();double l=e.first,h=e.second;double x=l+rr*(h-l);return F(x)-F(l)-rr*(F(h)-F(l));};double l=A_,h=A_*8;double s0=cr(h);for(int k=0;k<50;k++){double m=(l+h)/2;(cr(m)*s0>0?h:l)=m;}setb((l+h)/2);}
 else if(b0<0){double r=-b0;double l=A_>1?1.0001:0.51,h=A_>1?60:0.99999;setb(l);double s=F(r)-r;for(int k=0;k<60;k++){setb((l+h)/2);((F(r)-r)*s>0?l:h)=(l+h)/2;}}else setb(b0);
 vector<double>gx;for(int i=0;i<=300;i++)gx.push_back(i/300.);for(double z=1./600;z>1e-13;z/=2.5){gx.push_back(z);gx.push_back(1-z);}sort(gx.begin(),gx.end());int G=gx.size()-1;vector<double>gF(G+1);for(int i=0;i<=G;i++)gF[i]=F(gx[i]);
 mt19937_64 g(5+n+(long)(1000*A_+77*B_));uniform_real_distribution<double>U;long tie=0,fl=0,ext=0;double sm=0;long eqA=0;
 for(int r=0;r<R;r++){vector<double>X(n+2);for(int i=1;i<=n;i++)X[i]=Q(U(g));X[0]=0;X[n+1]=1;sort(X.begin()+1,X.end()-1);
  struct T{double t,P;int c;};vector<T>p;int gi=0;for(int i=0;i<=n;i++){if(i)p.push_back({X[i],F(X[i]),i});while(gi<=G&&gx[gi]<X[i+1]){p.push_back({gx[gi],gF[gi],i});gi++;}if(i<n)p.push_back({X[i+1],F(X[i+1]),i});}
  p.push_back({1,1,n});int N=p.size();vector<double>L(N,1e9);vector<int>pr(N);L[0]=0;
  for(int j=1;j<N;j++)for(int i=0;i<j;i++){double h=p[j].t-p[i].t;if(h<1e-14)continue;double q=(double)(p[j].c-p[i].c)/n,w=L[i]+(q*q-2*q*(p[j].P-p[i].P))/h;if(w<L[j])L[j]=w,pr[j]=i;}
  vector<double>t;vector<int>c;for(int j=N-1;;j=pr[j]){t.push_back(p[j].t);c.push_back(p[j].c);if(!j)break;}reverse(t.begin(),t.end());reverse(c.begin(),c.end());
  auto polish=[&](){for(int it=0;it<400;it++){double mx=0;for(size_t k=1;k+1<t.size();k++){double lo=X[c[k]],hi=X[c[k]+1];lo=max(lo,t[k-1]+1e-15);hi=min(hi,t[k+1]-1e-15);
      auto ph=[&](double s){double h1=s-t[k-1],h2=t[k+1]-s,H1=(double)(c[k]-c[k-1])/n/h1,H2=(double)(c[k+1]-c[k])/n/h2,fs=f(min(max(s,1e-14),1-1e-14)),Fs=F(s);return (H2*H2-2*H2*(F(t[k+1])-Fs)/h2+2*H2*fs)-(H1*H1-2*H1*(Fs-F(t[k-1]))/h1+2*H1*fs);};
      // local minimum: phi increasing through 0
      double s=t[k],d=1e-4*min(s,1-s);double p0=ph(s),dp=(ph(min(s+d,hi))-ph(max(s-d,lo)))/(min(s+d,hi)-max(s-d,lo));double ns;if(dp>1e-9)ns=s-p0/dp;else ns=s-(p0>0?1:-1)*1e-3;ns=min(max(ns,max(lo,s-.02)),min(hi,s+.02));mx=max(mx,fabs(ns-s));t[k]=ns;}
     if(mx<1e-13)break;}};
  auto scan=[&](double tol){int m=0;// balanced meetings (as knots or not), and unbalanced interior ones
    vector<double>u;vector<int>uc;size_t k0=0;for(size_t k=1;k+1<t.size();k++){ } 
    for(size_t k=1;k<t.size();k++){int cc=c[k]-c[k-1];double h=t[k]-t[k-1],P=F(t[k])-F(t[k-1]);for(int j=1;j<cc;j++){double z=t[k-1]+h*j/cc;int i=c[k-1]+j;if(z>=X[i]&&z<=X[i+1]&&fabs(F(t[k-1])+P*j/cc-F(z))<tol)m++;}
     if(k+1<t.size()&&cc>0&&c[k+1]>c[k]){double H1=cc/h,H2=(c[k+1]-c[k])/(t[k+1]-t[k]);double g=P/h-(F(t[k+1])-F(t[k]))/(t[k+1]-t[k]);if(fabs(H1-H2)<tol*n*4&&fabs(g)<tol*4)m++;}}return m;};
  int m=0;for(size_t k=1;k<c.size();k++)m+=c[k]>c[k-1];sm+=m;
  bool F0=true;for(size_t k=1;k+1<t.size();k++)if(t[k]==X[c[k]]||t[k]==X[c[k]+1])F0=false;fl+=F0;
  if(scan(0.01)){polish();for(int it=0;it<12;it++){bool ch=false;for(size_t k=1;k<t.size()&&!ch;k++){int cc=c[k]-c[k-1];double h=t[k]-t[k-1];for(int j=1;j<cc;j++){double z=t[k-1]+h*j/cc;int i=c[k-1]+j;if(z>=X[i]&&z<=X[i+1]){t.insert(t.begin()+k,z);c.insert(c.begin()+k,i);ch=true;break;}}}if(!ch)break;polish();}int s=scan(1e-8);tie+=s>0;ext+=s;}
 }
 double P=(double)tie/R;printf("Beta(%.3f,%.4f) n %d: P(m+>m-) %.4f (%.4f)  mean extra %.4f  no edge at an observation %.4f  mean m %.2f\n",A_,B_,n,P,sqrt(P*(1-P)/R),(double)ext/R,(double)fl/R,sm/R);}
