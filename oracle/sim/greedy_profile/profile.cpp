// Harmonics of the profile of plain greedy splitting in the local model (cost l^3/12+(dW)^2/l),
// eight jittered log phases on one path, fixed common scoring interval [16,B-16].
// Gain of a cut is at most l p/4, so each bin is scanned from the middle outwards and the scan stops early.
// usage: profile r0 levels ratio B seconds seed [c...]   meshes r0*ratio^i on nested increments, thresholds c (split iff gain>c)
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64;
static u64 S[4][8];
static inline u64 mix(u64&x){u64 z=(x+=0x9e3779b97f4a7c15ull);z=(z^(z>>30))*0xbf58476d1ce4e5b9ull;z=(z^(z>>27))*0x94d049bb133111ebull;return z^(z>>31);}
static void fill(double*g,long n){ // eight xoshiro256+ streams, Box-Muller
 double a[8],b[8];
 for(long i=0;i<n;i+=16){
  for(double*q:{a,b})
   for(int k=0;k<8;k++){u64 r=S[0][k]+S[3][k],t=S[1][k]<<17;S[2][k]^=S[0][k];S[3][k]^=S[1][k];S[1][k]^=S[2][k];S[0][k]^=S[3][k];S[2][k]^=t;S[3][k]=(S[3][k]<<45)|(S[3][k]>>19);
    u64 v=(r>>12)|0x3ff0000000000000ull;double d;memcpy(&d,&v,8);q[k]=d-1+0x1p-53;}
  for(int k=0;k<8;k++){double R=sqrt(-2*log(a[k])),A=2*M_PI*b[k];g[i+k]=R*cos(A);g[i+8+k]=R*sin(A);}}}
static const double*W;static double h,lo,hi,out[3];static vector<double> thr;
static vector<array<double,3>> acc; // per threshold: bias, noise, bins longer than 1/2
static inline void leaf(int c,long i,long j){double a=max(lo,i*h),b=min(hi,j*h);if(b<=a)return;double l=(j-i)*h,d=W[j]-W[i];
 acc[c][0]+=(b-a)*l*l/12;acc[c][1]+=(b-a)*d*d/(l*l);if(l>.5)acc[c][2]+=(b-a)/l;}
static void tree(long i,long j,int c0,int c1){ // thresholds c0..c1-1 still active, increasing
 if(j*h<=lo||i*h>=hi)return;
 long n=j-i;double l=n*h,w=W[i],s=(W[j]-W[i])/n,best=-1e300;long at=-1;const double*V=W+i;
 auto block=[&](long a,long b){if(a<1)a=1;if(b>n)b=n;if(a>=b)return;double m=-1e300;
  for(long k=a;k<b;k++){double p=(double)k*(double)(n-k)*h*h,R=V[k]-w-s*k,g=l*(p*.25-R*R/p);m=g>m?g:m;}
  if(m>best){double m2=-1e300;long q=-1;for(long k=a;k<b;k++){double p=(double)k*(double)(n-k)*h*h,R=V[k]-w-s*k,g=l*(p*.25-R*R/p);if(g>m2)m2=g,q=k;}best=m2;at=q;}};
 if(n>1){long m=n/2,u=m,v=m;block(m,m+1);v=m+1;const long D=48;
  while(u>1||v<n){double x=min((double)min(u,n-v)+1,(double)n/2);double bd=l*x*(n-x)*h*h*.25;if(bd<max(best,0.))break;
   block(v,v+D);block(u-D,u);v=min(v+D,n);u=max(u-D,1l);}}
 while(c1>c0&&!(best>thr[c1-1]))leaf(--c1,i,j);
 if(c1>c0){tree(i,i+at,c0,c1);tree(i+at,j,c0,c1);}}
int main(int ac,char**v){int r0=atoi(v[1]),Lv=atoi(v[2]),ra=atoi(v[3]);double B=atof(v[4]),T=atof(v[5]);u64 sd=atoll(v[6]);
 for(int i=7;i<ac;i++)thr.push_back(atof(v[i]));if(thr.empty())thr={0};
 for(auto&a:S)for(auto&x:a)x=mix(sd);
 int r=r0;for(int i=1;i<Lv;i++)r*=ra;long N=2*(long)B*r+64;vector<double>g(N+16),P(N+1);vector<vector<double>>Q(Lv);
 lo=16;hi=B-16;int nc=thr.size();acc.resize(nc);
 // statistics per mesh and threshold: total,bias,noise,count x freq 1..3 x (cos,sin), and mean total
 const int F=3;int d=Lv*nc*(4*F*2+1);vector<double>z(d),m(d,0.),D(d),M2(d,0.),X(d,0.);vector<double>dd(d),dm(d,0.),dM(d,0.),cv(d,0.);
 auto t0=chrono::steady_clock::now();long R=0;
 while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<T){
  fill(g.data(),N);double sc=sqrt(1./r),y=0;P[0]=0;for(long i=0;i<N;i++){y+=g[i]*sc;P[i+1]=y;}
  double U=(mix(sd)>>11)*0x1p-53;int st=1;fill_n(z.begin(),d,0.);
  for(int e=Lv-1;e>=0;e--,st*=ra){int re=r/st;auto&q=Q[e];const double*w=P.data();if(st>1){q.resize(N/st+1);for(size_t i=0;i<q.size();i++)q[i]=P[i*st];w=q.data();}
   W=w;h=1./re;
   for(int j=0;j<8;j++){long L0=lround(B*exp2((j+U)/8)*r0);double s=log2(L0/(B*r0));long n=L0*(re/r0);for(auto&a:acc)a={0,0,0};tree(0,n,0,nc);
    for(int c=0;c<nc;c++){double Y[4]={acc[c][0]+acc[c][1],acc[c][0],acc[c][1],acc[c][2]};double*o=&z[(e*nc+c)*(8*F+1)];o[8*F]+=Y[0]/(hi-lo)/8;
     for(int t=0;t<4;t++)for(int k=0;k<F;k++){double A=2*M_PI*(k+1)*s;o[t*2*F+2*k]+=.25*Y[t]/(hi-lo)*cos(A);o[t*2*F+2*k+1]+=.25*Y[t]/(hi-lo)*sin(A);}}}}
  R++;for(int i=0;i<d;i++){double a=z[i]-m[i];m[i]+=a/R;M2[i]+=a*(z[i]-m[i]);}
  for(int i=0;i<d;i++){int b=d/Lv;double x=i>=b?z[i]-z[i-b]:0;double a=x-dm[i];dm[i]+=a/R;dM[i]+=a*(x-dm[i]);}}
 const char*nm[]={"total","bias","noise","count"};
 for(int e=0,re=r0;e<Lv;e++,re*=ra)for(int c=0;c<nc;c++){int o=(e*nc+c)*(8*F+1);auto se=[&](vector<double>&A,int i){return sqrt(A[i]/(R-1.)/R);};
  for(int t=0;t<4;t++)for(int k=0;k<F;k++){int i=o+t*2*F+2*k;printf("%d,%g,%ld,%g,%s,%d,%.2f,%.2f,%.2f,%.2f,%.2f,%.2f,%.2f,%.2f,%.6f\n",re,B,R,thr[c],nm[t],k+1,1e6*m[i],1e6*se(M2,i),1e6*m[i+1],1e6*se(M2,i+1),1e6*dm[i],1e6*se(dM,i),1e6*dm[i+1],1e6*se(dM,i+1),m[o+8*F]);}}}
