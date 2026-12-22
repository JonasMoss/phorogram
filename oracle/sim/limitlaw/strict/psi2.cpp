// coupled lattice simulation. args: m(points per unit) logN reps seed Lmax  B1 B2 ... (0 = infinity)
#include <bits/stdc++.h>
using namespace std; typedef complex<double> C;
void fft(vector<C>&a,bool inv){int n=a.size();for(int i=1,j=0;i<n;i++){int b=n>>1;for(;j&b;b>>=1)j^=b;j^=b;if(i<j)swap(a[i],a[j]);}
 for(int len=2;len<=n;len<<=1){double an=2*M_PI/len*(inv?-1:1);vector<C>w(len/2);for(int k=0;k<len/2;k++)w[k]=polar(1.0,an*k);
 for(int i=0;i<n;i+=len)for(int k=0;k<len/2;k++){C u=a[i+k],v=a[i+k+len/2]*w[k];a[i+k]=u+v;a[i+k+len/2]=u-v;}} if(inv)for(auto&x:a)x/=n;}
int main(int c,char**v){int m=atoi(v[1]);int N=1<<atoi(v[2]);int reps=atoi(v[3]);mt19937_64 g(atoi(v[4]));int L=atof(v[5])*m;
 vector<double>Bs;for(int i=6;i<c;i++)Bs.push_back(atof(v[i]));normal_distribution<double>nd;double d=1.0/m;
 vector<double> ih(L+1),h3(L+1),hh(L+1);for(int j=1;j<=L;j++){double h=j*d;ih[L-j]=1/h;h3[L-j]=h*h*h/12;hh[L-j]=h;}
 for(int r=0;r<reps;r++){vector<C>x(N);vector<double>W(N+1,0.0);for(int i=0;i<N;i++){double z=nd(g)*sqrt(d);x[i]=z;W[i+1]=W[i]+z;}
  vector<double>TW(N+1,0.0);for(int i=0;i<N;i++)TW[i+1]=TW[i]+(i+0.5)*d*x[i].real();vector<C>X=x;fft(X,false);
  for(double B:Bs){vector<double>S(N+1,0.0),I(N+1,0.0);
   if(B>0){vector<C>Z(N);for(int k=0;k<N;k++){double f=(k<=N/2?k:k-N);double w=2*M_PI*f/(N*d);Z[k]=X[k]*exp(-B*B*w*w/2);}fft(Z,true);
    for(int i=0;i<N;i++){S[i+1]=S[i]+Z[i].real();I[i+1]=I[i]+d*(S[i]+S[i+1])/2;}}
   vector<double>F(N+1),A(N+1);vector<int>P(N+1);F[0]=0;P[0]=-1;vector<double>co(L);
   for(int i=0;i<=N;i++)A[i]=W[i]-2*S[i];
   for(int i=1;i<=N;i++){int lo=max(0,i-L),n=i-lo,o=L-n;double Wi=W[i],Ai=A[i],Si=S[i];const double*w=&W[lo],*a=&A[lo],*s=&S[lo],*f=&F[lo],*q=&ih[o],*t=&h3[o],*h=&hh[o];double best=1e300;
    double*cc=co.data();
    #pragma GCC ivdep
    for(int j=0;j<n;j++)cc[j]=f[j]+(Wi-w[j])*(Ai-a[j])*q[j]+t[j]+h[j]*(Si+s[j]);
    #pragma omp simd reduction(min:best)
    for(int j=0;j<n;j++)best=best<cc[j]?best:cc[j];
    int b=0;while(cc[b]!=best)b++;P[i]=lo+b;F[i]=best;
    // include I telescoping
    if(0)break;}
   // NOTE: I-term telescopes so ok to omit; recompute not needed
   int skip=15*m+ (B>0? int(5*B*m):0);double cr=0,bins=0,d1=0,d2=0,d3=0,T=0,e2=0,mx=0,EX=0;int e=N;double px=0,fs=0;double sg=0,uw=0,sl1=0,EE=0;double Rs[4]={4,7,10,14};double chi[4]={0,0,0,0},sr[4]={0,0,0,0},ur[4]={0,0,0,0};bool has=false;
   while(e>0){int l=P[e];double h=(e-l)*d,sl=(W[e]-W[l])/h;if(l>skip&&e<N-skip){bins++;mx=max(mx,h);
     double prev=0;for(int i=l;i<e;i++){double u=W[l]+sl*(i-l)*d+(i-l)*d*(e-i)*d/2;double xx=W[i]-u;T+=d;EX+=xx*d;double ax=fabs(xx);
      auto rho=[&](double a){return ax<a?0.75*(1-ax*ax/a/a)/a:0.0;};d1+=d*rho(.05);
      {double up=sl+((l+e)/2.0-i)*d;double r1=rho(.2);sg+=(xx>0?1:xx<0?-1:0)*(W[i+1]-W[i]);EE+=d*up*up;
       for(int q=0;q<4;q++){int R=Rs[q]*m;if(i-R<0||i+R>N)continue;double dw=W[i+R]-W[i-R];double tw=TW[i+R]-TW[i-R]-i*d*dw;chi[q]+=d*r1*tw;sr[q]+=d*r1*dw;ur[q]+=d*up*dw;}}d2+=d*rho(.1);d3+=d*rho(.2);
      if(i>l+1&&xx*prev<0)cr++; if(i>l)prev=xx; if(i==l+1){fs=xx;}}
     if(e-l>1){ if(has&&prev*px<0)cr++; px=fs;has=true;} }
    e=l;}
   printf("%d %g %g %g %g %g %g %g %g %g",r,B,T,bins/T*sqrt(d),cr/T*sqrt(d*M_PI/2),d1/T,d2/T,d3/T,EX/T,mx);printf(" %g %g",-sg/T,EE/T);for(int q=0;q<4;q++)printf(" %g %g %g",chi[q]/T,sr[q]/T,ur[q]/T);puts("");}
  fflush(stdout);}
}
