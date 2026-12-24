// Brownian model, true slope 1, density 1. Choose the partition with a wrong or estimated slope, pay the true loss.
#include <bits/stdc++.h>
using namespace std;
int main(int c,char**v){
 double r=atof(v[1]),len=atof(v[2]);int R=atoi(v[3]);mt19937_64 g(atoi(v[4]));normal_distribution<double>N;
 double cap=atof(v[5]);double d=1/r;int m=lround(len*r),B=lround(cap*r);
 vector<string> name;vector<int> kind;vector<double> par;
 auto add=[&](int k,double p,string s){kind.push_back(k);par.push_back(p);name.push_back(s);};
 for(double s:{1.,-1.,0.,.25,.5,.7,.8,.9,1.1,1.2,1.3,1.5,2.,3.})add(0,s,"slope");
 for(double A:{2.,3.,4.,6.,8.,12.,16.,24.})add(1,A,"fitted slope only");
 for(double A:{2.,3.,4.,6.,8.,12.,16.,24.})add(2,A,"fitted level+slope");
 int M=kind.size();vector<double>S(M),S2(M),D(M),D2(M),K(M);
 vector<double>W(m+1),T(m+1),Sg(m+1),V(m+1),L(m+1),X(m+1),Ga(m+1),Q(m+1),Q1(m+1);
 for(int q=0;q<R;q++){
  W[0]=0;for(int i=1;i<=m;i++)W[i]=W[i-1]+sqrt(d)*N(g);
  double base=0;
  for(int k=0;k<M;k++){
   // slope error e per cell; K = true cost + 2 int G e' , e'=1-s ; G = X - chord, X=W+t^2/2
   vector<double> e(m,0.),lv(m,0.);
   int bl=kind[k]?lround(par[k]*r):m; 
   for(int b=0;b<m;b+=bl){int z=min(m,b+bl);double sl=0,lev=0;
     if(kind[k]==0)sl=par[k]-1;else{double w=(z-b)*d,cc=(b+z)/2.*d,D0=0;for(int i=b;i<z;i++){double t=(i+.5)*d-cc;sl+=t*(W[i+1]-W[i]);D0+=t*t*d;}sl/=D0;lev=(W[z]-W[b])/w;}
     double cc=(b+z)/2.*d;for(int i=b;i<z;i++){e[i]=sl;lv[i]=kind[k]==2?lev+sl*((i+.5)*d-cc):0;}}
   // Q=int e, Q1 = int X-centred pieces: int G e over [i,j] with G=X-chord
   // int X e , int e , int t e prefix
   vector<double> A(m+1,0.),E(m+1,0.),F(m+1,0.),H(m+1,0.);
   for(int i=0;i<m;i++){double t0=i*d,t1=t0+d,x0=W[i]+t0*t0/2,x1=W[i+1]+t1*t1/2;A[i+1]=A[i]+e[i]*d*(x0+x1)/2;E[i+1]=E[i]+e[i]*d;F[i+1]=F[i]+e[i]*d*(t0+t1)/2;H[i+1]=H[i]+lv[i]*d;}
   V[0]=0;L[0]=0;vector<int>n(m+1,0);
   for(int j=1;j<=m;j++){double best=1e300,bl2=0;int p=0;double tj=j*d,xj=W[j]+tj*tj/2;
     for(int i=max(0,j-B);i<j;i++){double w=(j-i)*d,dw=W[j]-W[i];double tr=w*w*w/12+dw*dw/w;double ti=i*d,xi=W[i]+ti*ti/2,sl=(xj-xi)/w;double cst;
      if(kind[k]<2){double ig=A[j]-A[i]-xi*(E[j]-E[i])-sl*(F[j]-F[i]-ti*(E[j]-E[i]));cst=tr-2*ig;}
      else cst=tr-2*sl*(H[j]-H[i]);
      double c=V[i]+cst;if(c<best){best=c;p=i;bl2=tr;}}
     V[j]=best;L[j]=L[p]+bl2;n[j]=n[p]+1;}
   double x=L[m]/len;if(!k)base=x;S[k]+=x;S2[k]+=x*x;D[k]+=x-base;D2[k]+=(x-base)*(x-base);K[k]+=n[m]/len;}
 }
 for(int k=0;k<M;k++){double a=S[k]/R,dd=D[k]/R;printf("%-20s %6.2f loss %.4f excess %.4f se %.4f ratio %.3f bins %.2f\n",name[k].c_str(),par[k],a,dd,sqrt((D2[k]/R-dd*dd)/R),a/(S[0]/R),K[k]/R);}
}
