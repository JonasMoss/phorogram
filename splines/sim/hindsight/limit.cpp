// Hindsight loss of broken lines on real samples, f known, exact dynamic program with cuts on a grid of G places.
// Checks n^(4/5) E L -> C* J_2. Usage: ./limit density n G samples seed.  density 0: beta(4,4)  1: 3x^2  2: kink exp(-4|x-1/2|)
// limit.txt: G = 400, 600, 800, 1200 for n = 10^3..10^6, then the kink with finer grids. Prints mean loss, standard error, mean number of cells.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <random>
using namespace std; typedef long double D;
int main(int c,char**v){int k=atoi(v[1]);long n=atol(v[2]);int G=atoi(v[3]),S=atoi(v[4]);mt19937_64 r(atoi(v[5]));
 const int q=8;double gx[8]={.0198550717512319,.101666761293187,.237233795041836,.408282678752175,.591717321247825,.762766204958164,.898333238706813,.980144928248768},
 gw[8]={.0506142681451880,.111190517226687,.156853322938944,.181341891689181,.181341891689181,.156853322938944,.111190517226687,.0506142681451880};
 double z=1;auto f=[&](double x){return k==0?140*pow(x*(1-x),3):k==1?3*x*x:exp(-4*fabs(x-.5))*z;};z=2/(1-exp(-2.));
 uniform_real_distribution<double>U(0,1);double top=k==0?140/64.:k==1?3:z;
 vector<D>A0(G+1),A1(G+1),A2(G+1);                                  // primitives of f, x f, f^2
 for(int i=0;i<G;i++){D a=0,b=0,e=0;for(int j=0;j<q;j++){D x=(i+gx[j])/G,w=gw[j]/G,y=f(x);a+=w*y;b+=w*y*x;e+=w*y*y;}A0[i+1]=A0[i]+a;A1[i+1]=A1[i]+b;A2[i+1]=A2[i]+e;}
 double m=0,m2=0,mk=0;vector<D>N0(G+1),N1(G+1);vector<double>B(G+1);vector<int>K(G+1);
 for(int s=0;s<S;s++){vector<D>c0(G+1,0),c1(G+1,0);
  for(long i=0;i<n;){double x=U(r);if(U(r)*top>f(x))continue;int g=min(G-1,(int)(x*G));c0[g+1]+=1.L/n;c1[g+1]+=(D)x/n;i++;}
  for(int i=0;i<G;i++){N0[i+1]=N0[i]+c0[i+1];N1[i+1]=N1[i]+c1[i+1];}
  B[0]=0;K[0]=0;
  for(int j=1;j<=G;j++){double best=1e300;int kb=0;D t=(D)j/G;
   for(int i=j-1;i>=0;i--){D a=(D)i/G,h=t-a,M=(a+t)/2;                 // basis 1/sqrt h, (x-M) sqrt(12/h^3)
    D F0=A0[j]-A0[i],F1=(A1[j]-A1[i])-M*F0,E0=(N0[j]-N0[i])-F0,E1=(N1[j]-N1[i])-M*(N0[j]-N0[i])-F1,w=12/(h*h*h);
    double bias=(double)(A2[j]-A2[i]-F0*F0/h-F1*F1*w);if(bias<0)bias=0;double L=B[i]+bias+(double)(E0*E0/h+E1*E1*w);
    if(L<best){best=L;kb=K[i]+1;}}
   B[j]=best;K[j]=kb;}
  m+=B[G];m2+=B[G]*B[G];mk+=K[G];}
 m/=S;m2/=S;printf("%d %ld %d %.5e %.1e %.1f\n",k,n,G,m,sqrt((m2-m*m)/S),mk/S);}
