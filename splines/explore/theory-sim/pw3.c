// (a): discontinuous pieces of order s=1,2,3; local model; exact DP on grids of one path
#include <stdio.h>
#define KMIN 8
#include <stdlib.h>
#include <math.h>
#include <string.h>
static unsigned long long S; static double U(){S^=S<<13;S^=S>>7;S^=S<<17;return ((S>>11)+0.5)/9007199254740992.0;}
static double G(){return sqrt(-2*log(U()))*cos(6.283185307179586*U());}
int main(int c,char**v){int s=atoi(v[1]);double T=atof(v[2]);int m=atoi(v[3]);int R=atoi(v[4]);double price=atof(v[5]);S=88172645463325252ULL+7919ULL*atoi(v[6]);for(int i=0;i<20;i++)U();
 double d=1.0/m;int N=(int)(T*m);double Hm=s==1?7:9;
 double bs=s==1?1./12:s==2?1./720:1./100800;
 double*P0=malloc((N+1)*8),*P1=malloc((N+1)*8),*P2=malloc((N+1)*8),*F=malloc((N+1)*8);int*B=malloc((N+1)*4);
 int K=0;double sc[12]={0},sq[12]={0},cn[12]={0},sm[12][4]={{0}},jmp[12]={0};
 for(int r=0;r<R;r++){P0[0]=P1[0]=P2[0]=0;for(int i=0;i<N;i++){double w=G()*sqrt(d),x=(i+.5)*d;P0[i+1]=P0[i]+w;P1[i+1]=P1[i]+w*x;P2[i+1]=P2[i]+w*(x*x+d*d/12);}
  K=0;for(int k=KMAX;k>=KMIN;k/=2,K++){ // allowed knots every k fine cells
   int H=(int)(Hm*m/k);F[0]=0;for(int j=k;j<=N;j+=k){double b=1e300;int bi=0;for(int q=1;q<=H&&j-q*k>=0;q++){int i=j-q*k;double h=q*k*d;double D=P0[j]-P0[i];double c0=(i+j)*.5*d;
     double Q=D*D/h; if(s>1){double M=P1[j]-P1[i]-c0*D;Q+=12*M*M/(h*h*h); if(s>2){double M2=P2[j]-P2[i]-2*c0*(P1[j]-P1[i])+c0*c0*D; double z=6*M2/(h*h)-.5*D;/*P2(2u/h)=(3*4u^2/h^2-1)/2*/ Q+=5*z*z/h;}}
     double h2=h*h;double bi2=bs*h*(s==1?h2:s==2?h2*h2:h2*h2*h2);double t=F[i]+Q+bi2+price;if(t<b){b=t;bi=i;}}F[j]=b;B[j]=bi;}
   int j=N,n=0;double sh[4]={0};while(j>0){double h=(j-B[j])*d;n++;if(h<.125)sh[0]++;if(h<.0625)sh[1]++;if(h<.03125)sh[2]++;if(h<.015625)sh[3]++;j=B[j];}
   double L=(F[N]-price*n)/T;double tot=F[N]/T;sc[K]+=L;sq[K]+=L*L;cn[K]+=n/T;for(int a=0;a<4;a++)sm[K][a]+=sh[a]/T;(void)tot;}}
 int k=KMAX;for(int a=0;a<K;a++,k/=2)printf("s=%d price=%g r=%d loss=%.5f se=%.5f cells=%.4f  <1_8:%.4f <1_16:%.4f <1_32:%.4f <1_64:%.4f\n",s,price,m/k,sc[a]/R,sqrt((sq[a]/R-pow(sc[a]/R,2))/(R-1)),cn[a]/R,sm[a][0]/R,sm[a][1]/R,sm[a][2]/R,sm[a][3]/R);}
