// Search for paths satisfying (V) in 'Grouping paths by height barriers' (knot-noise.md)
// with a small central loss. Written by the AI referee. Floating point, cuts on a grid.
// Build: g++ -O2 -x c++ group-search.c -o group-search
// ./group-search cond 20 60000 1       random paths given (V) on the grid
// ./group-search adv 12 8 1 20000      annealing over paths satisfying (V), finds 0.0336
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#include <stdint.h>
static uint64_t S=88172645463325252ULL; static double un(){S^=S<<13;S^=S>>7;S^=S<<17;return ((S>>11)+.5)/9007199254740992.;}
static double nr(){return sqrt(-2*log(un()))*cos(2*M_PI*un());}
#define MX 500
int m,N; double T,A,B[MX],Yv[MX],sc[MX][MX],co[MX][MX]; int bc[8];
double Z(){ // min over endpoint pairs of central excess*(d) of the exact grid fit, widths>=1
  double h=1./m; int n=N;
  for(int i=0;i<=n;i++){double x=i*h-6;Yv[i]=B[i]+T*x*x/2;}
  for(int i=0;i<=n;i++)for(int k=m;k<=2*m&&i+k<=n;k++){double p=k*h,y=Yv[i+k]-Yv[i],w=B[i+k]-B[i];
    sc[i][k]=y*y/p; double lo=fmax(i*h-6,-1),hi=fmin((i+k)*h-6,1),o=hi>lo?hi-lo:0; co[i][k]=o*(A*(p*p-1)+w*w/p/p)/2;}
  double best=1e9; static double f[MX],g[MX]; static int P[MX];
  for(int a=0;a<=2*m;a++){ for(int j=0;j<=n;j++){f[j]=-1e300;} f[a]=0;g[a]=0;
    for(int j=a+m;j<=n;j++)for(int k=m;k<=2*m&&j-k>=a;k++)if(f[j-k]>-1e299){double v=f[j-k]+sc[j-k][k];
       if(v>f[j]+1e-12||(v>f[j]-1e-12&&g[j-k]+co[j-k][k]<g[j])){f[j]=v;g[j]=g[j-k]+co[j-k][k];P[j]=j-k;}}
    for(int b=n-2*m;b<=n;b++)if(f[b]>-1e299&&g[b]<best){best=g[b];int q=0;for(int j=b;;j=P[j]){double x=j*h-6;if(fabs(x)<2.3&&q<8)bc[q++]=j;if(j==a)break;}while(q<8)bc[q++]=-1;}
  } return best;}
int okV(){int c=6*m;for(int r=0;r<=2*m;r++){double p=B[c+r],q=B[c-r];if(4*r<=m&&(p>.48||q>.48))return 0;if(r>=m&&(p<.65||q<.65))return 0;}return 1;}
void path(int V){int c=6*m;double sd=sqrt(1./m);
  for(int s=-1;s<=1;s+=2){ again: B[c]=0; for(int r=1;r<=6*m;r++){B[c+s*r]=B[c+s*(r-1)]+sd*nr();
     if(V&&r<=2*m){double p=B[c+s*r]; if((4*r<=m&&p>.48)||(r>=m&&p<.65))goto again;}}}}
int main(int ac,char**av){ m=atoi(av[2]);int n=atoi(av[3]);S^=(uint64_t)atoi(av[4])*0x9E3779B97F4A7C15ULL;for(int i=0;i<20;i++)un();N=12*m;T=pow(1.9,1.5);A=T*T/12;
 if(!strcmp(av[1],"mc")||!strcmp(av[1],"cond")){int V=av[1][1]=='o';double mn=1e9,su=0;int lt[6]={0};double th[6]={.01,.02,.05,.1,.2,.3};
  for(int k=0;k<n;k++){path(V);double z=Z();su+=z;if(z<mn)mn=z;for(int i=0;i<6;i++)lt[i]+=z<th[i];}
  printf("%s m=%d n=%d mean d(Z-b)=%.4f min=%.4f; counts below .01 .02 .05 .1 .2 .3:",av[1],m,n,su/n,mn);for(int i=0;i<6;i++)printf(" %d",lt[i]);puts("");}
 else {double gb=1e9;static double sv[MX],bp[MX];int gc[8];int it=atoi(av[5]);
  for(int r=0;r<n;r++){path(1);double z=Z();for(int k=0;k<it;k++){memcpy(sv,B,sizeof B);double sz=pow(10,-2.5*un())*.8;int j0=un()*(N+1),w=1+un()*un()*2*m;double e=sz*nr();int ty=un()*3;
     if(ty==0)B[j0]+=e; else if(ty==1){for(int j=j0-w;j<=j0+w;j++)if(j>=0&&j<=N)B[j]+=e*(1-abs(j-j0)/(w+1.));} else for(int j=j0;j<=j0+w&&j<=N;j++)B[j]+=e;
     double z0=B[6*m];for(int j=0;j<=N;j++)B[j]-=z0;
     double tm=.02*pow(1-(double)k/it,2);double y=okV()?Z():1e9; if(y<=z-tm*log(1/un())*-1*-1||y<z+tm*-log(un())*(tm>1e-5))z=y;else memcpy(B,sv,sizeof B);
     if(z<gb){gb=z;memcpy(bp,B,sizeof B);memcpy(gc,bc,sizeof gc);}}
   }
  memcpy(B,bp,sizeof B);printf("adv m=%d starts=%d best d(Z-b)=%.5f recheck=%.5f V=%d cuts:",m,n,gb,Z(),okV());for(int i=0;i<8&&bc[i]>=0;i++)printf(" %.3f",bc[i]/(double)m-6);
  printf(" B:");for(int r=-2*m;r<=2*m;r+=m/4)printf(" %.2f",B[6*m+r]);puts("");}
}
