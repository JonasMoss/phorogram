// (b): continuous linear splines (s=2), least squares coefficients, binned DP (upper bound on the optimum)
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
static unsigned long long S; static double U(){S^=S<<13;S^=S>>7;S^=S<<17;return ((S>>11)+0.5)/9007199254740992.0;}
static double G(){return sqrt(-2*log(U()))*cos(6.283185307179586*U());}
typedef struct{double p,e,w,E,A;int pj,pi;char dbl;}St;
#define MAXB 6000
int main(int c,char**v){double T=atof(v[1]);int m=atoi(v[2]);int kmax=atoi(v[3]),kmin=atoi(v[4]);int R=atoi(v[5]);int dblok=atoi(v[6]);double bw=atof(v[7]);double price=atof(v[8]);S=88172645463325252ULL+7919ULL*atoi(v[9]);for(int i=0;i<20;i++)U();
 double Hm=8,margin=2.5;double d=1./m;int N=T*m;double*P0=malloc((N+1)*8),*P1=malloc((N+1)*8);
 double sc[12]={0},sq[12]={0},cn[12]={0},db[12]={0},nr[12][3]={{0}};int K=0;
 int ny=(int)(2/bw),nw=(int)(4/bw),np=6;int nb=ny*nw*np;St*tmp=malloc(nb*sizeof(St));char*used=malloc(nb);
 for(int r=0;r<R;r++){P0[0]=P1[0]=0;for(int i=0;i<N;i++){double w=G()*sqrt(d),x=(i+.5)*d;P0[i+1]=P0[i]+w;P1[i+1]=P1[i]+w*x;}
  K=0;for(int k=kmax;k>=kmin;k/=2,K++){int J=N/k,H=Hm*m/k;St**L=malloc((J+1)*sizeof(St*));int*n=calloc(J+1,4);
   L[0]=malloc(sizeof(St));L[0][0]=(St){0,0,0,0,0,-1,-1,0};n[0]=1;
   for(int j=1;j<=J;j++){memset(used,0,nb);double best=1e300;St bc;
    for(int q=1;q<=H&&q<=j;q++){int i=j-q,a=i*k,b=j*k;double h=q*k*d;double D0=P0[b]-P0[a];double b1=((P1[b]-P1[a])-a*d*D0)/h,b0=D0-b1;
     for(int z=0;z<n[i];z++){St*s=&L[i][z];double D=s->p+h/3,be=s->p*s->w+b0,ga=s->p*s->e-h*h*h/24;St t;t.p=h/3-h*h/(36*D);t.w=(b1-be*h/(6*D))/t.p;t.e=-(h*h*h/24+ga*h/(6*D))/t.p;
      t.A=s->A-s->p*s->w*s->w+be*be/D+t.p*t.w*t.w;t.E=s->E+s->p*s->e*s->e+h*h*h*h*h/120-ga*ga/D-t.p*t.e*t.e+price;t.pj=i;t.pi=z;t.dbl=0;
      double C=t.A+t.E;if(C>best+margin)continue;if(C<best){best=C;bc=t;}
      int iy=(int)((t.e+1)/bw),iw=(int)((t.w+2)/bw),ip=(int)(log2(t.p*8)+2);if(iy<0)iy=0;if(iy>=ny)iy=ny-1;if(iw<0)iw=0;if(iw>=nw)iw=nw-1;if(ip<0)ip=0;if(ip>=np)ip=np-1;
      int id=(iy*nw+iw)*np+ip;if(!used[id]||C<tmp[id].A+tmp[id].E){used[id]=1;tmp[id]=t;}}}
    int cnt=0;for(int id=0;id<nb;id++)if(used[id]&&tmp[id].A+tmp[id].E<=best+margin)cnt++;
    L[j]=malloc((cnt+2)*sizeof(St));int u=0;if(j==J||dblok){St t={0,0,0,bc.E+(j==J?-price:price),bc.A,bc.pj,bc.pi,1};L[j][u++]=t;}
    if(j<J)for(int id=0;id<nb;id++)if(used[id]&&tmp[id].A+tmp[id].E<=best+margin)L[j][u++]=tmp[id];n[j]=u;}
   int j=J,z=0;int kn=0,dd=0;int ne[3]={0};double pr=0;while(j>0){St*s=&L[j][z];if(j<J){kn+=s->dbl?2:1;dd+=s->dbl;}double h=(j-s->pj)*k*d;if(s->pj>0&&j<J){if(h<.5)ne[0]++;if(h<.25)ne[1]++;if(h<.125)ne[2]++;}z=s->pi;j=s->pj;}
   double x=(L[J][0].E+L[J][0].A-price*kn)/T;(void)pr;sc[K]+=x;sq[K]+=x*x;cn[K]+=kn/T;db[K]+=dd/T;for(int a=0;a<3;a++)nr[K][a]+=ne[a]/T;
   for(int i=0;i<=J;i++)free(L[i]);free(L);free(n);}}
 int k=kmax;for(int a=0;a<K;a++,k/=2)printf("s=2C dbl=%d bw=%g price=%g r=%d loss=%.5f se=%.5f knots=%.4f doubles=%.4f gaps<.5:%.4f <.25:%.4f <.125:%.4f\n",dblok,bw,price,m/k,sc[a]/R,sqrt((sq[a]/R-pow(sc[a]/R,2))/(R-1)),cn[a]/R,db[a]/R,nr[a][0]/R,nr[a][1]/R,nr[a][2]/R);}
