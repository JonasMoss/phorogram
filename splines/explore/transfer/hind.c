// hindsight oracle, discontinuous pieces of order s, local model: bias c_s h^(2s+1) + |proj of white noise on P_{s-1}|^2
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
static double rn(){double u=drand48(),v=drand48();return sqrt(-2*log(1-u))*cos(2*M_PI*v);}
int main(int ac,char**av){int s=atoi(av[1]);double T=atof(av[2]),d=atof(av[3]);int R=atoi(av[4]);double lam=atof(av[5]);srand48(atoi(av[6]));
 int N=(int)(T/d+.5);double c[]={0,1./12,1./720,1./100800};
 double*w=malloc(8*N),*F=malloc(8*(N+1));int*P=malloc(4*(N+1));
 double L=0,L2=0,K=0,K05=0,K2=0,bias=0;
 for(int r=0;r<R;r++){for(int i=0;i<N;i++)w[i]=rn()*sqrt(d);
  for(int i=0;i<=N;i++)F[i]=1e300;F[0]=0;
  for(int i=0;i<N;i++){if(F[i]>1e299)continue;double m0=0,m1=0,m2=0;
   for(int j=i;j<N;j++){double k=j-i;m0+=w[j];if(s>1)m1+=k*w[j];if(s>2)m2+=k*k*w[j];
    int n=j-i+1;if(n<s)continue;double h=n*d,a=(n-1)/2.0,co=c[s]*pow(h,2*s+1);if(co>40)break;
    co+=m0*m0/h;
    if(s>1){double q=m1-a*m0,S=(double)n*((double)n*n-1)/12;co+=q*q/(S*d);
     if(s>2){double v=((double)n*n-1)/12;double q2=m2-2*a*m1+a*a*m0-v*m0;double S4=(double)n*((double)n*n-1)*((double)n*n-4)/180;co+=q2*q2/(S4*d);}}
    co+=lam+F[i];if(co<F[j+1]){F[j+1]=co;P[j+1]=i;}}}
  int k=0,a5=0,a2=0;double b=0;for(int j=N;j>0;j=P[j]){double h=(j-P[j])*d;k++;if(h>.2)a5++;if(h>1)a2++;b+=c[s]*pow(h,2*s+1);}
  double l=(F[N]-lam*k)/T;L+=l;L2+=l*l;K+=k/T;K05+=a5/T;K2+=a2/T;bias+=b/T/l;}
 L/=R;printf("s=%d T=%g mesh=%g lam=%g loss=%.4f (%.4f) pieces/len=%.3f  >0.2: %.3f  >1: %.3f bias share=%.3f\n",s,T,d,lam,L,sqrt((L2/R-L*L)/R),K/R,K05/R,K2/R,bias/R);}
