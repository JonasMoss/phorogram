// g++ -O3 -march=native -ffast-math -fopenmp bridge.cpp -o /tmp/bridge
// /tmp/bridge [reps] [natural duration] [first exponent] [last exponent] [length cap]
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>
#include <algorithm>
using namespace std;

// Expected local time at 0 of a unit Brownian bridge with given endpoints.
double lt(double x,double y){
    double a=abs(x)+abs(y), b=max(0.,x*y);
    if(b>30)return 0;
    if(a<15)return sqrt(M_PI/2)*erfc(a/sqrt(2.))*exp(.5*(x-y)*(x-y));
    double t=1/(a*a);
    return exp(-2*b)/a*(1-t*(1-t*(3-t*(15-t*(105-t*945)))));
}
void run(int p,int T,int r,double cap){
    int G=1<<p,n=G*T,m=int(cap*G);
    double u=1./G;
    mt19937_64 rng(723451+r+10000*p);
    normal_distribution<double> norm;
    vector<double>S(n+1),V(n+1),C(m+1),R(m+1);
    for(int i=1;i<=n;i++)S[i]=S[i-1]+norm(rng);
    for(int k=1;k<=m;k++){double d=k*u; C[k]=d*d*d/12; R[k]=1./k;}
    for(int j=1;j<=n;j++){
        int lim=min(j,m);
        double best=1e90;
        #pragma omp simd reduction(min:best)
        for(int k=1;k<=lim;k++){
            double d=S[j]-S[j-k];
            best=min(best,V[j-k]+C[k]+d*d*R[k]);
        }
        V[j]=best;
    }
    int lo=n/10,hi=n-lo,ct=0,mx=0;
    double L=0,w=pow(u,.4); int hist[5]={};
    for(int j=n;j>0;){
        int lim=min(j,m),kbest=0;
        double best=1e90;
        for(int k=1;k<=lim;k++){
            double d=S[j]-S[j-k],v=V[j-k]+C[k]+d*d*R[k];
            if(v<best){best=v;kbest=k;}
        }
        mx=max(mx,kbest);
        int i=j-kbest;
        if(i>=lo&&i<hi){ct++; double d=kbest*u/w;hist[(d>.5)+(d>1)+(d>2)+(d>4)]++;}
        double slope=(S[j]-S[i])/kbest;
        for(int b=max(i,lo);b<min(j,hi);b++){
            L+=lt(S[b]-S[i]-(b-i)*slope,S[b+1]-S[i]-(b+1-i)*slope);
        }
        j=i;
    }
    double c=ct/((hi-lo)*pow(u,.8)),ell=L/((hi-lo)*sqrt(u));
    #pragma omp critical
    {
    printf("%d,%d,%d,%.8f,%.8f,%.8f,%.8f",G,T,r,c,ell,c/ell,mx*u);
    for(int x:hist)printf(",%d",x); puts("");
    fflush(stdout);
    }
}
int main(int argc,char**argv){
    int reps=argc>1?atoi(argv[1]):16,T=argc>2?atoi(argv[2]):250,p0=argc>3?atoi(argv[3]):4,p1=argc>4?atoi(argv[4]):12;
    double cap=argc>5?atof(argv[5]):6;
    puts("G,T,r,c,ell,ratio,longest,a,b,c1,d,e");
    #pragma omp parallel for collapse(2) schedule(dynamic)
    for(int p=p0;p<=p1;p++)for(int r=0;r<reps;r++)run(p,T,r,cap);
}
