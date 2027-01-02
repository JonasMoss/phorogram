// Exact cut search in continuous least squares CART (up to floating arithmetic).
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <random>
#include <vector>
using namespace std;
int n;
double w,stopLength;
vector<double> X;
struct Fit {double oracle,stop; int bins;};
Fit tree(double a,double b,int i,int j){
    double h=b-a,err=(j-i)/(n*h)-(.5+(a+b)/2);
    double leaf=h*(err*err+h*h/12);
    if(h<2*w || i==j)return {leaf,leaf,1};
    double best=-1,x=0;int k=-1;
    auto test=[&](double z,int m){
        double p=(z-a)/h;
        double t=(m-i)-p*(j-i);
        double gain=t*t/(p*(1-p));
        if(gain>best){best=gain;x=z;k=m;}
    };
    int l=lower_bound(X.begin()+i,X.begin()+j,a+w)-X.begin();
    int r=upper_bound(X.begin()+i,X.begin()+j,b-w)-X.begin();
    test(a+w,l);test(b-w,r);
    for(int m=l;m<r;++m){test(X[m],m);test(X[m],m+1);}
    assert(x-a>=w-1e-14 && b-x>=w-1e-14 && k>=i && k<=j);
    Fit L=tree(a,x,i,k),R=tree(x,b,k,j);
    bool halt=h<=stopLength || min(x-a,b-x)<.05*h;
    Fit fit{min(leaf,L.oracle+R.oracle),halt?leaf:L.stop+R.stop,1};
    if(fit.oracle<leaf)fit.bins=L.bins+R.bins;
    assert(fit.oracle<=fit.stop+1e-12);
    return fit;
}
int main(int argc,char** argv){
    if(argc!=4)return 1;
    n=atoi(argv[1]); int reps=atoi(argv[2]);mt19937_64 rng(atoi(argv[3]));
    assert(n>=512&&reps>1);
    X.resize(n);uniform_real_distribution<double> U;
    double T=cbrt(n),J=.6*(pow(1.5,5./3)-pow(.5,5./3));
    for(double d:{1.,.5,.25,.125,.0625,.03125}){
        w=d/T;stopLength=2.4/T;
        double s[3]={},ss[3]={};
        for(int j=0;j<reps;++j){
            for(double &x:X)x=sqrt(.25+2*U(rng))-.5;
            sort(X.begin(),X.end());
            Fit f=tree(0,1,0,n);
            double v[3]={T*T*f.oracle/J,T*T*f.stop/J,double(f.bins)};
            for(int k=0;k<3;k++){s[k]+=v[k];ss[k]+=v[k]*v[k];}
        }
        printf("%d %d %s %g",n,reps,argv[3],d);
        for(int k=0;k<3;k++){
            double m=s[k]/reps;
            printf(" %.6f %.6f",m,sqrt(max(0.,ss[k]/reps-m*m)/(reps-1)));
        }
        puts("");
    }
    return 0;
}
