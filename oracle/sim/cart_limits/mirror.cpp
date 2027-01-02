// Greedy growth on p,1-p. Query one Brownian path lazily, with the
// old unused candidates retained. Costs exclude the root noise.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <map>
#include <random>
using namespace std;
constexpr array<double,4> price={2,4,6,9};
struct Fit {double gain,cost;};
using Fits=array<Fit,price.size()>;
mt19937_64 rng;
normal_distribution<double> normal;
map<double,double> w;
double p,delta;
double getW(double x){
    auto r=w.lower_bound(x);
    assert(r!=w.end());
    if(r->first==x)return r->second;
    auto l=prev(r);
    double f=(x-l->first)/(r->first-l->first);
    double val=l->second+f*(r->second-l->second)+sqrt((x-l->first)*(1-f))*normal(rng);
    w.emplace_hint(r,x,val);
    return val;
}
Fits tree(double a,double b){
    double h=b-a;
    Fits f;
    f.fill({0,h*h*h/12});
    if(p*h<delta)return f;
    double start=getW(a),diff=getW(b)-start;
    double gain=-1,cut=0,noise=0;
    for(double s:{p,1-p}){
        double x=a+h*s;
        double z=(getW(x)-start-s*diff)/sqrt(h*p*(1-p));
        double y=z-sqrt(h*h*h*p*(1-p)/4);
        if(y*y>gain){cut=x;noise=z*z;gain=y*y;}
    }
    Fits l=tree(a,cut),r=tree(cut,b);
    for(unsigned i=0;i<f.size();i++){
        double g=gain-price[i]+l[i].gain+r[i].gain;
        if(g>0) f[i]={g,noise+l[i].cost+r[i].cost};
    }
    return f;
}
int main(int argc,char** argv){
    if(argc!=6)return 1;
    p=atof(argv[1]);double h=atof(argv[2]);delta=atof(argv[3]);
    int n=atoi(argv[4]);rng.seed(atoi(argv[5]));
    assert(p>0&&p<.5&&delta>0&&h>=delta&&n>1);
    array<double,4> sum{},ss{};
    for(int j=0;j<n;j++){
        w.clear(); w[0]=w[h]=0; // standard bridge suffices for all contrasts
        Fits f=tree(0,h);
        for(int i=0;i<4;i++){
            double x=(1+f[i].cost)/h;
            sum[i]+=x;ss[i]+=x*x;
        }
    }
    for(int i=0;i<4;i++){
        double m=sum[i]/n;
        printf("%g %g %g %d %s %g %.7f %.7f\n",p,h,delta,n,argv[5],price[i],m,sqrt(max(0.,ss[i]/n-m*m)/(n-1)));
    }
}
