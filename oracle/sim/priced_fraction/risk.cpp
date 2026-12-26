// Brownian recursion for a prescribed split. Independent random contrast at each node.
#include <array>
#include <cmath>
#include <cstdio>
#include <random>
#include <cstdlib>
using namespace std;
#ifdef WIDTH_STUDY
constexpr array<double,4> price{0,2,4,6};
#else
constexpr array<double,4> price{6,8,12,20};
#endif
using Vec = array<double,price.size()>;
struct Fit { Vec gain{}, cost{}; };
mt19937_64 rng;
normal_distribution<double> normal;
uniform_real_distribution<double> uniform;
double p,q,floorLength;
Fit tree(double h){
    Fit fit;
    fit.cost.fill(h*h*h/12); // exclude noise of the root mean
    if(h<=floorLength) return fit;
    double z=normal(rng), y=z+sqrt(p*q*h*h*h/4);
    Fit left=tree(p*h),right=tree(q*h);
    for(size_t i=0;i<price.size();++i){
        double gain=y*y-price[i]+left.gain[i]+right.gain[i];
        if(gain>0){
            fit.gain[i]=gain;
            fit.cost[i]=z*z+left.cost[i]+right.cost[i];
        }
    }
    return fit;
}
int main(int argc,char** argv){
    if(argc!=6){fprintf(stderr,"usage: risk p upper cutoff repetitions seed\n");return 1;}
    p=atof(argv[1]); q=1-p;
    double upper=atof(argv[2]); floorLength=atof(argv[3]);
    int n=atoi(argv[4]); rng.seed(atoi(argv[5]));
    if(!(p>0 && p<1 && upper>floorLength && floorLength>0 && n>1)) return 1;
    Vec sum{},ss{};
    for(int j=0;j<n;++j){
        double r=uniform(rng)<p*log(p)/(p*log(p)+q*log(q))?p:q;
        double h=upper*pow(r,uniform(rng));
        Fit t=tree(h);
        for(size_t i=0;i<price.size();++i){
            double x=(1+t.cost[i])/h;
            sum[i]+=x; ss[i]+=x*x;
        }
    }
    for(size_t i=0;i<price.size();++i){
        double m=sum[i]/n;
        printf("%.3g %g %g %d %s %g %.6f %.6f\n",p,upper,floorLength,n,argv[5],price[i],m,sqrt((ss[i]/n-m*m)/(n-1)));
    }
}
