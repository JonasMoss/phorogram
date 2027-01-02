// Exact multinomial sampling down the prescribed hierarchy, f(x)=1/2+x.
#include <cmath>
#include <cstdio>
#include <random>
#include <algorithm>
#include <cstdlib>
using namespace std;
mt19937_64 rng;
int n;
double w;
struct Fit {double gain,cost;};
Fit tree(double x,double h,int count){
    double y=double(count)/(n*h), b=.5+x+h/2;
    Fit leaf{0,h*((y-b)*(y-b)+h*h/12)};
    if(.4*h<w || !count) return leaf;
    int l=binomial_distribution<int>(count,.4*(.5+x+.2*h)/b)(rng);
    int r=count-l;
    auto a=tree(x,.4*h,l), c=tree(x+.4*h,.6*h,r);
    double g=2*((l?l*log(l/(.4*count)):0)+(r?r*log(r/(.6*count)):0))-6+a.gain+c.gain;
    return g>0 ? Fit{g,a.cost+c.cost} : leaf;
}
int main(int argc,char** argv){
    if(argc!=4)return 1;
    n=atoi(argv[1]); int reps=atoi(argv[2]); rng.seed(atoi(argv[3]));
    w=pow(n,-2./3);
    double J=.6*(pow(1.5,5./3)-pow(.5,5./3)), sum=0,ss=0;
    for(int i=0;i<reps;i++){
        double z=tree(0,1,n).cost/(w*J);
        sum+=z; ss+=z*z;
    }
    double m=sum/reps;
    printf("%d %d %s %.6f %.6f\n",n,reps,argv[3],m,sqrt((ss/reps-m*m)/(reps-1)));
}
