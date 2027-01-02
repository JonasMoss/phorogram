// Likelihood above the deterministic two-point cutoff. No artificial depth cap.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>
using namespace std;
struct Fit {double gain,cost; int bins;};
using Row=array<array<Fit,2>,2>;
array<double,2> price{6,9}, menu;
vector<double> x;
int n;
Row go(double a,double b,int start,int end,double floor){
    const int count=end-start;
    double h=b-a;
    assert(h>0);
    double e=count/(n*h)-(.5+(a+b)/2);
    Fit leaf{0,h*(e*e+h*h/12),1};
    Row fit;for(auto &row:fit)row.fill(leaf);
    if(count<=2)return fit;
    double best=-1;
    for(double p:menu){
        if(h*min(p,1-p)<floor-1e-13)continue;
        double c=a+p*h;
        int mid=lower_bound(x.begin()+start,x.begin()+end,c)-x.begin();
        int l=mid-start,r=end-mid;
        double g=2*((l?l*log(l/(p*count)):0)+(r?r*log(r/((1-p)*count)):0));
        Row left=go(a,c,start,mid,floor),right=go(c,b,mid,end,floor);
        for(int m=0;m<2;m++){
            if(m && g<=best+1e-11)continue;
            for(int k=0;k<2;k++){
                Fit L=left[m][k],R=right[m][k];
                double gain=g-price[k]+L.gain+R.gain;
                if(m)fit[m][k]=leaf;
                if(gain>fit[m][k].gain+1e-11) fit[m][k]={gain,L.cost+R.cost,L.bins+R.bins};
            }
        }
        best=max(best,g);
    }
    return fit;
}
int main(int argc,char **argv){
    if(argc!=6)return 1;
    n=atoi(argv[1]);int reps=atoi(argv[2]);mt19937_64 rng(atoi(argv[3]));
    menu={atof(argv[4]),atof(argv[5])};
    assert(n>2 && reps>1 && 0<menu[0] && menu[0]<menu[1] && menu[1]<1);
    assert(price[0]>=-4*log(min(menu[0],1-menu[1])));
    uniform_real_distribution<double> U;
    double J=.6*(pow(1.5,5./3)-pow(.5,5./3));
    double sum[2][2][3]={},ss[2][2][3]={};
    x.resize(n);
    for(int i=0;i<reps;++i){
        for(double &v:x)v=sqrt(.25+2*U(rng))-.5;
        sort(x.begin(),x.end());
        Row free=go(0,1,0,n,0), limited=go(0,1,0,n,pow(n,-2./3));
        for(int k=0;k<2;k++){
            assert(free[0][k].gain+1e-7>=limited[0][k].gain);
            assert(free[0][k].gain+1e-7>=free[1][k].gain);
            for(int m=0;m<2;m++){
                double a=free[m][k].cost,b=limited[m][k].cost;
                double vals[]={a,b,a-b};
                for(int j=0;j<3;j++){
                    double z=vals[j]*pow(n,2./3)/J;
                    sum[m][k][j]+=z;ss[m][k][j]+=z*z;
                }
            }
        }
    }
    for(int m=0;m<2;m++)for(int k=0;k<2;k++){
        printf("%g %g %d %d %s %s %g",menu[0],menu[1],n,reps,argv[3],m?"cart":"global",price[k]);
        for(int j=0;j<3;j++){
            double z=sum[m][k][j]/reps;
            printf(" %.7f %.7f",z,sqrt(max(0.,ss[m][k][j]/reps-z*z)/(reps-1)));
        }
        puts("");
    }
}
