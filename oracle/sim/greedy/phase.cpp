// Brownian split trees on nested meshes of the same Brownian path.
// phase <cells per base unit> <base length> <replicates> <seed>
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>
using namespace std;
struct Tree {
    const vector<double>& w;
    double h;
    double loss(int i,int j) const {
        double l=(j-i)*h, u=w[j]-w[i], bias=l*l*l/12;
        double best=bias;
        int m=-1;
        // Visit in order of distance from centre. All remaining costs
        // are bounded below by approximation error alone.
        for(int d=(j-i)%2;d<j-i;d+=2){
            double b=bias*.25+l*(d*h)*(d*h)/16;
            if(b>=best)break;
            for(int k=(j+i-d)/2;k<=(j+i+d)/2;k+=max(1,d)){
                double t=double(k-i)/(j-i);
                double z=w[k]-w[i]-u*t;
                double v=b+z*z/((j-i)*t*(1-t));
                if(v<best){m=k;best=v;}
            }
        }
        if(m<0)return bias+u*u/(j-i);
        return loss(i,m)+loss(m,j);
    }
};
#ifndef TEST_PHASE
int main(int argc,char**argv){
    if(argc!=5)return 1;
    int r=atoi(argv[1]),L=atoi(argv[2]),R=atoi(argv[3]),seed=atoi(argv[4]),N=r*L;
    puts("r,L,rep,phase,cost");
    #pragma omp parallel for schedule(dynamic)
    for(int rep=0;rep<R;rep++){
        mt19937_64 rng(seed+rep*1000003LL);
        normal_distribution<double> Z;
        vector<double>w(2*N+1);
        for(int i=1;i<=2*N;i++)w[i]=w[i-1]+Z(rng);
        for(int div : {1,4,16,64}){
            int grid=r/div;
            if(grid==0) break;
            if(div>1)for(int k=1;k<=2*grid*L;k++)w[k]=w[4*k]*.5;
            for(int j=0;j<=8;j++){
                double l=L*exp2(j/8.);
                int m=lround(l*grid);
                double value=Tree{w,1./grid}.loss(0,m)*grid/m;
                printf("%d,%d,%d,%d,%.12g\n",grid,L,rep,j,value);
            }
        }
    }
}
#endif
