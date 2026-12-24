// Same Brownian increments across eight log-spaced horizons. Compare identical interiors.
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>
using namespace std;
struct Score {
    double full=0, middle=0, bias=0, wide=0;
};
struct Fit {
    const vector<double>& w;
    double h;
    int lo,hi;
    Score s{};
    void tree(int i,int j) {
        int n=j-i;
        double l=n*h, u=w[j]-w[i], bias=l*l*l/12, best=bias;
        int m=-1;
        // Offset d is twice the distance to the midpoint, in mesh cells.
        for(int d=n%2;d<n;d+=2){
            double b=bias*.25+l*(d*h)*(d*h)/16;
            if(b>=best)break;
            double factor=4.*n/(double(n-d)*(n+d));
            double avg=(w[i]+w[j])*.5, z=d*(u/(2*n));
            int a=(j+i-d)/2;
            double x=w[a]-avg+z, y=w[a+d]-avg-z;
            double left=b+x*x*factor, right=b+y*y*factor;
            if(left<best){m=a;best=left;}
            if(right<best){m=a+d;best=right;}
        }
        if(m>=0){tree(i,m);tree(m,j);return;}
        double cost=bias+u*u/n;
        s.full+=cost;
        double p=max(0,min(j,hi)-max(i,lo))/double(n);
        s.middle+=p*cost;
        s.bias+=p*bias;
        if(l>.5)s.wide+=p;
    }
};
#ifndef TEST_HARMONICS
int main(int argc,char**argv){
    if(argc!=5)return 1;
    int r=atoi(argv[1]),L=atoi(argv[2]),R=atoi(argv[3]),seed=atoi(argv[4]),N=r*L;
    if(r<1 || L<32 || (L&(L-1)) || R<1)return 1;
    puts("rep,j,s,full,middle,bias,wide");
    #pragma omp parallel for schedule(dynamic)
    for(int rep=0;rep<R;rep++){
        mt19937_64 rng(seed+rep*1000003LL);
        normal_distribution<double> Z;
        double shift=generate_canonical<double,53>(rng);
        vector<double>w(2*N+1);
        for(int i=1;i<=2*N;i++)w[i]=w[i-1]+Z(rng);
        for(int j=0;j<8;j++){
            double phase=(j+shift)/8;
            int n=lround(N*exp2(phase));
            Fit f{w,1./r,8*r,N-8*r};
            f.tree(0,n);
            double scale=1./(L-16);
            printf("%d,%d,%.12g,%.12g,%.12g,%.12g,%.12g\n",rep,j,log2(double(n)/N),
                   f.s.full*r/n,f.s.middle*scale,f.s.bias*scale,f.s.wide*scale);
        }
    }
}
#endif
