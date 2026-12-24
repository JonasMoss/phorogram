// Grow with lambda times the cubic term, always score with weight 1.
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>
using namespace std;
struct Parts {
    double bias=0, mass=0;
};
struct Tilt {
    const vector<double>& w;
    int r;
    double weight;
    int cut(int i,int j) const {
        int n=j-i, m=-1;
        double l=double(n)/r, bias=weight*l*l*l/12, best=bias;
        double avg=(w[j]+w[i])/2, slope=(w[j]-w[i])/(2*n);
        for(int d=n%2;d<n;d+=2){
            double b=bias*.25+weight*l*d*d/(16.*r*r);
            if(b>=best) break;
            double factor=4.*n/(double(n-d)*(n+d));
            int a=(j+i-d)/2;
            double x=w[a]-avg+d*slope,y=w[a+d]-avg-d*slope;
            double left=b+x*x*factor,right=b+y*y*factor;
            if(left<best){best=left;m=a;}
            if(right<best){best=right;m=a+d;}
        }
        return m;
    }
    void tree(int i,int j,Parts& p) const {
        int m=cut(i,j);
        if(m>=0){tree(i,m,p); tree(m,j,p);return;}
        double l=double(j-i)/r, u=w[j]-w[i];
        p.bias+=l*l*l/12; p.mass+=u*u/(j-i);
    }
};
#ifndef TEST_TILT
int main(int argc,char**argv){
    if(argc!=5)return 1;
    int res=atoi(argv[1]),L=atoi(argv[2]),R=atoi(argv[3]),seed=atoi(argv[4]);
    if(res<64 || L<1 || R<1)return 1;
    vector<double> weights = getenv("CONFIRM_TILT") ? vector<double>{.91,.95,1.,1.05,1.09} : vector<double>{.64,.8,.95,.99,1.,1.01,1.05,1.25,1.5625};
    puts("rep,r,length,lambda,bias,mass");
    #pragma omp parallel for schedule(dynamic)
    for(int rep=0;rep<R;rep++){
        mt19937_64 rng(seed+rep*1000003LL);
        normal_distribution<double> Z;
        int m=lround(L*exp2(generate_canonical<double,53>(rng))*res);
        vector<double>w(m+1);
        for(int i=1;i<=m;i++)w[i]=w[i-1]+Z(rng);
        for(int r=res;r>=64;r/=4){
            if(r<res)for(int i=1;i<=m;i++) w[i]=w[4*i]*.5;
            for(double lam:weights){
                Parts p;
                Tilt{w,r,lam}.tree(0,m,p);
                printf("%d,%d,%.10g,%.6g,%.12g,%.12g\n",rep,r,double(m)/r,lam,p.bias*r/m,p.mass*r/m);
            }
            m/=4;
        }
    }
}
#endif
