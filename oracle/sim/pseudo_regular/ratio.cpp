// Simulate the first Brownian zero in successive occupied cells.
// Output one paired record per independent path and resolution.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>
using namespace std;
using I = int64_t;
struct Point{ I j; double frac; };
double cube(double x){return x*x*x;}
vector<Point> zeros(int n, uint64_t seed, double &local, double mesh){
    mt19937_64 rng(seed);
    vector<Point> z{{0,0}};
    local=0;
    for(int i=0;i<n;i++){
        double u=1-z.back().frac;
        local+=sqrt(mesh*u*2/M_PI);
        double c=tan(M_PI_2*generate_canonical<double,53>(rng));
        double v=u*c*c;
        if(v>1e16) abort();
        z.push_back({z.back().j+1+(I)v,v-floor(v)});
    }
    return z;
}
struct Fit{ double b=0,wide=0,grid=0,tight=0; };
Fit solve(const vector<Point>& z,I step,double mesh,double limit) {
    vector<I> a; vector<double> x;
    for(auto p:z){
        I j=p.j/step;
        if(a.empty()||j!=a.back()){
            a.push_back(j); x.push_back(double(p.j%step+p.frac)/step);
        }
    }
    int n=a.size();
    vector<Fit> dp(n);
    vector<double> pref(n);
    int lo=0;
    for(int k=1;k<n;k++){
        double gap=(a[k]-a[k-1])*mesh;
        pref[k]=gap>limit?0:pref[k-1]+cube(gap)/12;
        // Last single bin. Compute its excess by adding gaps from the right.
        double b=1e100,r=b,g=b,t=b,ex=0;
        int mid=k-1;
        for(int i=k-1;i>=0;i--){
            double len=(a[k]-a[i])*mesh;
            if(i+1<k){
                ex+=(a[i+1]-a[i])*mesh*((a[k]-a[i+1])*mesh)*len*.25;
                double save=(a[mid]-a[i])*mesh*((a[k]-a[mid])*mesh)*len*.25;
                if(save>1) break; // this split also beats all earlier starts
                if((a[k]-a[i+1])>(a[i+1]-a[i])) mid=i+1;
            }
            double c=1+ex;
            b=min(b,dp[i].b+c); r=min(r,dp[i].wide+c);
            g=min(g,dp[i].grid+c); t=min(t,dp[i].tight+c);
        }
        while((a[k]-a[lo])*mesh>limit)++lo;
        mid=k-1;
        for(int i=k-2;i>=lo;i--){
            I span=a[k]-a[i];
            while(mid>i+1 && 2*(a[k]-a[mid-1])<=span) --mid;
            I err=span-2*(a[k]-a[mid]);
            // mid is the right neighbour of the midpoint (possibly k-1).
            if(err < -2 || (err>2 && (mid<=i+1 || 2*(a[k]-a[mid-1])-span>2))) continue;
            double L=span*mesh;
            double c=1+cube(L)/48-(pref[k]-pref[i]);
            if(err==0) g=min(g,dp[i].grid+c);
            if(fabs(err+2*x[mid]-x[k]-x[i])<=.25 ||
               (mid>i+1 && fabs(double(span-2*(a[k]-a[mid-1]))+2*x[mid-1]-x[k]-x[i])<=.25))
                t=min(t,dp[i].tight+c);
            if(abs(err)<=1 || (mid>i+1 && 2*(a[k]-a[mid-1])-span<=1)) r=min(r,dp[i].wide+c);
        }
        dp[k]={b,r,g,t};
    }
    return dp.back();
}
#ifndef RATIO_LIBRARY
int main(int argc,char**argv){
    if(argc!=7)return 1;
    int depth=atoi(argv[1]),reps=atoi(argv[2]),first=atoi(argv[3]);
    double length=atof(argv[4]),limit=atof(argv[5]); int skip=atoi(argv[6]);
    double mesh=ldexp(1.,-depth);
    int n=round(length/sqrt(M_PI*mesh/8));
    for(int rep=first;rep<first+reps;rep++){
        double local;
        auto z=zeros(n,rep,local,mesh);
        for(int j=depth;j>=6;j-=skip){
            Fit f=solve(z,I(1)<<(depth-j),ldexp(1.,-j),limit);
            printf("%d %d %.8f %.9f %.9f %.9f %.9f\n",rep,j,local,f.b,f.wide,f.grid,f.tight);
        }
        fflush(stdout);
    }
}
#endif
