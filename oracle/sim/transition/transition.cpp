// Adapted from finegrid/finegrid.cpp. No truncation of the predecessor set.
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <random>
#include <vector>
using namespace std;
#ifdef PRECISE
using Real=long double;
#else
using Real=double;
#endif
struct DP {
    int n,G;
    Real theta,tol;
    vector<Real> v,inv;
    vector<int> count,par,cum;
    DP(int n,int G,Real slope):n(n),G(G),theta(n*slope/G/G),
        tol(Real(1e-14)*n*n/G),v(G+1,1e100),inv(G+1),count(G+1),par(G+1),cum(G+1) {
        for(int j=1;j<=G;j++) inv[j]=Real(1)/j;
    }
    bool better(Real a,int c,Real b,int d) {
        return a<b-tol || (abs(a-b)<=tol && c<d);
    }
    // Fixed number k of observations. Convexity of k^2/(j-i) makes
    // the best predecessor nondecreasing in j within this gap pair.
    void dc(int l,int r,int a,int b,int k) {
        if(l>r) return;
        int j=(l+r)/2, p=a;
        Real best=1e100,kk=Real(k)*k,t=theta*k;
        for(int i=a;i<=b;i++) {
            Real cost=v[i]+kk*inv[j-i]-t*(i+j);
            if(better(cost,count[i],best,count[p])) {best=cost;p=i;}
        }
        if(better(best,count[p]+1,v[j],count[j])) {
            v[j]=best;par[j]=p;count[j]=count[p]+1;
        }
        dc(l,j-1,a,p,k);
        dc(j+1,r,p,b,k);
    }
    void solve(const vector<double>& x,bool brute=false) {
        vector<int> lo{0};
        for(double y:x) cum[min(G,1+int(y*G))]++;
        for(int j=1;j<=G;j++) {
            if(cum[j]) lo.push_back(j);
            cum[j]+=cum[j-1];
        }
        lo.push_back(G+1);
        v[0]=0;
        if(brute) {
            for(int j=1;j<=G;j++) for(int i=0;i<j;i++) {
                int k=cum[j]-cum[i],c=count[i]+(k>0);
                Real val=v[i]+Real(k)*k/(j-i)-theta*k*(i+j);
                if(better(val,c,v[j],count[j])) {v[j]=val;count[j]=c;par[j]=i;}
            }
            return;
        }
        for(int g=0;g+1<int(lo.size());g++) {
            int l=lo[g],r=lo[g+1]-1;
            for(int h=g-1;h>=0;h--) dc(l,r,lo[h],lo[h+1]-1,cum[l]-cum[lo[h]]);
            for(int j=l+1;j<=r;j++) if(better(v[j-1],count[j-1],v[j],count[j])) {
                v[j]=v[j-1];par[j]=j-1;count[j]=count[j-1];
            }
        }
    }
};
int main(int argc,char** argv) {
    if(argc<4) return 1;
    int n=atoi(argv[1]), reps=atoi(argv[2]),last=atoi(argv[3]);
    printf("n,s,rep,power,G,total,low,high\n");
    #pragma omp parallel for schedule(dynamic)
    for(int idx=0;idx<3*reps;idx++){
        int s10=idx/reps==0?6:(idx/reps==1?10:16),rep=idx%reps+(argc>6?atoi(argv[6]):0);
        double s=s10/10.,a=1-s/2;
        mt19937_64 rng(739451ULL+10000000ULL*n+s10*100000+rep);
        vector<double> x(n);
        for(auto& y:x) {
            double p=generate_canonical<double,53>(rng);
            y=2*p/(a+sqrt(a*a+2*s*p));
        }
        for(int e=argc>4?atoi(argv[4]):-10;e<=last;e+=2) {
            int G=max(2,int(round(ldexp(double(n)*n,e)*(argc>5 && argv[5][0]=='m'?125.0/64:1.0)/s)));
            DP d(n,G,Real(s10)/10);
            d.solve(x);
            if(n<=32) {
                DP b(n,G,Real(s10)/10);
                b.solve(x,true);
                if(abs(d.v[G]-b.v[G])>10*d.tol || d.count[G]!=b.count[G]) abort();
            }
            int low=0,high=0;
            for(int j=G;j;j=d.par[j]) {
                int i=d.par[j];
                if(d.cum[i]==d.cum[j]) continue;
                long long delta=1LL*s10*(i+j-G);
                if(delta>=-4LL*G && delta<(argc>5?5LL:4LL)*G) (delta<0?low:high)++;
            }
            printf("%d,%.1f,%d,%d,%d,%d,%d,%d\n",n,s,rep,e,G,d.count[G],low,high);
        }
    }
}
