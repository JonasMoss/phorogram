#define RATIO_LIBRARY
#include "ratio.cpp"
#include <cassert>
#include <array>
#include <iostream>

using Quad=array<double,4>;
Quad reference(vector<Point> p,double mesh,double limit){
    // Enumerate every possible predecessor and all possible middle knots.
    int n=p.size(); vector<Quad> dp(n);
    auto frac=[&](int i){return p[i].j+p[i].frac;};
    auto diff=[&](int i,int j){return (p[j].j-p[i].j)*mesh;};
    for(int k=1;k<n;++k){
        dp[k].fill(1e100);
        for(int i=0;i<k;++i){
            double L=diff(i,k), gaps=0;
            for(int j=i;j<k;++j)gaps+=cube(diff(j,j+1))/12;
            for(int u=0;u<4;++u)
                dp[k][u]=min(dp[k][u],dp[i][u]+1+(cube(L)/12-gaps));
            if(L>limit)continue;
            for(int j=i+1;j<k;j++){
                auto e=abs(p[i].j+p[k].j-2*p[j].j);
                // Strict rule only tests the first cell at or above the
                // grid midpoint and its predecessor.
                bool candidate = j==i+1 || 2*p[j-1].j<p[i].j+p[k].j;
                bool ok[]={false,e<=1,e==0,candidate && fabs(frac(i)+frac(k)-2*frac(j))<=.25};
                for(int u=1;u<4;++u) if(ok[u])
                    dp[k][u]=min(dp[k][u],dp[i][u]+1+(cube(L)/48-gaps));
            }
        }
    }
    return dp.back();
}

int main(){
    mt19937_64 gen(33000);
    for(int l=0;l<5000;l++){
        vector<Point> p{{0,0}};
        int m=gen()%31+2;
        for(int j=1;j<=m;j++)
            p.push_back({p.back().j+1+I(gen()%(l%32+1)),generate_canonical<double,53>(gen)});
        double mesh=ldexp(1.,-int(1+gen()%10));
        Fit f=solve(p,1,mesh,12);
        auto a=reference(p,mesh,12);
        Quad b={f.b,f.wide,f.grid,f.tight};
        for(int k=0;k<4;++k)assert(abs(a[k]-b[k])<1e-7);
    }
    cout<<"5000 cases passed for all three pair rules and the bin baseline.\n";
    // The arcsine law gives P(there is a zero in [a,a+1]).
    int cnt[3]={},cells[]={1,4,16};
    double unused;
    for(int j=0;j<100000;j++){
        auto z=zeros(18,j+71000,unused,1.);
        for(auto p:z)for(int k=0;k<3;k++)cnt[k]+=p.j==cells[k];
    }
    for(int i=0;i<3;i++){
        double p=2/M_PI*atan(1/sqrt(cells[i])),observed=cnt[i]/1e5;
        cout<<cells[i]<<" "<<observed<<" vs "<<p<<"\n";
        assert(abs(observed-p)<5*sqrt(p*(1-p)/1e5));
    }
}
