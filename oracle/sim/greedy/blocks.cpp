// Project onto empirical histograms, optionally retaining a subsequence of anchors.
// Prefix masses p (observed) and g (target) on an equally spaced grid.
// Returned scores omit the common integral of target squared.
#include <algorithm>
#include <limits>
#include <vector>
using namespace std;
extern "C" void blocks(int n,double dx,const double *p,const double *g,
                       int m,const int *a,double *result){
    const double inf=numeric_limits<double>::infinity();
    vector<double> q(n+1), d(n+1), subset(m+1,inf);
    for(int i=0;i<=n;i++) q[i]=p[i]-2*g[i];
    auto cost=[&](int i,int j){return (p[j]-p[i])*(q[j]-q[i])/((j-i)*dx);};
    auto paths=[&](int s,int end){
        d[s]=0;
        for(int j=s+1;j<=end;j++){
            double best=inf;
            for(int i=s;i<j;i++) best=min(best,d[i]+cost(i,j));
            d[j]=best;
        }
    };
    vector<vector<double>> dp(4,vector<double>(m+1,inf));
    for(auto& row:dp)row[0]=0;
    double greedy=0;
    subset[0]=0;
    for(int i=0;i<m;i++){
        greedy+=cost(a[i],a[i+1]);
        for(int j=i+1;j<=m;j++)
            subset[j]=min(subset[j],subset[i]+cost(a[i],a[j]));
        int last=min(i+8,m);
        paths(a[i],a[last]);
        for(int t=0;t<4;t++)
            for(int j=i+1;j<=min(i+(1<<t),last);j++)
                dp[t][j]=min(dp[t][j],dp[t][i]+d[a[j]]);
    }
    paths(0,n);
    result[0]=greedy;
    result[1]=subset[m];
    for(int t=0;t<4;t++)result[2+t]=dp[t][m];
    result[6]=d[n];
}
