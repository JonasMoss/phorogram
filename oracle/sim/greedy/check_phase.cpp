// Compare pruning against the direct definition using both children's full costs.
#define TEST_PHASE
#include "phase.cpp"
#include <cassert>
double direct(const vector<double>& w,double h,int i,int j){
    auto cost=[&](int a,int b){
        double l=(b-a)*h,z=w[b]-w[a];
        return l*l*l/12+z*z/(b-a);
    };
    double best=cost(i,j);
    int m=-1;
    for(int k=i+1;k<j;k++){
        double y=cost(i,k)+cost(k,j);
        if(y<best){m=k; best=y;}
    }
    if(m<0)return best;
    return direct(w,h,i,m)+direct(w,h,m,j);
}
int main(){
    mt19937_64 rng(7853);
    normal_distribution<double> Z;
    for(int n=1;n<=500;n++){
        vector<double> w(n+1);
        for(int i=1;i<=n;i++) w[i]=w[i-1]+Z(rng);
        for(double h:{.002,.01,.1,.25}){
            double a=direct(w,h,0,n),b=Tree{w,h}.loss(0,n);
            assert(abs(a-b)<1e-10);
        }
    }
    puts("2000 Brownian tree comparisons passed");
}
