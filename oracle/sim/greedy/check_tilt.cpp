// Independent implementation, using total two-child cost at every legal cut.
#define TEST_TILT
#include "tilt.cpp"
#include <cassert>
Parts direct(const vector<double>& w,int r,int i,int j,double lambda){
    auto bin=[&](int a,int b){
        double u=w[b]-w[a], l=(b-a)/double(r);
        return Parts{l*l*l/12,u*u/(b-a)};
    };
    auto p=bin(i,j);
    double best=lambda*p.bias+p.mass;
    int m=-1;
    for(int k=i+1;k<j;k++){
        auto a=bin(i,k),b=bin(k,j);
        double v=lambda*(a.bias+b.bias)+a.mass+b.mass;
        if(v<best){best=v;m=k;}
    }
    if(m<0)return p;
    auto a=direct(w,r,i,m,lambda),b=direct(w,r,m,j,lambda);
    return Parts{a.bias+b.bias,a.mass+b.mass};
}
int main(){
    mt19937_64 rng(9801);
    normal_distribution<double> normal;
    for(int n=1;n<=500;n++){
        vector<double>w(n+1);
        for(int i=1;i<=n;i++)w[i]=w[i-1]+normal(rng);
        for(double lam:{.64,.91,1.,1.09,1.5625}){
            Parts p;
            Tilt{w,32,lam}.tree(0,n,p);
            auto q=direct(w,32,0,n,lam);
            assert(abs(p.bias-q.bias)<1e-10 && abs(p.mass-q.mass)<1e-10);
        }
    }
    vector<double>w{0,0,1,.25,0};
    Parts left,right;
    Tilt{w,1,.99999}.tree(0,4,left);
    Tilt{w,1,1.00001}.tree(0,4,right);
    assert(abs(right.bias+right.mass-left.bias-left.mass-33./32)<1e-12);
    puts("2500 tree checks and the four-cell jump passed");
}
