// Independent exhaustive evaluation and cropping of each final leaf.
#define TEST_HARMONICS
#include "harmonics.cpp"
#include <cassert>
void slow(const vector<double>& w,int i,int j,int r,int lo,int hi,Score& out){
    auto cost=[&](int a,int b){
        double l=double(b-a)/r,z=w[b]-w[a];
        return l*l*l/12+z*z/(b-a);
    };
    double best=cost(i,j);
    int m=-1;
    for(int k=i+1;k<j;k++){
        double y=cost(i,k)+cost(k,j);
        if(y<best){best=y;m=k;}
    }
    if(m>0){
        slow(w,i,m,r,lo,hi,out);
        slow(w,m,j,r,lo,hi,out);
        return;
    }
    out.full+=best;
    for(int k=i;k<j;k++)if(lo<=k && k<hi){
        out.middle+=best/(j-i);
        out.bias+=pow(double(j-i)/r,3)/(12*(j-i));
        if(2*(j-i)>r)out.wide+=1./(j-i);
    }
}
int main(){
    mt19937_64 rng(54321);
    normal_distribution<double> normal;
    for(int n=1;n<=500;n++){
        vector<double>w(n+1);
        for(int i=1;i<=n;i++) w[i]=w[i-1]+normal(rng);
        int lo=rng()%n,hi=lo+1+rng()%(n-lo);
        for(int r:{4,32,128,256}){
            Fit f{w,1./r,lo,hi};
            f.tree(0,n);
            Score s;
            slow(w,0,n,r,lo,hi,s);
            assert(abs(s.full-f.s.full)<1.e-9 && abs(s.middle-f.s.middle)<1.e-9);
            assert(abs(s.bias-f.s.bias)<1.e-9 && abs(s.wide-f.s.wide)<1.e-9);
        }
    }
    puts("2000 full and cropped tree checks passed");
}
