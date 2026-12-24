#define CHECK_CUTS
#include "affine.cpp"
int main(){
    mt19937_64 g(893);
    uniform_real_distribution<double> U;
    for(int j=0;j<2000;j++){
        Trial s; s.n=1+g()%60;
        for(int i=0;i<s.n;i++)s.x.push_back(U(g));
        sort(s.x.begin(),s.x.end());
        Knot a={0,0},b={1,s.n};
        if(j%2){
            a.x=.8*U(g);
            b.x=a.x+(1-a.x)*U(g);
            a.k=lower_bound(s.x.begin(),s.x.end(),a.x)-s.x.begin();
            b.k=lower_bound(s.x.begin(),s.x.end(),b.x)-s.x.begin();
        }
        auto k=s.cut(a,b);
        double y=k.x==b.x?s.cost(a,b):s.cost(a,k)+s.cost(k,b);
        assert(y<=s.cost(a,b)+1e-12);
        for(int i=a.k;i<=b.k;i++){
            double l=i==a.k?a.x:s.x[i-1], r=i==b.k?b.x:s.x[i];
            for(int m=0;m<=100;m++){
                Knot z={l+(r-l)*(m/100.),i};
                if(z.x>a.x && z.x<b.x)assert(y<=s.cost(a,z)+s.cost(z,b)+1e-12);
            }
        }
    }
    printf("2000 random bins passed\n");
}
