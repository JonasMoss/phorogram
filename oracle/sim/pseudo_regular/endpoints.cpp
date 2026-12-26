// Re-solve consecutive sections of a long zero set with all joins forced.
#define RATIO_LIBRARY
#include "ratio.cpp"
int main(int argc,char**argv){
    int depth=12;
    double h=ldexp(1.,-depth), local;
    int count=round(120/sqrt(M_PI*h/8));
    for(int seed=61000;seed<61060;seed++){
        auto z=zeros(8*count,seed,local,h);
        for(int b: {1,2,4,8,16,32}){
            Fit f;
            for(int i=0;i<b;i++){
                vector<Point> zz(z.begin()+i*8*count/b,z.begin()+(i+1)*8*count/b+1);
                auto a=solve(zz,1,h,12);
                f.b+=a.b; f.wide+=a.wide; f.grid+=a.grid; f.tight+=a.tight;
            }
            printf("%d %d %.9f %.9f %.9f %.9f %.9f\n",seed,b,local,f.b,f.wide,f.grid,f.tight);
        }
        if(seed<61020){
            for(int cap:{6,24,48}){
                auto f=solve(z,1,h,cap);
                printf("%d %d %.9f %.9f %.9f %.9f %.9f\n",seed,-cap,local,f.b,f.wide,f.grid,f.tight);
            }
        }
        fflush(stdout);
    }
}
