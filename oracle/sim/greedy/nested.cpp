// Hold the underlying path, phase shift and base length fixed as the mesh changes.
#define TEST_HARMONICS
#include "harmonics.cpp"
int main(int argc,char**argv){
    if(argc!=4)return 1;
    int L=atoi(argv[1]),R=atoi(argv[2]),seed=atoi(argv[3]),N=256*L;
    if(L<32 || (L&(L-1)) || R<1)return 1;
    puts("r,rep,j,s,full,middle,bias,wide");
    #pragma omp parallel for schedule(dynamic)
    for(int rep=0;rep<R;rep++){
        mt19937_64 rng(seed+rep*1000003LL);
        normal_distribution<double> Z;
        double shift=generate_canonical<double,53>(rng);
        vector<double> w(2*N+1);
        for(int i=1;i<=2*N;i++)w[i]=w[i-1]+Z(rng);
        for(int r:{256,128,64,32}){
            if(r<256)for(int i=1;i<=2*L*r;i++) w[i]=w[i*2]/sqrt(2.);
            for(int j=0;j<8;j++){
                double phase=(j+shift)/8;
                int n=lround(r*L*exp2(phase));
                Fit f{w,1./r,8*r,r*(L-8)};
                f.tree(0,n);
                double scale=1./(L-16);
                printf("%d,%d,%d,%.12g,%.12g,%.12g,%.12g,%.12g\n",r,rep,j,log2(double(n)/(r*L)),
                       f.s.full*r/n,f.s.middle*scale,f.s.bias*scale,f.s.wide*scale);
            }
        }
    }
}
