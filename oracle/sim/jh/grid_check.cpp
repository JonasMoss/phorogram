// The residual rule on the grid of the theorem (G = 2^(m+m/4+1) cells) and on finer grids.
// g++ -O3 -std=c++17 grid_check.cpp -o grid_check;  ./grid_check law n reps seed
// One line for each sample: losses of
//   free        the best histogram on the finest grid (16 G cells)
//   grid        the best histogram on the G-grid
//   pinned      the best histogram on the G-grid with all forced cuts
//   r1 r4 r16   the residual rule on G, 4G and 16G cells
#include "intrinsic.cpp"

int main(int argc,char** argv){
    int law=stoi(argv[1]),n=stoi(argv[2]),reps=stoi(argv[3]);
    mt19937_64 rng(stoull(argv[4]));
    int m=1; while(pow(8.,m)<n)m++;
    int K=1<<m, G=1<<(m+m/4+1), top=16*G;
    auto cdf=[&](double x){
        switch(law){
        case 0: return (x+x*x)/2;                           // 1/2+x
        case 1: return x+.8*sin(2*M_PI*x)/(2*M_PI);          // 1+0.8 cos 2 pi x
        case 2: return x+.8*sin(4*M_PI*x)/(4*M_PI);          // 1+0.8 cos 4 pi x
        default: return (1-exp(-4*x))/(1-exp(-4.));}         // exponential, rate 4
    };
    Vec F(top+1);
    for(int j=0;j<=top;j++)F[j]=cdf(double(j)/top);
    double norm=law==0?13./12:law<3?1.32:2*(1-exp(-8.))/pow(1-exp(-4.),2);
    auto coarse=[&](const auto& p,int c){
        typename decay<decltype(p)>::type q;
        for(int j=0;j<=top;j+=c)q.push_back(p[j]);
        return q;
    };
    for(int r=0;r<reps;r++){
        Cuts p(top+1);
        for(int i=0;i<n;i++){
            double u=generate_canonical<double,53>(rng);
            int j=upper_bound(F.begin(),F.end(),u)-F.begin();
            p[min(j,top)]++;
        }
        for(int j=1;j<=top;j++)p[j]+=p[j-1];
        printf("%d,%d,%d,%d,%.8g",law,n,G,r,norm+contrast(fit(p,{0,top},&F),p,F));
        double rule[3]; int k0=0,s0=0,bins=0; double pinned=0,grid=0;
        for(int h=0;h<3;h++){
            int c=16>>(2*h);
            auto q=coarse(p,c); auto Q=coarse(F,c);
            int g=q.size()-1,k=1; double best=INFINITY;
            for(int t=1;t<=K/2;t*=2){ double v=scale_score(q,t); if(v<best){best=v;k=t;} }
            int s=2; while(4*k*s*s<=K)s*=2;
            auto path=intrinsic(q,k,s);
            rule[h]=norm+contrast(path,q,Q);
            if(!h){
                k0=k; s0=s; bins=path.size()-1;
                Cuts edges; for(int e=0;e<=g;e+=g/(k*s))edges.push_back(e);
                pinned=norm+contrast(fit(q,edges,&Q),q,Q);
                grid=norm+contrast(fit(q,{0,g},&Q),q,Q);
                assert(grid<=pinned+1e-10 && pinned<=rule[0]+1e-10);
            }
        }
        printf(",%.8g,%.8g,%.8g,%.8g,%.8g,%d,%d,%d\n",grid,pinned,rule[0],rule[1],rule[2],k0,s0,bins);
    }
}
