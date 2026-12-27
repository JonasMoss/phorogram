// Paired endpoint-stride sweep.
#define CART_SWEEP
#include "blocks.cpp"
#include <cassert>

// Overlapping power-of-two ranges cover a search window. A winner must
// lie on its upper or lower hull, including in each subrange containing it.
struct Hulls {
    struct Pair { std::vector<int> low, high; };
    std::vector<std::vector<Pair>> table;
    const Tree& t;
    long double slope(int i,int j) const {
        return ((long double)t.w[j]-t.w[i])/(j-i)+0.5L*t.mesh*t.mesh*(i+j);
    }
    void append(std::vector<int>& v,int k,int sign) const {
        while (v.size()>1) {
            int i=v[v.size()-2], j=v.back();
            if (sign*(slope(i,j)-slope(j,k))<=1e-15L) break;
            v.pop_back();
        }
        v.push_back(k);
    }
    Hulls(const Tree& tree,int maxD): t(tree) {
        int n=t.w.size();
        table.emplace_back(n);
        for(int i=0;i<n;i++) table[0][i]={{i},{i}};
        for(int d=2;d<=maxD/2+1;d*=2){
            auto& prev=table.back();
            std::vector<Pair> next(n-d+1);
            for(int i=0;i<=n-d;i++){
                next[i]=prev[i];
                for(int k:prev[i+d/2].low) append(next[i].low,k,1);
                for(int k:prev[i+d/2].high) append(next[i].high,k,-1);
            }
            table.push_back(std::move(next));
        }
    }
    Tree::Split query(int a,int b) const {
        int n=b-a, lo=a+(n+3)/4, hi=b-(n+3)/4;
        int level=31-__builtin_clz(unsigned(hi-lo+1));
        int last=hi+1-(1<<level);
        double r=t.mesh*n, scale=r*r*r/4, best=-1, noise=0;
        int cut=0;
        auto test=[&](int k) {
            double p=double(k-a)/n, v=p*(1-p);
            double z=(p*(t.w[b]-t.w[a])-(t.w[k]-t.w[a]))/std::sqrt(r*v);
            double y=std::sqrt(scale*v)+z;
            if (y*y>best || (y*y==best && k<cut)) {
                best=y*y; cut=k; noise=z*z;
            }
        };
        auto& left=table[level][lo];
        auto& right=table[level][last];
        for(int k:left.low) test(k);
        for(int k:left.high) test(k);
        if(last!=lo){
            for(int k:right.low) if(k>=lo+(1<<level)) test(k);
            for(int k:right.high) if(k>=lo+(1<<level)) test(k);
        }
        return {cut,noise,0};
    }
};

int main(int argc,char** argv){
    if(argc!=6) return 1;
    int m=std::stoi(argv[1]), B=std::stoi(argv[2]), R=std::stoi(argv[3]);
    int reps=std::stoi(argv[4]), seed=std::stoi(argv[5]);
    if(m<8 || m%8 || R<4 || R%4 || B<R || B%(R/4) || reps<2) return 1;
    int n=m*B, M=m*R;
    Tree t{2*std::cbrt(6.)/m,std::vector<double>(n+1)};
    t.cutoffCells=m/8;
    std::mt19937_64 rng(seed);
    std::normal_distribution<double> normal;
    std::vector<int> strides;
    for(int d=1;d<=M/4 && !(M/4%d) && !(n%d);d*=2) strides.push_back(d);
    std::vector<std::array<Mean,6>> stats(strides.size());
    for(int rep=0;rep<reps;rep++){
        for(int j=1;j<=n;j++) t.w[j]=t.w[j-1]+std::sqrt(t.mesh)*normal(rng);
        double one=(t.visit(0,n,0).lower+t.w[n]*t.w[n]/(n*t.mesh))/B;
        Hulls h(t,M);
        std::vector<std::vector<double>> cost(M+1);
        for(int d=1;d<=M;d++){
            cost[d].resize(n-d+1);
            if(d<=m/8) continue;
            double r=d*t.mesh,bias=r*r*r/12;
            for(int i=0;i<=n-d;i++){
                auto z=h.query(i,i+d);
                if(n<=512 || (i==d%13 && d%31==0)) {
                    auto ref=t.winner(i,i+d,r,bias);
                    assert(z.cut==ref.cut && z.noise==ref.noise);
                }
                int k=z.cut;
                cost[d][i]=std::min(bias,z.noise+cost[k-i][i]+cost[i+d-k][k]);
            }
        }
        double fixed=0;
        for(int i=0;i<n;i+=M/4){
            int d=M/4;
            double x=t.w[i+d]-t.w[i];
            fixed+=std::min(8.*d/m,cost[d][i]+x*x/(d*t.mesh))/B;
        }
        double freeCost=0,prev=0;
        for(size_t j=0;j<strides.size();j++){
            int s=strides[j];
            std::vector<double> dp(n+1,INFINITY);
            dp[0]=0;
            for(int b=s;b<=n;b+=s)
                for(int d=M/4;d<=std::min(b,M);d+=s){
                    double x=t.w[b]-t.w[b-d];
                    double charge=std::min(8.*d/m,cost[d][b-d]+x*x/(d*t.mesh));
                    dp[b]=std::min(dp[b],dp[b-d]+charge);
                }
            double v=dp[n]/B;
            if(!j) {freeCost=v; assert(v<=one+1e-8);}
            assert(v>=prev-1e-9 && v<=fixed+1e-9);
            if(n<=512) assert(std::abs(t.tiled(M,8./m,s)/B-v)<1e-9);
            double values[]={one,fixed,v,one-v,fixed-v,v-freeCost};
            for(int l=0;l<6;l++)stats[j][l].add(values[l]);
            prev=v;
        }
    }
    for(size_t j=0;j<strides.size();j++){
        std::cout<<m<<','<<B<<','<<R<<','<<reps<<','<<seed<<','<<strides[j]<<std::fixed<<std::setprecision(6);
        for(auto u:stats[j]) u.print(reps);
        std::cout<<'\n';
    }
}
