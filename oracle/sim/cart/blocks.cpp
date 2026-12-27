// Brownian CART, scored on the whole interval. A deterministic grid is used
// only for simulating the cuts. Full costs include the expected root noise (one).
// Usage: ./blocks cells_per_block blocks repetitions seed [phase_eighths [local] | cutoff blocks_until_free]
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <random>
#include <string>
#include <vector>

// Optional lower bounds excluding the common root noise. The difference
// array integrates the capped sum along the branch at a uniform location.
struct Local {
    const double L=2*std::cbrt(6.);
    double simple=0, shortBand=0, band=0;
    std::vector<double> diff;

    void reset(int n) {
        simple=shortBand=band=0;
        diff.assign(n+1,0.);
    }
    void record(int a, int b, double r, double bias, double noise,
                double childBias, double childStumps) {
        if (r<L/16 || r>16*L) return;
        simple+=std::min(noise,bias-childBias);
        double q=std::min(noise,bias-childStumps);
        if (r<=8*L) shortBand+=q;
        band+=q;
        diff[a]+=q*L/r;
        diff[b]-=q*L/r;
    }
    double capped(int n) const {
        double sum=0, total=0;
        for (int j=0; j<n; ++j) {
            sum+=diff[j];
            total+=std::min(8.,sum);
        }
        return total/n;
    }
};

struct Tree {
    double mesh;
    std::vector<double> w;
    Local* local=nullptr;
    double cutoffCells=0;
    struct Cost {
        double full;    // best pruning down to mesh cells
        double stump;   // keep or undo only the root cut
        double lower;   // free refinements at the depth or width cutoff
        double first;   // free refinements after one level
    };

    struct Split { int cut; double noise, childBias; };
    Split winner(int a, int b, double r, double bias) const {
        int n=b-a;
        int lo = (n+3)/4, k = 0;
        double scale = r*r*r/4, best = -1, noise = 0, child = 0;
        for (int j = lo; j <= n-lo; ++j) {
            double p = double(j)/n, v = p*(1-p);
            double z = (p*(w[b]-w[a])-(w[a+j]-w[a]))/std::sqrt(r*v);
            double y = std::sqrt(scale*v)+z;
            if (y*y > best) {
                k = a+j; best = y*y; noise = z*z; child = bias-scale*v;
            }
        }
        return {k,noise,child};
    }

    // Exact endpoint tilings on the mesh. Each candidate tile uses its own
    // incoming squared noise. Cache K_a by length and left endpoint.
    double tiled(int maxCells, double capPerCell, int stride) const {
        int n=int(w.size())-1;
        std::vector<double> dp(n+1,INFINITY);
        dp[0]=0;
        std::vector<std::vector<double>> cost(stride==1 ? maxCells+1 : 0);
        for (int d=1; stride==1 && d<=maxCells; ++d) {
            cost[d].resize(n-d+1);
            if (d<=cutoffCells) continue;
            double r=d*mesh, bias=r*r*r/12;
            for (int a=0; a+d<=n; ++a) {
                int b=a+d;
                auto split=winner(a,b,r,bias);
                int k=split.cut;
                cost[d][a]=std::min(bias,split.noise+cost[k-a][a]+cost[b-k][k]);
            }
        }
        for (int b=stride; b<=n; b+=stride) {
            for (int d=maxCells/4; d<=std::min(maxCells,b); d+=stride) {
                double x=w[b]-w[b-d];
                double k=stride==1 ? cost[d][b-d] : visit(b-d,b,0).lower;
                double charge=std::min(capPerCell*d,x*x/(d*mesh)+k);
                dp[b]=std::min(dp[b],dp[b-d]+charge);
            }
        }
        return dp[n];
    }

    Cost visit(int a, int b, int depth) const {
        int n = b-a;
        double r = mesh*n, bias = r*r*r/12;
        bool pay = cutoffCells > 0 ? n > cutoffCells : depth > 0;
        if (n == 1) return {bias,bias,pay ? bias : 0,0};
        auto [k,noise,child]=winner(a,b,r,bias);
        // Descendants can never undo the noise at this cut.
        // Local charges also count descendants of a cut the oracle undoes.
        if (noise >= bias && (!local || r<local->L/16))
            return {bias,bias,pay ? bias : 0,bias};
        auto l = visit(a,k,depth-1), h = visit(k,b,depth-1);
        if (local) local->record(a,b,r,bias,noise,child,l.stump+h.stump);
        return {std::min(bias,noise+l.full+h.full), std::min(bias,noise+child),
                pay ? std::min(bias,noise+l.lower+h.lower) : 0, std::min(noise,bias)};
    }
};

struct Mean {
    double sum=0, square=0;
    void add(double x) { sum+=x; square+=x*x; }
    void print(int n) const {
        double u=sum/n;
        std::cout << ',' << u << ',' << std::sqrt(std::max(0.,square/n-u*u)/(n-1));
    }
};

#ifndef CART_SWEEP
// Usage: ./blocks tile cells_per_block blocks repetitions seed max_tile_blocks [stride_cells]
static int tileExperiment(int argc, char** argv) {
    int m=std::stoi(argv[2]), blocks=std::stoi(argv[3]), reps=std::stoi(argv[4]);
    int radius=std::stoi(argv[6]);
    if (m<8 || m%8 || radius<2 || blocks<radius || reps<2) return 1;
    int n=m*blocks;
    int stride=argc==8 ? std::stoi(argv[7]) : 1;
    if (stride<1 || (radius*m/4)%stride || n%stride) return 1;
    Tree t{2*std::cbrt(6.)/m,std::vector<double>(n+1)};
    t.cutoffCells=m/8;
    std::mt19937_64 rng(std::stoull(argv[5]));
    std::normal_distribution<double> normal;
    Mean root, tiled, loss;
    for (int i=0; i<reps; ++i) {
        for (int j=1; j<=n; ++j) t.w[j]=t.w[j-1]+std::sqrt(t.mesh)*normal(rng);
        double one=t.visit(0,n,0).lower+t.w[n]*t.w[n]/(n*t.mesh);
        double many=t.tiled(radius*m,8./m,stride);
        if (!(0<=many && many<=8*blocks+1e-8 && (stride>1 || many<=one+1e-8))) return 5;
        root.add(one/blocks);
        tiled.add(many/blocks);
        loss.add((one-many)/blocks);
    }
    std::cout << std::fixed << std::setprecision(5) << m << ',' << blocks << ','
              << reps << ',' << argv[5] << ',' << radius << ',' << stride;
    for (auto u : {root,tiled,loss}) u.print(reps);
    std::cout << '\n';
    return 0;
}

int main(int argc, char** argv) {
    if ((argc==7 || argc==8) && std::string(argv[1])=="tile") return tileExperiment(argc,argv);
    bool byWidth=argc==7 && std::string(argv[5])=="cutoff";
    bool reportLocal=!byWidth && argc==7 && std::string(argv[6])=="local";
    if (argc != 5 && argc != 6 && !reportLocal && !byWidth) return 1;
    int m=std::stoi(argv[1]), blocks=std::stoi(argv[2]), reps=std::stoi(argv[3]);
    double cutoff = byWidth ? std::stod(argv[6]) : 0;
    if (byWidth && !(cutoff > 0 && cutoff < blocks)) return 1;
    if (m<4 || m%4 || blocks<1 || reps<2 || (!byWidth && (blocks&(blocks-1)))) return 1;
    std::mt19937_64 rng(std::stoull(argv[4]));
    std::normal_distribution<double> normal;
    // Optional phase sweep. Keep approximately the requested mesh density,
    // using an integer number of cells for each nominal dyadic descendant.
    int phase = argc >= 6 && !byWidth ? std::stoi(argv[5]) : 0;
    if (phase < 0 || phase >= 8) return 1;
    double factor=std::exp2(phase/8.), units=blocks*factor;
    int cells=4*int(std::round(m*factor/4)), n=cells*blocks;
    int depth=argc >= 6 && !byWidth ? 3 : 2;
    for (int k=blocks; k>1; k/=2) ++depth;
    Tree t{2*std::cbrt(6.)*factor/cells, std::vector<double>(n+1)};
    t.cutoffCells=cutoff*cells;
    Local local;
    if (reportLocal) t.local=&local;
    double sd=std::sqrt(t.mesh);
    std::array<Mean,4> means{};
    Mean complete;
    for (int i=0; i<reps; ++i) {
        for (int j=1; j<=n; ++j) t.w[j]=t.w[j-1]+sd*normal(rng);
        if (reportLocal) local.reset(n);
        auto r=t.visit(0,n,depth);
        if (!(r.first<=r.lower && r.lower<=r.full+1e-10 && r.full<=r.stump+1e-10))
            return 2;
        if (reportLocal) {
            double cap=local.capped(n);
            if (!(local.simple<=local.band+1e-8 && local.shortBand<=local.band+1e-8 &&
                  cap*units<=local.band+1e-8 && local.band<=r.full+1e-8)) return 3;
            means[0].add(local.simple/units);
            means[1].add(local.shortBand/units);
            means[2].add(local.band/units);
            means[3].add(cap);
            complete.add((1+r.full)/units);
            continue;
        }
        if (byWidth && r.full-r.lower > units*4*cutoff*cutoff+1e-9) return 4;
        means[0].add((1+r.first)/units);
        means[1].add((1+r.lower)/units);
        means[2].add((1+r.full)/units);
        means[3].add((1+r.stump)/units);
    }
    if (argc >= 6 && !byWidth) std::cout << phase << ',' << n << ',';
    std::cout << std::fixed << std::setprecision(5)
              << m << ',' << blocks << ',';
    if (byWidth) std::cout << argv[6] << ',';
    else if (!reportLocal) std::cout << depth << ',';
    std::cout << reps << ',' << argv[4];
    for (const auto& u : means) u.print(reps);
    if (reportLocal) complete.print(reps);
    std::cout << '\n';
    return 0;
}
#endif
