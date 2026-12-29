// Simulation for count-optimism.md, section 6. Least width 1, ordinary price p.
// g++ -std=c++17 -O3 -march=native -ffp-contract=off -fopenmp oracle/sim/cic/packed.cpp -o /tmp/packed
// OMP_NUM_THREADS=4 /tmp/packed > oracle/sim/cic/packed.txt
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdio>
#include <limits>
#include <random>
#include <stdexcept>
#include <vector>

using Path = std::vector<double>;
constexpr double inf = std::numeric_limits<double>::infinity();
constexpr std::array<double,16> prices{
    -80, -20, -5, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12
};
using Row = std::array<double,prices.size()>;
struct Fit { double score = 0, bias = 0, noise = 0; int bins = 0; };
using Fits = std::array<Fit,prices.size()>;

// Certify a length cap on this path. For lengths >= H bound every absolute
// noise slope by b using running extrema. In an interval of length >= 2H,
// splitting off H then gains at least H/2 * (a H - 2b)^2 > max price.
int cap(const Path &u, int m, double a) {
    int G = int(u.size()) - 1;
    for (int H = 1; 2*H*m <= G; ++H) {
        double b = .5*(a*H-std::sqrt(2*prices.back()/H)) - 1e-8;
        if (b <= 0) continue;
        double lo = inf, hi = -inf;
        int j = H*m;
        for (; j <= G; ++j) {
            int i = j-H*m;
            lo = std::min(lo, u[i]-b*i/m);
            hi = std::max(hi, u[i]+b*i/m);
            if (u[j]-b*j/m > lo || u[j]+b*j/m < hi) break;
        }
        if (j > G) return 2*H*m-1;
    }
    return G;
}

// dY = a y dy + dU. Integration by parts drops the same -2a integral U
// from every training score. Use the losses only after choosing the cuts.
Fits solve(const Path &u, int m, double a) {
    const int G = int(u.size())-1, longest = cap(u,m,a);
    Path bias(longest+1), inv(longest+1), drift(longest+1);
    for (int l = m; l <= longest; ++l) {
        double h = double(l)/m;
        bias[l] = a*a*h*h*h/12;
        inv[l] = 1/h;
        drift[l] = a*h;
    }
    auto edge = [&](int i, int j) {
        double dw = u[j]-u[i];
        return bias[j-i] - dw*dw*inv[j-i] + drift[j-i]*(u[i]+u[j]);
    };
    std::vector<Row> dp(G+1);
    for (int j = 1; j <= G; ++j) {
        Row best;
        best.fill(inf);
        for (int i = std::max(0,j-longest); i <= j-m; ++i) {
            double s = edge(i,j);
            for (size_t p = 0; p < prices.size(); ++p)
                best[p] = std::min(best[p],dp[i][p]+s);
        }
        for (size_t p = 0; p < prices.size(); ++p)
            dp[j][p] = best[p]+prices[p];
    }
    Fits out{};
    for (size_t p = 0; p < prices.size(); ++p) {
        Fit &f = out[p];
        f.score = dp[G][p];
        for (int j = G; j > 0; ) {
            int start = -1;
            double best = inf;
            for (int i = std::max(0,j-longest); i <= j-m; ++i) {
                double val = dp[i][p]+edge(i,j);
                if (val < best) best = val, start = i;
            }
            if (start < 0 || best+prices[p] != dp[j][p])
                throw std::logic_error("invalid backtrack");
            double dw = u[j]-u[start];
            f.bias += bias[j-start];
            f.noise += dw*dw*inv[j-start];
            ++f.bins;
            j = start;
        }
        if (p && f.bins > out[p-1].bins) throw std::logic_error("increasing count");
    }
    return out;
}

// Enumerate small grids with no cap, maximising sum (Delta Y)^2/h - p k.
void check() {
    std::mt19937_64 rng(13457);
    std::normal_distribution<double> normal;
    const int m = 3, T = 7, G = m*T;
    for (double a : {.125, 1., 4., 12.}) for (int r = 0; r < 20; ++r) {
        Path u(G+1);
        for (int j = 1; j <= G; ++j) u[j] = u[j-1]+normal(rng)/std::sqrt(m);
        auto dp = solve(u,m,a);
        // Scaling signal and noise by sqrt(2) doubles the price and loss.
        Path scaled = u;
        for (double &x : scaled) x *= std::sqrt(2.);
        auto twice = solve(scaled,m,a*std::sqrt(2.));
        Fits brute{};
        for (auto &f : brute) f.score = -inf;
        auto visit = [&](auto &&self, int i, Fit f) -> void {
            if (i == G) for (size_t p = 0; p < prices.size(); ++p) {
                double s = f.score-prices[p]*f.bins;
                if (s > brute[p].score) brute[p] = f, brute[p].score = s;
            }
            for (int j = i+m; j <= G; ++j) {
                double h = double(j-i)/m, dw = u[j]-u[i];
                double dy = dw+a*h*(i+j)/(2*m);
                self(self,j,{f.score+dy*dy/h, f.bias+a*a*h*h*h/12,
                             f.noise+dw*dw/h, f.bins+1});
            }
        };
        visit(visit,0,{});
        for (size_t p = 0; p < prices.size(); ++p) {
            const Fit &f = dp[p], &g = brute[p];
            if (std::abs(f.score+g.score-a*a*T*T*T/3.-2*a*T*u[G]) > 1e-8 ||
                std::abs(f.bias-g.bias)+std::abs(f.noise-g.noise) > 1e-9 || f.bins != g.bins)
                throw std::logic_error("enumeration disagrees");
            for (size_t q = 0; q < prices.size(); ++q) if (prices[q] == 2*prices[p]) {
                const Fit &h = twice[q];
                if (f.bins != h.bins || std::abs(2*f.bias-h.bias)+std::abs(2*f.noise-h.noise) > 1e-9)
                    throw std::logic_error("price scaling");
            }
        }
    }
}

constexpr int strata = 8, finest = 256, batches = 16;
struct Stat {
    double mean = 0, sq = 0;
    void add(double x) { mean += x/batches; sq += x*x/batches; }
    double se() const { return std::sqrt(std::max(0.,sq-mean*mean)/(batches-1)); }
};
struct Result { double count = 0, bias = 0, noise = 0, gap = 0; };
using Results = std::array<Result,prices.size()>;

void run(bool linear, double c, int T, int max_m) {
    const double a = std::pow(c,1.5);
    constexpr int reps = batches*strata;
    // Independent paths, common across prices, slopes and nested meshes.
    // For f(x)=1/2+x integrate by stratifying x anew in each batch.
    std::vector<std::vector<Results>> rows(reps);
    #pragma omp parallel for schedule(dynamic)
    for (int r = 0; r < reps; ++r) {
        std::mt19937_64 rng(7937+r);
        double x = (r%strata+std::uniform_real_distribution<double>()(rng))/strata;
        double v = linear ? .5+x : 1;
        std::normal_distribution<double> normal(0,std::sqrt(v/finest));
        Path fine(T*finest+1);
        for (int j = 1; j <= T*finest; ++j) fine[j] = fine[j-1]+normal(rng);
        double packed = a*a/12;
        for (int j = finest; j <= T*finest; j += finest) {
            double u = fine[j]-fine[j-finest];
            packed += u*u/T;
        }
        for (int m = max_m; m >= 4; m /= 2) {
            Path u(T*m+1);
            for (int j = 0; j <= T*m; ++j) u[j] = fine[j*(finest/m)];
            auto fits = solve(u,m,a);
            Results row{};
            for (size_t p = 0; p < prices.size(); ++p) {
                auto f = fits[p];
                row[p] = {double(f.bins)/T, f.bias/T, f.noise/T, (f.bias+f.noise)/T-packed};
            }
            rows[r].push_back(row);
        }
    }
    for (int j = 0, m = max_m; m >= 4; ++j, m /= 2) {
        for (size_t p = 0; p < prices.size(); ++p) {
            Result mean{};
            Stat gap, loss;
            for (int b = 0; b < batches; ++b) {
                double g = 0, d = 0;
                for (int s = 0; s < strata; ++s) {
                    auto y = rows[b*strata+s][j][p];
                    mean.count += y.count/reps;
                    mean.bias += y.bias/reps;
                    mean.noise += y.noise/reps;
                    g += y.gap/strata;
                    d += (y.bias+y.noise)/strata;
                }
                gap.add(g);
                loss.add(d);
            }
            std::printf("%s %.5f %.5f %d %d %d %5.1f %.5f %.5f %.5f %.5f %.5f % .5f %.5f\n",
                        linear ? "linear" : "unit", c, a, T, reps, m, prices[p],
                        mean.count, mean.bias, mean.noise, loss.mean, loss.se(), gap.mean, gap.se());
        }
        std::fflush(stdout);
    }
}

int main() {
    check();
    std::puts("variance c slope T paths m price count/T bias noise loss loss_se paired_gap gap_se");
    for (double c : {.25,.5,1.,std::cbrt(6.),2.5})
        run(false,c,240,64);
    for (double c : {.25,.4,.45,.475,.5,.55,.6,.75,1.,std::cbrt(6.),2.5})
        run(true,c,240,((c >= .4 && c <= .5) || c == 1) ? 256 : 64);
    for (double c : {.4,.5,1.})
        run(true,c,960,64);
    return 0;
}
