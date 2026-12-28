// Diagnostic for oracle/notes/count-optimism.md, section 6, and oracle/notes/one-sample-cic.md.
// f(x) = 1/2+x, width floor 1/T, all feasible counts.
// Default: n = T^3 and separate calibration experiments. --paired: one sample.
// g++ -O3 -std=c++17 -fopenmp oracle/sim/cic/full_range.cpp -o /tmp/full-cic
// /tmp/full-cic > oracle/sim/cic/full_range.txt
// OMP_NUM_THREADS=4 /tmp/full-cic --paired >> oracle/sim/cic/full_range.txt
// This is a finite cut grid. No Brownian or Gaussian approximation.
#include <algorithm>
#include <array>
#include <cmath>
#include <iomanip>
#include <iostream>
#include <limits>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>

using RNG = std::mt19937_64;
using Row = std::vector<double>;
constexpr int batches = 12, calibration = 1024, evaluation = 512;
constexpr double inf = std::numeric_limits<double>::infinity();

struct Stat {
    double sum = 0, sq = 0;
    void add(double x) { sum += x; sq += x*x; }
    double mean() const { return sum/batches; }
    double se() const { return std::sqrt(std::max(0.,sq/batches-mean()*mean())/(batches-1)); }
};

double mass(double x) { return x*(1+x)/2; }
double square(double x) { return x*x; }

struct Experiment {
    int T, r, m;
    Row F, conditional, p, score, loss, prev, next, risk, nextRisk, S, D;
    double packedGap = 2;

    Experiment(int horizon, int grid)
      : T(horizon), r(grid), m(T*r),
        F(m+1), conditional(m+1), p(m+1), score((m+1)*(m+1)), loss(score.size()),
        prev(m+1), next(m+1), risk(m+1), nextRisk(m+1), S(T+1), D(T+1) {
        for (int j = 1; j <= m; ++j) {
            double x = double(j)/m, mean = .5+x-.5/m;
            F[j] = mass(x);
            // E[f(X) | cell j] = integral of f^2 divided by cell probability.
            conditional[j] = mean + 1/(12.*m*m*mean);
            if (j%r == 0) packedGap -= 2*square(F[j]-F[j-r]);
        }
    }

    int edge(int i, int j) const { return j*(m+1)+i; }

    void draw(RNG &rng) {
        const int n = T*T*T;
        int left = n;
        double sample = 0;
        for (int j = 1; j <= m; ++j) {
            int count = j == m ? left :
                std::binomial_distribution<int>(left,(F[j]-F[j-1])/(1-F[j-1]))(rng);
            sample += count*conditional[j];
            left -= count;
            p[j] = double(n-left)/n;
        }
        // The conditional training score of f is common to all k.
        double reference = T*T*(13./12-2*sample/n);
        solve(T*T, reference);
        if (T <= 4) enumerate(reference);
    }

    // Input p is the training CDF on this grid. The DP chooses cuts using
    // training scores alone. D carries loss or the test-minus-training gap.
    void solve(double scale, double reference, const Row *test = nullptr) {
        for (int j = r; j <= m; ++j) {
            for (int i = 0; i <= j-r; ++i) {
                double len = double(j-i)/m, v = p[j]-p[i];
                score[edge(i,j)] = -scale*square(v)/len;
                if (test) {
                    double y = (*test)[j]-(*test)[i];
                    loss[edge(i,j)] = 2*scale*v*(v-y)/len;
                } else {
                    double q = F[j]-F[i];
                    loss[edge(i,j)] = scale*(len*len*len/12+square(v-q)/len);
                }
            }
        }
        for (int j = r; j <= m; ++j) {
            prev[j] = score[edge(0,j)];
            risk[j] = loss[edge(0,j)];
        }
        S[1] = prev[m]-reference;
        D[1] = risk[m];
        for (int k = 2; k <= T; ++k) {
            for (int j = k*r; j <= m; ++j) {
                double best = inf;
                int arg = -1;
                for (int i = (k-1)*r; i <= j-r; ++i) {
                    double candidate = prev[i]+score[edge(i,j)];
                    if (candidate < best) { best = candidate; arg = i; }
                }
                next[j] = best;
                nextRisk[j] = risk[arg]+loss[edge(arg,j)];
            }
            prev.swap(next);
            risk.swap(nextRisk);
            S[k] = prev[m]-reference;
            D[k] = risk[m];
        }
        if (std::abs(D[1]-(test ? 0. : scale/12)) > 1e-9) throw std::logic_error("one bin");
    }

    void enumerate(double reference) const {
        Row best(T+1,inf), bestLoss(T+1);
        auto visit = [&](auto &&self, int i, int k, double s, double d) -> void {
            if (i == m && s < best[k]) { best[k] = s; bestLoss[k] = d; }
            for (int j = i+r; j <= m; ++j)
                self(self,j,k+1,s+score[edge(i,j)],d+loss[edge(i,j)]);
        };
        visit(visit,0,0,0,0);
        for (int k = 1; k <= T; ++k)
            if (best[k]-reference != S[k] || bestLoss[k] != D[k])
                throw std::logic_error("dynamic program disagrees with enumeration");
    }
};

void run(int T, int r, RNG &rng) {
    Experiment ex(T,r);
    Stat cost, oracle, regret, agree, gap;
    for (int b = 0; b < batches; ++b) {
        Row penalty(T+1);
        for (int j = 0; j < calibration; ++j) {
            ex.draw(rng);
            for (int k = 1; k <= T; ++k) penalty[k] += (ex.D[k]-ex.S[k])/calibration;
        }
        gap.add(penalty[T]);
        double a = 0, o = 0, same = 0;
        for (int j = 0; j < evaluation; ++j) {
            ex.draw(rng);
            int i = 1, h = 1;
            for (int k = 2; k <= T; ++k) {
                if (ex.S[k]+penalty[k] < ex.S[i]+penalty[i]) i = k;
                if (ex.D[k] < ex.D[h]) h = k;
            }
            a += ex.D[i]/evaluation;
            o += ex.D[h]/evaluation;
            same += double(i == h)/evaluation;
        }
        cost.add(a); oracle.add(o); regret.add(a-o); agree.add(same);
    }
    if (std::abs(gap.mean()-ex.packedGap) > 6*gap.se())
        throw std::logic_error("packed-grid calibration");
    std::cout << T << ' ' << r << ' ' << T*T*T << ' ' << cost.mean() << ' ' << oracle.mean()
              << ' ' << regret.mean() << ' ' << regret.se() << ' ' << agree.mean()
              << ' ' << gap.mean() << ' ' << ex.packedGap << std::endl;
}

// Both half grids, the full grid and all equal grids use the same observations.
// Draw multinomial counts on the union of their endpoints.
using Index = std::vector<int>;
struct Grids {
    Row cuts, prob;
    Index full, half;
    std::vector<Index> equal;
    Grids(int T, int B, int r) : equal(T+1) {
        auto insert = [&](int m) {
            for (int i = 0; i <= m; ++i) cuts.push_back(double(i)/m);
        };
        insert(T*r);
        insert(B*r);
        for (int k = 1; k <= T; ++k) insert(k);
        std::sort(cuts.begin(),cuts.end());
        cuts.erase(std::unique(cuts.begin(),cuts.end()),cuts.end());
        prob.resize(cuts.size());
        for (size_t i = 1; i < cuts.size(); ++i) {
            double p = mass(cuts[i-1]);
            prob[i] = (mass(cuts[i])-p)/(1-p);
        }
        auto grid = [&](int m) {
            Index idx(m+1);
            for (int i = 0; i <= m; ++i)
                idx[i] = std::lower_bound(cuts.begin(),cuts.end(),double(i)/m)-cuts.begin();
            return idx;
        };
        full = grid(T*r);
        half = grid(B*r);
        for (int k = 1; k <= T; ++k) equal[k] = grid(k);
    }

    Index draw(int size, RNG &rng) const {
        Index counts(cuts.size());
        int left = size;
        for (size_t i = 1; i < cuts.size(); ++i) {
            left -= i+1 == cuts.size() ? left : std::binomial_distribution<int>(left,prob[i])(rng);
            counts[i] = size-left;
        }
        return counts;
    }
};

struct Trial {
    double cic, hindsight, equal, packed, both, joint, regular, same;
    double estimate, gap, endpoint, weighted;
};

struct Split {
    int T, B, n;
    double scale;
    Experiment full, x, y;
    Split(int q, int t, int h, int r)
      : T(t), B(h), n(q*q*q), scale(q*q), full(T,r), x(B,r), y(B,r) {}

    // Seven balanced splits of eight disjoint groups. The low bit alone
    // produces the first split. All pairs share the same pooled sample.
    Row estimate(const std::array<Index,8> &counts, const Index &half, int mask) {
        for (int i = 0; i <= x.m; ++i) {
            int left = 0, right = 0;
            for (int h = 0; h < 8; ++h) {
                int bits = mask & h;
                bool side = (bits ^ (bits >> 1) ^ (bits >> 2)) & 1;
                (side ? left : right) += counts[h][half[i]];
            }
            x.p[i] = double(left)/(n/2);
            y.p[i] = double(right)/(n/2);
        }
        x.solve(scale,0,&y.p);
        y.solve(scale,0,&x.p);

        // Linear interpolation of paired gaps at k B/T. Scale by b w_b/(n w).
        Row penalty(T+1);
        double factor = double(T)/(2*B);
        for (int k = 1; k <= T; ++k) {
            double j = std::max(1.,double(k*B)/T);
            int lo = int(j), hi = std::min(lo+1,B);
            auto pair = [&](int i) { return .5*(x.D[i]+y.D[i]); };
            penalty[k] = factor*(pair(lo)+(j-lo)*(pair(hi)-pair(lo)));
            if (penalty[k] < -1e-8) throw std::logic_error("negative paired gap");
        }
        double direct = 0;
        for (int j = x.r; j <= x.m; j += x.r)
            direct += square((x.p[j]-x.p[j-x.r])-(y.p[j]-y.p[j-x.r]));
        if (std::abs(penalty[T]-factor*scale*B*direct) > 1e-8)
            throw std::logic_error("packed pair identity");

        return penalty;
    }

    std::array<Trial,2> draw(const Grids &g, RNG &rng) {
        std::array<Index,8> counts;
        Index total(g.cuts.size());
        for (auto &block : counts) {
            block = g.draw(n/8,rng);
            for (size_t i = 0; i < total.size(); ++i) total[i] += block[i];
        }
        auto pooled = [&](int i) { return double(total[i])/n; };
        for (int i = 0; i <= full.m; ++i) full.p[i] = pooled(g.full[i]);
        full.solve(scale,0);

        Row single = estimate(counts,g.half,1), averaged = single;
        for (int mask = 2; mask <= 7; ++mask) {
            Row extra = estimate(counts,g.half,mask);
            for (int k = 1; k <= T; ++k) averaged[k] += extra[k];
        }
        for (double &v : averaged) v /= 7;

        Row equalScore(T+1), equalLoss(T+1);
        int o = 1, e = 1, h = 1;
        for (int k = 1; k <= T; ++k) {
            double ss = 0, noise = 0;
            for (int j = 1; j <= k; ++j) {
                int l = g.equal[k][j-1], u = g.equal[k][j];
                double v = pooled(u)-pooled(l);
                ss += square(v);
                noise += square(v-(mass(g.cuts[u])-mass(g.cuts[l])));
            }
            equalScore[k] = scale*k*(2./n-ss);
            equalLoss[k] = scale*(1/(12.*k*k)+k*noise);
            if (full.D[k] < full.D[o]) o = k;
            if (equalScore[k] < equalScore[e]) e = k;
            if (equalLoss[k] < equalLoss[h]) h = k;
        }
        if (std::abs(full.D[T]-equalLoss[T]) > 1e-8)
            throw std::logic_error("packed loss");

        // Truth enters only in diagnostics and oracles. Centre the training
        // scores using the conditional mean of f given the full mesh counts.
        double avg = 0;
        for (int j = 1; j <= full.m; ++j)
            avg += (full.p[j]-full.p[j-1])*full.conditional[j];
        double reference = scale*(13./12-2*avg);
        auto gap = [&](int k) { return full.D[k]-full.S[k]+reference; };
        auto evaluate = [&](const Row &penalty) -> Trial {
            double weighted = 0;
            int a = 1;
            for (int k = 1; k <= T; ++k) {
                if (full.S[k]+penalty[k] < full.S[a]+penalty[a]) a = k;
                weighted = std::max(weighted, double(k)/T*std::abs(penalty[k]-gap(k)));
            }
            bool regular = equalScore[e] < full.S[a]+penalty[a];
            return {full.D[a],full.D[o],equalLoss[e],equalLoss[T],
                    regular ? equalLoss[e] : full.D[a],std::min(full.D[o],equalLoss[h]),
                    double(regular),double(a == o),penalty[T/2],gap(T/2),penalty[T],weighted};
        };
        return {evaluate(single),evaluate(averaged)};
    }
};

void report(const std::vector<Trial> &trials, int q, int T, int B, int r, int splits) {
    const int reps = int(trials.size()), n = q*q*q;
    auto mean = [&](auto f) {
        double s = 0;
        for (const auto &t : trials) s += f(t);
        return s/reps;
    };
    auto sd = [&](auto f) {
        double m = mean(f);
        return std::sqrt(mean([&](Trial t) { return square(f(t)-m); })*reps/(reps-1));
    };
    auto exact = [&](int k) {
        double bias = 1/(12.*k*k);
        return q*q*(bias+(k-13./12+bias)/n);
    };
    double fixed = inf;
    for (int k = 1; k <= T; ++k) fixed = std::min(fixed,exact(k));
    auto packed = [](Trial t) { return t.packed; };
    auto endpoint = [](Trial t) { return t.endpoint; };
    auto estimate = [](Trial t) { return t.estimate; };
    auto error = [](Trial t) { return t.estimate-t.gap; };
    auto regret = [](Trial t) { return t.cic-t.hindsight; };
    auto jointRegret = [](Trial t) { return t.both-t.joint; };
    double root = std::sqrt(reps);
    double exactPair = 2.*T/q*(1-(13./12-1/(12.*B*B))/B);
    if (std::abs(mean(packed)-exact(T)) > 6*sd(packed)/root ||
        std::abs(mean(endpoint)-exactPair) > 6*sd(endpoint)/root)
        throw std::logic_error("packed mean check");
    std::cout << n << ' ' << double(q)/T << ' ' << T << ' ' << B << ' ' << r << ' ' << reps << ' ' << splits
              << ' ' << mean([](Trial t){return t.cic;}) << ' ' << mean([](Trial t){return t.hindsight;})
              << ' ' << mean(regret) << ' ' << sd(regret)/root
              << ' ' << mean([](Trial t){return t.same;}) << ' ' << mean(packed) << ' ' << fixed
              << ' ' << mean([](Trial t){return t.equal;}) << ' ' << mean([](Trial t){return t.both;})
              << ' ' << mean([](Trial t){return t.joint;}) << ' ' << mean(jointRegret)
              << ' ' << sd(jointRegret)/root << ' ' << mean([](Trial t){return t.regular;})
              << ' ' << mean(estimate) << ' ' << sd(estimate) << ' ' << mean([](Trial t){return t.gap;})
              << ' ' << mean(error) << ' ' << sd(error)/root << ' ' << mean(endpoint)
              << ' ' << exactPair << ' ' << mean([](Trial t){return t.weighted;}) << std::endl;
}

void compare(int q, int T, int r, int reps) {
    const int B = int(std::round(T/std::cbrt(2.)));
    if (q%2 || T%2) throw std::logic_error("need eight groups and an integer midpoint");
    Grids grids(T,B,r);
    std::vector<Trial> single(reps), averaged(reps);
    #pragma omp parallel
    {
        Split split(q,T,B,r);
        #pragma omp for schedule(static)
        for (int i = 0; i < reps; ++i) {
            RNG rng(20270113ULL+100000000ULL*q+100000ULL*T+10000ULL*r+i);
            auto results = split.draw(grids,rng);
            single[i] = results[0];
            averaged[i] = results[1];
        }
    }
    report(single,q,T,B,r,1);
    report(averaged,q,T,B,r,7);
}

// Two histograms with different optimal two-bin cuts (3/6 and 4/6).
// At k=2 interpolation halfway from j=1 to j=2 halves the paired gap.
void checkPair() {
    Split split(4,4,3,2);
    Index left{0,1,2,6,6,7,8}, right{0,0,1,2,3,4,8};
    std::array<Index,8> counts;
    for (int h = 0; h < 8; ++h) counts[h] = h%2 ? left : right;
    auto penalty = split.estimate(counts,{0,1,2,3,4,5,6},1);
    double u = 0;
    for (int i = 1; i <= 6; ++i) {
        double diff = (left[i]-left[i-1]-right[i]+right[i-1])/8.;
        double gx = i <= 3 ? 1.5 : .5;
        double gy = i <= 4 ? (3./8)*1.5 : (5./8)*3;
        u += diff*(gx-gy);
    }
    if (penalty[1] != 0 || std::abs(penalty[2]-16*(2./3)*u/2) > 1e-10)
        throw std::logic_error("two-cut paired gap");
}

void paired() {
    checkPair();
    std::cout << "One sample, two halves. Loss and optimism in n^(2/3) units.\n"
              << "n c T B grid reps splits CIC hindsight regret SE same_k packed best_fixed_equal "
              << "equal_CIC both joint_hindsight joint_regret joint_SE chose_equal "
              << "mid_est mid_SD mid_gap mid_bias mid_bias_SE endpoint_est endpoint_exact weighted_max\n";
    for (int q : {8,16,32,64}) {
        compare(q,q,4,2048);
        compare(q,q/2,4,2048);
        compare(q,5*q/2,4,q < 64 ? 1024 : 512);
    }
    compare(96,96,4,1024);
    for (int q : {16,32,64}) compare(q,q,16,512);
    compare(16,40,16,512);
    compare(32,80,16,256);
}

int main(int argc, char **argv) {
    RNG rng(493611);
    Experiment test(4,4);
    for (int j = 0; j < 100; ++j) test.draw(rng);
    std::cout << std::fixed << std::setprecision(6);
    if (argc == 1) {
        std::cout << "batches " << batches << " calibration " << calibration
                  << " evaluation " << evaluation << '\n'
                  << "T grid n CIC hindsight regret SE same_k packed_gap exact_packed_gap\n";
        for (int T : {8,16,32,64,96}) run(T,4,rng);
    } else if (argc == 2 && std::string(argv[1]) == "--paired") {
        paired();
    } else throw std::invalid_argument("expected no arguments or --paired");
}
