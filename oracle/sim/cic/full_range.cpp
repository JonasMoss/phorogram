// Diagnostic for oracle/notes/count-optimism.md, section 6.
// f(x) = 1/2+x, n = T^3, width floor 1/T. Compare all fitted counts
// using a separate calibration sample of experiments for the mean gaps.
// This is a finite cut grid. No Brownian or Gaussian approximation.
#include <algorithm>
#include <cmath>
#include <iomanip>
#include <iostream>
#include <limits>
#include <random>
#include <stdexcept>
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
    int T, r, m, n;
    Row F, conditional, p, score, loss, prev, next, risk, nextRisk, S, D;
    double packedGap = 2;

    Experiment(int horizon, int grid)
      : T(horizon), r(grid), m(T*r), n(T*T*T),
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
        for (int j = r; j <= m; ++j) {
            for (int i = 0; i <= j-r; ++i) {
                double len = double(j-i)/m, v = p[j]-p[i], q = F[j]-F[i];
                score[edge(i,j)] = -T*T*square(v)/len;
                loss[edge(i,j)] = T*T*(len*len*len/12+square(v-q)/len);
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
        if (std::abs(D[1]-T*T/12.) > 1e-9) throw std::logic_error("one bin");
        if (T <= 4) enumerate(reference);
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

int main() {
    RNG rng(493611);
    Experiment test(4,4);
    for (int j = 0; j < 100; ++j) test.draw(rng);
    std::cout << std::fixed << std::setprecision(6)
              << "batches " << batches << " calibration " << calibration
              << " evaluation " << evaluation << '\n'
              << "T grid n CIC hindsight regret SE same_k packed_gap exact_packed_gap\n";
    for (int T : {8,16,32,64,96}) run(T,4,rng);
}
