// See oracle/notes/count-optimism.md, section 2. C++17.
// Two-sided W(u) - u^2/4. Replace the drift by chords and simulate
// conditional continuous maxima exactly, including between grid points.
#include <algorithm>
#include <array>
#include <cmath>
#include <iomanip>
#include <iostream>
#include <random>

constexpr int batches = 32, paths = 16384, steps = 192;
constexpr double h = 1.0/16;
std::mt19937_64 rng(129864);
std::normal_distribution<double> gaussian(0, std::sqrt(h));
std::exponential_distribution<double> exponential;

double maximum() {
    double m = 0;
    for (int side = 0; side < 2; ++side) {
        double a = 0;
        for (int j = 0; j < steps; ++j) {
            double b = a + gaussian(rng) - (2*j+1)*h*h/4;
            // Conditional tail above v is exp(-2(v-a)(v-b)/h).
            double v = (a+b + std::sqrt((a-b)*(a-b)+2*h*exponential(rng)))/2;
            m = std::max(m, v);
            a = b;
        }
    }
    return m;
}

struct Summary {
    double sum = 0, sq = 0;
    void add(double x) { sum += x; sq += x*x; }
    void report(const char *name) const {
        double mean = sum/batches;
        double se = std::sqrt((sq/batches - mean*mean)/(batches-1));
        std::cout << name << ' ' << mean << ' ' << se << '\n';
    }
};

int main() {
    Summary mean, price, prob, regret, full;
    for (int j = 0; j < batches; ++j) {
        std::array<double,paths> draws;
        double c = 0;
        for (double &m : draws) {
            m = maximum();
            c += m/paths;
        }
        double tau = 4*c/3, p = 0, r = 0;
        for (double m : draws) {
            if (m > tau) {
                p += 1.0/paths;
                r += m/(3*paths);
            }
        }
        mean.add(c);
        price.add(tau);
        prob.add(p);
        regret.add(r);
        full.add(c/3);
    }
    std::cout << std::fixed << std::setprecision(6);
    std::cout << "batches " << batches << " paths_per_batch " << paths
              << " half_length " << steps*h << " step " << h << '\n';
    std::cout << "quantity mean batch_se\n";
    mean.report("C");
    price.report("threshold");
    prob.report("probability_free");
    regret.report("scaled_regret");
    full.report("scaled_excess_always_free");
}
