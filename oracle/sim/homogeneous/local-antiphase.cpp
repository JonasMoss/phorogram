// Lattice diagnostic. Build c++ -O2 -std=c++17 local-antiphase.cpp -o local-antiphase
#define TRIPLE_LIBRARY
#include "local-triples.cpp"

int main() {
    constexpr int m = 8, n = 12 * m, period = 13, trials = 384;
    Random rng{456111};
    double base = 0, diff = 0, square = 0;
    for (int i = 0; i < trials; ++i) {
        const auto x = rng.path(m, 6), fresh = rng.path(m, 6);
        int mark = 0;
        for (int j = 1; j < period; ++j)
            if (std::abs(x[j + 1] - x[j]) > std::abs(x[mark + 1] - x[mark]))
                mark = j;
        double original = 0, best = inf;
        vector<double> w(n + 1);
        for (int bits = 0; bits < 8; ++bits) {
            // No changes through period 2. Free signs on periods 3,4,5.
            // Continue the last choice on periods 6,7. Also take the complement.
            const int mask = (bits << 3) | ((bits & 4) ? 192 : 0);
            double value = 0;
            for (int f : {mask, 255 - mask}) {
                for (int j = 0; j < n; ++j) {
                    int k = j / period, t = j % period;
                    int s = (k % 2) ? -1 : 1;
                    if (t == mark && ((f >> k) & 1))
                        s = -s;
                    // Small, unnormalised independent perturbation to break lattice ties.
                    w[j + 1] = w[j] + s * (x[t + 1] - x[t]) +
                               1e-6 * (fresh[j + 1] - fresh[j]);
                }
                Window window(m, w);
                Result result;
                result.fill(inf);
                window.local_scores(result);
                value += result[Local] / 2;
            }
            if (bits == 0)
                original = value;
            best = min(best, value);
        }
        base += original;
        diff += best - original;
        square += (best - original) * (best - original);
    }
    std::printf("%d %.6f %.6f %.6f %.6f\n", trials, base / trials, (base + diff) / trials,
                diff / trials, std::sqrt((square - diff * diff / trials) / (trials * trials)));
}
