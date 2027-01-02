// One upper bound for the ordered Brownian noise coefficient per line.
// Build with -O3 -std=c++17 -fno-fast-math -ffp-contract=off.
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
#include "knot-draw.h"

using Int = long long;
constexpr int K = 16, N = 4096, trials = 12288;
constexpr Int scale = 1000000, inf = 4000000000000000000LL;

struct Cell {
    Int m, d, prefix, value;
    double time;
    int index;
};

// Terminal value or minimum within [-16,16], rounded on the millionth grid.
Int rounded(double x) {
    if (!(abs(x) < 16)) abort();
    return Int(floor(x * scale));
}

// One draw. Return the upper bound multiplied by 2*scale^2.
Int draw(Bits &gen) {
    vector<vector<Cell>> row(K, vector<Cell>(N));
    vector<Int> safe(N), next_safe(N), weak(N), next_weak(N);
    for (int i = 0; i < K; ++i) {
        double end = 0;
        Int best = inf, best_safe = inf;
        for (int j = 0; j < N; ++j) {
            bool side;
            double r = gen.small(side);
            double a = sine(r * 1.57079632679489662);
            double b = sine((1-r) * 1.57079632679489662);
            if (side) swap(a, b);
            // knot-draw.h uses width 1/64. Divide heights by eight.
            double low = end - a * ray(gen) / 8;
            end = low + b * ray(gen) / 8;
            if (!(abs(end) < 16)) abort();

            auto &cell = row[i][j];
            cell.time = a*a;
            cell.index = j;
            cell.m = rounded(low) - 1;
            cell.prefix = weak[j] + cell.m;
            best = min(best, cell.prefix);
            next_weak[j] = best;

            // Safe ordered list of actual minima. Only take a shared
            // index if their relative times are certified in order.
            Int prev = i ? (j ? safe[j-1] : inf) : 0;
            if (i && row[i-1][j].time + 1e-9 < cell.time)
                prev = min(prev, row[i-1][j].value);
            cell.value = prev == inf ? inf : prev + cell.m;
            best_safe = min(best_safe, cell.value);
            next_safe[j] = best_safe;
        }
        Int upper = rounded(end) + 2;
        for (auto &c : row[i]) c.d = 2*c.m - upper;
        swap(weak, next_weak);
        swap(safe, next_safe);
    }

    // A continuous optimum costs at most safe.back()+3*K.
    // Another 2*K covers the terminal errors in half-contrasts.
    Int limit = safe.back() + 5*K;
    Int gap = limit - weak.back();
    if (!(0 <= gap && gap < 513*scale)) abort();
    vector<vector<Cell*>> candidates(K);
    vector<Int> suffix(N), next_suffix(N), lo(K, inf), hi(K, -inf);
    for (int i = K-1; i >= 0; --i) {
        Int best = inf;
        for (int j = N-1; j >= 0; --j) {
            auto &c = row[i][j];
            if (c.prefix + suffix[j] <= limit) {
                candidates[i].push_back(&c);
                lo[i] = min(lo[i], c.d);
                hi[i] = max(hi[i], c.d);
            }
            best = min(best, c.m + suffix[j]);
            next_suffix[j] = best;
        }
        swap(suffix, next_suffix);
    }
    Int slope = 0;
    for (int i = 0; i < K; ++i) {
        if (candidates[i].empty()) abort();
        slope = max(slope, 2*hi[i] - (i ? lo[i-1] : 0) - (i+1 < K ? lo[i+1] : 0));
    }
    Int alpha = slope + 2*gap;

    // Maximise the quadratic with a linear penalty over retained cells.
    Int best = -inf;
    for (int i = 0; i < K; ++i) {
        best = -inf;
        for (Cell *c : candidates[i]) {
            Int prev = i ? -inf : 0;
            if (i) {
                for (Cell *p : candidates[i-1])
                    if (p->index <= c->index && p->value != -inf)
                        prev = max(prev, p->value - p->d * c->d);
            }
            c->value = prev == -inf ? -inf : prev + c->d*c->d - 2*alpha*c->m;
            best = max(best, c->value);
        }
    }
    if (best == -inf) abort();
    return best + 2*alpha*limit - K*scale*scale;
}

int main() {
    Bits gen;
    for (int i = 0; i < trials; ++i) {
        printf("%lld\n", draw(gen));
        fflush(stdout);
    }
}
