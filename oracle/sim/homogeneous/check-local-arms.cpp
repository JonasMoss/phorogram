// A movable dip and the two extensions of a central bin. See knot-noise.md.
// check-local-arms.py supplies the same walls used for the probability.
// Integer time, height, gain and loss in units of 1/K.
#ifdef NDEBUG
#error "assertions required"
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>

using namespace std;
using I = int64_t;
constexpr int K = 12800, big = 1000 * K;
struct R {
    int l, h;
};
struct Band {
    int start;
    R z;
};
struct Arm {
    int g = big, f = big;
};
struct Item {
    int c, g, f;
};
int target, shift, cap;
vector<Band> bands;
constexpr int limit = 128;
I sq(I x) { return x * x; }
R walls(int s, int t) {
    R z{big, -big};
    for (int i = 0; i < (int)bands.size(); i++)
        if (t > bands[i].start && (i + 1 == (int)bands.size() || s < bands[i + 1].start)) {
            z.l = min(z.l, bands[i].z.l);
            z.h = max(z.h, bands[i].z.h);
        }
    assert(z.l >= 0 && z.h <= 6 * K);
    return z;
}
int cost(R M, R P, int a, int b, int weight) {
    int j = max({P.l - M.h, M.l - P.h, 0});
    I rate = 5715 * (sq(a) - sq(K)) / (10000 * K) + K * sq(j) / sq(b);
    return rate * weight / K;
}
// Lower bound on K*T times a signed product in units of 1/K^2.
int trend(I x) { return (x < 0 ? 26190 * x / (10000 * K) - 1 : 26189 * x / (10000 * K)); }
struct Table {
    int n, d;
    map<array<int, 4>, vector<Item>> cache;
    Table(int n) : n(n), d(K / n) {}
    I tested = 0;
    // At a fixed inner cut with height M, minimise over the other end.
    // g uses the dip alone. f may also insert the cut one unit farther out.
    vector<Item> &arm(int s, R M, int r) {
        auto [it, fresh] = cache.try_emplace(array<int, 4>{s, M.l, M.h, r});
        vector<Item> &z = it->second;
        if (!fresh)
            return z;
        int S = s + d, q = 2 * d;
        int weight = clamp(K + r - S, 0, K);
        vector<Arm> best(target + 1);
        for (int a = K; a < 2 * K; a += d) {
            int b = a + d, u = s + a, U = S + b;
            R B = walls(u, U);
            int charge = 1715LL * S * b * U / (1000LL * K * K) + 1;
            for (int l = B.l; l < B.h; l += q) {
                R P{l, min(l + q, B.h)};
                int c = cost(M, P, a, b, weight);
                if (c > target)
                    continue;

                // Separately concave in the two heights after bounding widths.
                int g = big;
                for (I m : {M.l, M.h})
                    for (I p : {P.l, P.h}) {
                        I gap = trend(a * m - S * p) + sq(p) / U - sq(m - p) / a - charge - 1;
                        g = min(g, int(gap));
                    }
                int f = g;
                if (u >= 2 * K) {
                    I tilt = 26189LL * (u - K) / 20000 + I(P.l) * K / U - cap;
                    if (tilt > 0)
                        f += sq(tilt) * U / (K * (U - K));
                }
                best[c].g = min(best[c].g, g);
                best[c].f = min(best[c].f, f);
            }
        }
        // Each stored item represents all extensions costing at most c.
        int g = big, f = big;
        for (int c = 0; c <= target; c++) {
            if (best[c].g >= g && best[c].f >= f)
                continue;
            g = min(g, best[c].g);
            f = min(f, best[c].f);
            z.push_back({c, g, f});
        }
        return z;
    }
    bool pass(int s, int t, R M, R N, R r) {
        // Use half-open distance cells, including 1 for the last s and 2 for the last t.
        if (s > t || s + t + 2 * d <= K || s + t > 2 * K)
            return true;
        R x = walls(s, s + d), y = walls(t, t + d);
        M = {max(M.l, x.l), min(M.h, x.h)};
        N = {max(N.l, y.l), min(N.h, y.h)};
        if (M.l > M.h || N.l > N.h)
            return true;
        int p = max(K, s + t);
        int w = min(s, K + r.l) + min(t, K - r.h);
        int c = cost(M, N, p, s + t + 2 * d, w);
        if (c > target)
            return true;
        int left = target - c;
        auto &a = arm(s, M, r.l);
        if (a.empty() || a[0].c > left)
            return true;
        // If t >= 1, retain that cut and cancel the entire right bin.
        int base = 1714LL * s * t * p / (1000LL * K * K);
        int g = big;
        for (I m : {M.l, M.h})
            for (I h : {N.l, N.h}) {
                I val = t >= K ? trend(p * m + s * h) + sq(N.l) / (t + d) : trend(p * (m + h));
                g = min(g, int(val - sq(h - m) / p + base - 1));
            }
        int ans = big;
        if (t >= K) {
            for (auto e : a)
                if (e.c <= left)
                    ans = e.g + g;
        } else {
            auto &b = arm(t, N, -r.h);
            // The admissible right budget decreases along the left table.
            // Only one extra cut is used. Take the better of the two sides.
            int j = int(b.size()) - 1;
            for (auto e : a) {
                while (j >= 0 && b[j].c + e.c > left)
                    j--;
                if (j < 0)
                    break;
                ans = min(ans, g + max(e.g + b[j].f, e.f + b[j].g));
            }
        }
        tested++;
        return ans > 0;
    }
};
vector<Table> tables;

void visit(int i, int s, int t, R M, R N, R r) {
    Table &z = tables[i];
    if (z.pass(s, t, M, N, r))
        return;
    assert(z.n < limit && "unresolved central cell");
    int step = z.d / 2;
    for (int a : {s, s + step})
        for (int b : {t, t + step}) {
            int m = (M.l + M.h) / 2, n = (N.l + N.h) / 2;
            for (R X : {R{M.l, m}, R{m, M.h}})
                for (R Y : {R{N.l, n}, R{n, N.h}})
                    visit(i + 1, a, b, X, Y, r);
        }
}

// Convert the exact thousandths used by the probability calculation.
int read_value() {
    int a = -1;
    cin >> a;
    assert(cin && 0 <= a && a <= 6000 && a * K % 1000 == 0);
    return a * K / 1000;
}
int main() {
    int j = 0;
    cin >> j;
    assert(cin && 4 <= j && j <= 16);
    target = j * K / 4;
    shift = read_value();
    cap = read_value();
    assert(shift == 4 * K / 25);
    int count = 0;
    cin >> count;
    assert(cin && 0 < count && count <= 64);
    for (int i = 0; i < count; i++) {
        int t = read_value(), lo = read_value(), hi = read_value();
        assert((i == 0 ? t == 0 : t > bands.back().start) && t < 3 * K && lo < hi);
        bands.push_back({t, {lo, hi}});
    }
    cin >> ws;
    assert(cin.eof());
    for (int n = 16; n <= limit; n *= 2)
        tables.emplace_back(n);
    int d = tables[0].d, q = 2 * d;
    for (int i = 0; i < 4; i++) {
        R r{shift * i / 2 - shift, shift * (i + 1) / 2 - shift};
        for (int s = 0; s < K; s += d)
            for (int t = max(s, K - d - s); s + t <= 2 * K && t < 2 * K; t += d) {
                R a = walls(s, s + d), b = walls(t, t + d);
                for (int m = a.l; m < a.h; m += q)
                    for (int y = b.l; y < b.h; y += q)
                        visit(0, s, t, {m, min(m + q, a.h)}, {y, min(y + q, b.h)}, r);
            }
    }
    assert(tables.front().tested > 0);
    cout << "Resolved level " << j << "\n";
}
