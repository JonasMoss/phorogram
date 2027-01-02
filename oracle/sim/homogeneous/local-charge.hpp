// Lower costs from combining a rival comparison with a cost, on
// one pair or triple. A successful charge can replace the sum of
// separate edge costs. Use the same vertices at both incident edges.
struct Charge {
    static constexpr I impossible = -(I(1) << 59);
    static constexpr int prices[] = {0, 1, 2, 4, 8};
    struct Point {
        int x[4], y[4], z[4];
        void init(const Cut &c, int eps) {
            for (int i = 0; i < 4; i++) {
                x[i] = c.x + (i & 1 ? c.r : -c.r);
                z[i] = c.h + (i & 2 ? c.e : -c.e - eps);
                y[i] = z[i] + int((__int128)signal * x[i] * x[i] / (I(1) << 44));
            }
        }
        // Shift from the nominal endpoint before the signal error allowance.
        I shift(int i, const Cut &c, int slope) const {
            return 1024LL * slope * (y[i] - c.y) - I(slope) * slope * (x[i] - c.x);
        }
    };
    struct Step {
        I score[4][4], cost[4][4], penalty[5];
        void init(const Point &a, const Point &b, int eps) {
            I lo = max(U, b.x[0] - a.x[1]), hi = min(2 * U, b.x[1] - a.x[0]);
            assert(U <= lo && lo <= hi && hi <= 2 * U);
            I span = max(0, min(U, b.x[0]) - max(-U, a.x[1]));
            I bias = I(__int128(6859) * (lo * lo - I(U) * U) * span / (12000LL << 10));
            I d = a.z[2] - a.z[0], e = b.z[2] - b.z[0];
            for (int n = 0; n < 5; n++) {
                I h = max<I>(0, prices[n] * span - hi), den = 2 * hi * hi;
                penalty[n] = I((__int128(U) * h * (d * d + e * e) + den - 1) / den);
            }
            for (int t = 0; t < 4; t++)
                for (int i = 0; i < 4; i++) {
                    int w = b.x[t] - a.x[i];
                    I dy = abs(b.y[t] - a.y[i]) + 4, dz = max(0, abs(b.z[t] - a.z[i]) - eps);
                    score[t][i] = w < U || w > 2 * U ? impossible
                                                     : I(((__int128(dy) * dy << 18) + w - 1) / w);
                    cost[t][i] = bias + I((__int128(dz) * dz * span << 18) / (hi * hi));
                }
        }
        void apply(int n, const I *a, I *b) const {
            for (int t = 0; t < 4; t++) {
                I best = -(I(1) << 62);
                for (int j = 0; j < 4; j++)
                    best = max(best, a[j] + score[t][j] - prices[n] * cost[t][j]);
                b[t] = best + penalty[n];
            }
        }
    };
    int m;
    vector<Point> ends;
    vector<Step> steps;
    Step &edge(int i, int j) {
        assert(m <= j - i && j - i <= 2 * m);
        return steps[i * (m + 1) + j - i - m];
    }
    void build(int size, const vector<Cut> &c) {
        m = size;
        assert(m == 8 || m == 16);
        ends.resize(c.size());
        steps.resize((m + 1) * c.size());
        int eps = (3 * H + 8 * m * m - 1) / (8 * m * m);
        for (int i = 0; i < int(c.size()); i++) {
            assert(abs(c[i].h) + c[i].e <= 32 * H);
            ends[i].init(c[i], eps);
            for (int j = max(0, i - 2 * m); j <= i - m; j++)
                edge(j, i).init(ends[j], ends[i], eps);
        }
    }
    // Upper bound on old score minus price * cost, plus the rival
    // shifts at the left and right endpoints with opposite signs.
    I upper(const Rival &r, const vector<Cut> &c, int i, int j, int k, int l, int n) {
        int d = l < 0 ? k : l;
        I a[4], b[4];
        for (int t = 0; t < 4; t++)
            a[t] = ends[i].shift(t, c[i], r.first);
        edge(i, j).apply(n, a, b);
        edge(j, k).apply(n, b, a);
        if (l >= 0)
            edge(k, l).apply(n, a, b);
        const I *z = l < 0 ? a : b;
        I high = -(I(1) << 62);
        for (int t = 0; t < 4; t++)
            high = max(high, z[t] - ends[d].shift(t, c[d], r.last));
        return high + 2048LL * (abs(r.first) + abs(r.last));
    }
    // A negative result excludes this pair or triple. No rival gives zero.
    int bound(const Rival &r, const vector<Cut> &c, int i, int j, int k, int l = -1) {
        if (r.score == -(I(1) << 60))
            return 0;
        int ans = 0;
        for (int n = 0; n < 5; n++) {
            I diff = r.score - upper(r, c, i, j, k, l, n);
            if (diff <= 0)
                continue;
            if (!n)
                return -1;
            ans = max(ans, int(min<I>(inf, diff / prices[n] / (1 << 24))));
        }
        return ans;
    }

    // Test each price independently against actual chord scores and
    // costs on feasible points sampled inside the input rectangles.
    void check(const vector<Cut> &c) {
        uint32_t state = 157;
        auto draw = [&]() { return state = state * 1664525u + 1013904223u; };
        auto sample = [&](int mid, int rad) { return mid + int(draw() % (2 * rad + 1)) - rad; };
        for (int rep = 0; rep < 5000; ++rep) {
            int id[4] = {int(draw() % (6 * m))};
            for (int t = 1; t < 4; t++)
                id[t] = id[t - 1] + m + draw() % (m + 1);
            Rival r;
            r.first = sample(0, 20 * S);
            r.last = sample(0, 20 * S);
            long double x[4], h[4], y[4], score = 0, cost = 0;
            auto shift = [&](int t, int slope) {
                const auto &a = c[id[t]];
                long double f = slope / (long double)S;
                return 2 * f * (y[t] - a.y / (long double)H) -
                       f * f * (x[t] - a.x / (long double)U);
            };
            for (int t = 0; t < 4; ++t) {
                const auto &a = c[id[t]];
                x[t] = sample(a.x, a.r) / (long double)U;
                h[t] = sample(a.h, a.e) / (long double)H;
                y[t] = h[t] + 0.5L * std::sqrt(6.859L) * x[t] * x[t];
                if (!t)
                    continue;
                long double w = x[t] - x[t - 1], dz = h[t] - h[t - 1], dy = y[t] - y[t - 1];
                if (w < 1 || w > 2)
                    break;
                score += dy * dy / w;
                cost += max(0.L, min(1.L, x[t]) - max(-1.L, x[t - 1])) *
                        (6.859L / 12 * (w * w - 1) + dz * dz / (w * w));
                if (t == 1)
                    continue;
                for (int n = 0; n < 5; ++n) {
                    I v = upper(r, c, id[0], id[1], id[2], t == 2 ? -1 : id[3], n);
                    long double lhs =
                        score - prices[n] * cost + shift(0, r.first) - shift(t, r.last);
                    assert(lhs <= v / 2199023255552.L + 1e-10L);
                }
            }
        }
    }
};

// One lower and one upper multiple of 1/8 for each 1/16 cell.
// In the replay verify attainment at the two ends to within 1/8 + 1/256.
bool rounded_keys(const Path &p, Path &out) {
    constexpr int m = 16, g = finest / m, unit = H / 8, error = unit + H / 256;
    assert(p.samples() == finest);
    auto down = [](int x) { return (x / unit - (x % unit < 0)) * unit; };
    for (int i = 0; i < 12 * m; ++i) {
        int lo = 32 * H, cap = 32 * H, base = -32 * H, hi = -32 * H;
        for (int j = i * g; j < (i + 1) * g; ++j) {
            const auto &z = p.bands[j];
            lo = min(lo, z.bottom);
            cap = min(cap, z.low.h + z.low.e);
            base = max(base, z.high.h - z.high.e);
            hi = max(hi, z.top);
        }
        int a = down(lo), b = -down(-hi);
        if (a < -32 * H || b > 32 * H || cap > a + error || base < b - error)
            return false;
        auto witness = [&](int l, int h) {
            return Cut((2 * i + 1) * (U / (2 * m)) - 6 * U, U / (2 * m), (l + h) / 2, (h - l) / 2);
        };
        out.bands.push_back({witness(a, min(a + error, b)), witness(max(a, b - error), b), a, b});
    }
    auto &last = out.bands.back();
    out.end = Cut(6 * U, 0, (last.top + last.bottom) / 2, (last.top - last.bottom) / 2);
    out.build();
    return true;
}
