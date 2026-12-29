// Unit-time bridges, heights in 1/64. Starting from the lower
// endpoint, d is the other endpoint, u and v are the excursions
// below 0 and above d. The formula is symmetric under reversal.
namespace bridge {
constexpr int scale = 64, reach = 4 * scale, limit = 7 * scale;
constexpr int cutoff = 48 * 2048;
constexpr I one = I(1) << 60;
I ex[cutoff + 1];

struct Threshold {
    uint32_t lo, hi;
};
struct Distribution {
    Threshold bounds[reach + 1];

    // A lower bound <= q and an upper bound >= q for p times
    // the CDF suffice. No rounding or tie assumptions at jumps.
    std::pair<int, int> enclose(uint32_t word) const {
        int a = 0, b = reach;
        if (bounds[b].lo <= word)
            return {-1, -1};
        while (b - a > 1) {
            int j = (a + b) / 2;
            if (bounds[j].lo > word)
                b = j;
            else
                a = j;
        }
        while (a > 0 && bounds[a].hi > word)
            --a;
        return {a, b};
    }
};
struct PairLaw {
    Distribution first;
    vector<Distribution> second;
};
PairLaw law[limit + 1];

I kernel(int d, int x) {
    int i = x * (x + d);
    return i > cutoff ? 0 : ex[i];
}

// In units of 2^-60, absolute error below 2048. Stop at the first
// pair past the cutoff, even when one of the other terms is zero.
I joint(int d, int u, int v) {
    if (!u || !v)
        return 0;
    int r = u + v + d;
    I f = one - kernel(d, u) - kernel(d, v);
    for (int j = r; (j - d) * j <= cutoff; j += r)
        f += kernel(d, j) + kernel(d, j - d) - kernel(d, j + u) - kernel(d, j + v);
    return f;
}

uint32_t portion(I a, I b, bool up) {
    if (a <= 0)
        return 0;
    if (a >= b)
        return prime;
    return uint32_t((__int128(a) * prime + (up ? b - 1 : 0)) / b);
}
void build() {
    assert(ex[0] == one && ex[cutoff] == 0);
    for (int j = 1; j <= cutoff; j++)
        assert(0 <= ex[j] && ex[j] <= ex[j - 1]);
    for (int d = 0; d <= limit; d++) {
        auto &tab = law[d];
        auto &cdf = tab.first.bounds;
        I prev[reach + 1]{};
        cdf[0] = {0, 0};
        for (int u = 1; u <= reach; u++) {
            I f = one - kernel(d, u);
            cdf[u] = {portion(f - 1, one, false), portion(f, one, true)};
            I mass = kernel(d, u - 1) - kernel(d, u);
            tab.second.emplace_back();
            auto &col = tab.second.back().bounds;
            col[0] = {0, 0};
            for (int v = 1; v <= reach; v++) {
                I value = joint(d, u, v);
                I a = value - prev[v];
                prev[v] = value;
                assert(-4096 <= a && a <= mass + 4097);
                col[v] = {portion(a - 4096, mass + 1, false),
                          mass > 1 ? portion(a + 4096, mass - 1, true) : prime};
            }
            if (cdf[u].lo >= prime - 1)
                break;
        }
        // Use the last certified bound through the end of the table.
        for (int u = int(tab.second.size()) + 1; u <= reach; u++)
            cdf[u] = {prime - 1, prime};
    }
}
bool draw(int d, uint32_t j, uint32_t k, int &lo, int &hi, int &lerr, int &herr) {
    auto &tab = law[d];
    auto [i, b] = tab.first.enclose(j);
    if (i < 0)
        return false;
    int a = reach, c = 0;
    assert(b <= int(tab.second.size()));
    for (int t = i; t < b; t++) {
        auto [p, q] = tab.second[t].enclose(k);
        if (p < 0)
            return false;
        a = min(a, p);
        c = max(c, q);
    }
    lo = (i + b) * 64;
    hi = (a + c) * 64;
    lerr = (b - i) * 64;
    herr = (c - a) * 64;
    return true;
}
} // namespace bridge

// Emit repeatable points for the independent sine-series check.
namespace bridge {
void examples() {
    uint32_t word = 211;
    auto next = [&]() { return word = word * 1664525u + 1013904223u; };
    for (int i = 0; i < 600; i++) {
        int d = (i < 8 ? 0 : int(next() % (limit + 1)));
        int u = (i < 8 ? i + 1 : 1 + int(next() % law[d].second.size()));
        int v = (i < 8 ? i + 1 : 1 + int(next() % (i % 3 == 0 ? reach : scale)));
        auto t = law[d].second[u - 1].bounds[v];
        std::cout << d << " " << u << " " << v << " " << joint(d, u, v) << " " << t.lo << " "
                  << t.hi << "\n";
    }
}
} // namespace bridge

bool gaussian_grid(Path &path, const Seed &seed, vector<double> &w, int &err) {
    static_assert(std::numeric_limits<double>::is_iec559 && sizeof(double) == 8);
    assert(w.size() == cells + 1);
    double uncertainty = 0;
    for (int i = 0; i < cells; i++) {
        if (seed[i] == 0 || seed[i] == prime - 1)
            return false;
        w[i + 1] = w[i] + normal(seed[i], uncertainty) / 128;
        if (abs(w[i + 1]) > 28)
            return false;
    }
#ifdef REFINE
    if (uncertainty / 128 > .001)
        return false;
    err = uncertainty / 128 > .00010 ? 1120 : 112;
#else
    if (uncertainty / 128 > .00010)
        return false;
    err = 112;
#endif
    // Upper bounds on two clipped squares using the grid error above.
    auto at = [&](int k) -> I { return int(H * w[6 * n + k * n / 2]); };
    auto clipped = [&](I z, int count, int variance) {
        I a = abs(z) + count * err;
        I den = variance * (I(1) << 23);
        return int(min<I>(12 * U, (a * a + den - 1) / den));
    };
    I z = 0;
    for (int k = 1; k <= 3; k++)
        z += at(k) - at(-k);
    path.control = clipped(z, 6, 14);
#ifdef REFINE
    I y = at(3) + at(-3) + at(2) + at(-2) - at(1) - at(-1) - 2 * at(0);
    path.control = 2 * path.control + clipped(y, 8, 6);
#endif
    return true;
}

bool range(Path &path, const Seed &seed) {
    vector<double> w(cells + 1);
    int err;
    if (!gaussian_grid(path, seed, w, err))
        return false;
    const int pad = err + 80;
    path.end = Cut(6 * U, 0, int(w.back() * H), pad);
    constexpr int block = n / finest;
    path.bands.reserve(12 * finest);
    for (int i = 0; i < cells; i += block) {
        int bottom = 32 * H, top = -32 * H;
        Cut low, high;
        for (int j = i; j < i + block; j++) {
            int x = int(w[j] * H), y = int(w[j + 1] * H);
            int d = (abs(y - x) + 64) / 128;
            int l, r, u, v;
            if (d > bridge::limit ||
                !bridge::draw(d, seed[cells + j], seed[2 * cells + j], l, r, u, v))
                return false;
            int q = min(x, y), a = q - l, b = q + d * 128 + r;
            int t = 8 * j + 4 - 6 * U;
            if (a - u < bottom) {
                bottom = a - u;
                low = Cut(t, 4, a, pad + u);
            }
            if (b + v > top) {
                top = b + v;
                high = Cut(t, 4, b, pad + v);
            }
        }
        path.bands.push_back({low, high, bottom - pad, top + pad});
    }
    path.build();
    return true;
}
