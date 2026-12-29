// Continuous radius-six level counts, d = 19/10. See knot-noise.md.
// Floating point selects challengers. All score and loss bounds on a given
// set of path enclosures use integers. Compile with assertions enabled.
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <limits>

#include <vector>
#ifdef NDEBUG
#error "Assertions required"
#endif
using std::abs;
using std::max;
using std::min;
using std::vector;
using I = int64_t;
constexpr int U = 1 << 17, H = 1 << 20, S = 1 << 12;
constexpr int signal = 1406048416; // floor(2^29 * sqrt(6859/1000))
static_assert((__int128)signal * signal * 1000 < ((__int128)6859 << 58));
static_assert((__int128)(signal + 1) * (signal + 1) * 1000 > ((__int128)6859 << 58));
#ifdef JOINT
constexpr int inf = 64 * U, base = 8, finest = 8192;
#else
constexpr int inf = 64 * U, base = 8, finest = 2048;
#endif
constexpr int budget = 1 << 18;

struct Cut {
    int x, r;     // time centre and radius, in 1/U
    int h, e;     // noise centre and radius, in 1/H
    int y, trend; // centre data and signal slope, in 1/H
    Cut(int t = 0, int rad = 0, int w = 0, int err = 0)
        : x(t), r(rad), h(w), e(err), y(w + int((__int128)signal * t * t / (I(1) << 44))),
          trend(int(I(signal) * t / (1 << 26))) {
        assert(abs(x) + r <= 6 * U && r >= 0 && r <= U / 16);
        assert(abs(h) <= 32 * H && 0 <= e && e <= 64 * H);
    }
    // Error of data minus an affine function of slope (a+b)/(2S).
    I radius(int a, int b) const {
        I v = abs(I(trend) - 128LL * (a + b)) + 2;
        return e + 2 + ((v + 12 * r) * r + U - 1) / U;
    }
    I change(int a, int b) const { return 1024LL * abs(a - b) * radius(a, b); }
};

struct Line {
    I score;
    int slope;
    Line(const Cut &a, const Cut &b) {
        int w = b.x - a.x, dy = b.y - a.y;
        assert(w >= 15 * U / 16);
        slope = int(512LL * dy / w);
        score = 1024LL * slope * dy - I(slope) * slope * w;
    }
};
struct Edge {
    I score;
    int slope, cost;
    Edge(const Cut &a, const Cut &b) {
        Line l(a, b);
        slope = l.slope;
        I residual = (abs(512LL * (b.y - a.y) - I(slope) * (b.x - a.x)) + 511) / 512 +
                     a.radius(slope, slope) + b.radius(slope, slope);
        score = l.score + 2 * residual * residual;
        I w = b.x - a.x;
        I low = max<I>(U, w - a.r - b.r), high = min<I>(2 * U, w + a.r + b.r);
        int overlap = max(0, min(U, b.x - b.r) - max(-U, a.x + a.r));
        I delta = min(16 * H, max(0, abs(b.h - a.h) - a.e - b.e));
        I rate = 571 * (low * low - I(U) * U) / (1000 * U) + 2048 * delta * delta / (high * high);
        cost = int(min<I>(inf, rate * overlap / U));
    }
};
struct Rival {
    I score = -(I(1) << 60);
    int first = 0, last = 0;
    void split(const Cut &a, const Cut &x, const Cut &b) {
        Line p(a, x), q(x, b);
        score = p.score + q.score - x.change(p.slope, q.slope);
        first = p.slope;
        last = q.slope;
    }
    void triple(const Cut &a, const Cut &x, const Cut &y, const Cut &b) {
        Line p(a, x), q(x, y), r(y, b);
        score =
            p.score + q.score + r.score - x.change(p.slope, q.slope) - y.change(q.slope, r.slope);
        first = p.slope;
        last = r.slope;
    }
    bool beats(const Cut &a, const Cut &b, I old, int left, int right) const {
        return score > old + a.change(first, left) + b.change(last, right);
    }
};

struct Band {
    Cut low, high;   // two points known to occur
    int bottom, top; // bounds throughout the cell
};
struct Index {
    int lo, hi;
};
struct Path {
#ifdef REFINE
    int control = 36 * U; // 2J + J2, including on a dropped grid
#else
    int control = 12 * U;
#endif
    vector<Band> bands;
    vector<vector<Index>> range;
    Cut end;
    Index combine(Index a, Index b) const {
        return {bands[a.lo].low.h < bands[b.lo].low.h ? a.lo : b.lo,
                bands[a.hi].high.h > bands[b.hi].high.h ? a.hi : b.hi};
    }
    void build() {
        int n = int(bands.size());
        range.clear();
        range.emplace_back(n);
        for (int i = 0; i < n; i++)
            range[0][i] = {i, i};
        for (int k = 1; 2 * k <= n; k *= 2) {
            vector<Index> v(n + 1 - 2 * k);
            auto &prev = range.back();
            for (int j = 0; j < int(v.size()); j++)
                v[j] = combine(prev[j], prev[j + k]);
            range.push_back(std::move(v));
        }
    }
    // Two witnesses somewhere in the half-open index range [i,j).
    Index query(int i, int j) const {
        assert(i >= 0 && i < j && j <= int(bands.size()));
        int k = 31 - __builtin_clz(unsigned(j - i));
        auto &v = range[k];
        return combine(v[i], v[j - (1 << k)]);
    }
    int samples() const {
        assert(bands.size() % 12 == 0);
        return int(bands.size() / 12);
    }
    Cut cell(int i, int m) const {
        if (i == 12 * m)
            return end;
        int g = samples() / m;
        int l = bands[i * g].bottom, r = bands[i * g].top;
        for (int j = i * g + 1; j < (i + 1) * g; j++) {
            l = min(l, bands[j].bottom);
            r = max(r, bands[j].top);
        }
        return Cut(i * (U / m) + U / (2 * m) - 6 * U, U / (2 * m), (l + r) / 2, (r - l + 1) / 2);
    }
};

struct Vertex {
    int i, j, k;
    int start, len, value;
    bool alive;
    int sub[8];
    Edge left, right;
#ifdef CHARGE
    int prefix_i = inf, prefix_j = inf, pair_cost = 0;
#endif
};
struct Graph {
    vector<Vertex> v;
    vector<int> arcs;
    int m = 0, value = inf;

#ifdef REFINE
    // Only remove paths that already cost more than cap. Save a lower bound
    // for the removed paths, to limit the credit at every finer resolution.
    int prune(int cap) {
        int bound = inf;
        vector<int> tail(v.size(), inf);
        for (int i = int(v.size()) - 1; i >= 0; --i) {
            auto &x = v[i];
            if (!x.alive)
                continue;
            if (x.k >= 10 * m)
                tail[i] = 0;
            int end = x.start;
            for (int j = x.start; j < x.start + x.len; j++) {
                int k = arcs[j];
                auto &y = v[k];
                if (!y.alive)
                    continue;
                int z = tail[k] + y.right.cost;
                if (x.value + z > cap) {
                    bound = min(bound, x.value + z);
                    continue;
                }
                arcs[end++] = k;
                tail[i] = min(tail[i], z);
            }
            x.len = end - x.start;
            if (x.value + tail[i] > cap) {
                bound = min(bound, x.value + tail[i]);
                x.alive = false;
            }
        }
        return bound;
    }
#endif
    void trim() {
        // A finite prefix value already guarantees forward reachability.
        for (int a = int(v.size()) - 1; a >= 0; a--) {
            auto &r = v[a];
            r.alive = false;
            if (r.value >= inf)
                continue;
            if (r.k >= 10 * m) {
                value = min(value, r.value);
                r.alive = true;
                continue;
            }
            int end = r.start;
            for (int z = r.start; z < r.start + r.len; z++)
                if (v[arcs[z]].alive)
                    arcs[end++] = arcs[z];
            r.len = end - r.start;
            r.alive = r.len > 0;
        }
    }
};

struct Bound {
    I id = -1;
    Rival top;
};
#ifdef REFINE
constexpr int cachebits = 14;
#else
constexpr int cachebits = 15;
#endif
#ifdef JOINT
constexpr int npair = 8, ntriple = 5;
#else
constexpr int npair = 10, ntriple = 6;
#endif
struct Limit {};

#ifdef CHARGE
#include "local-charge.hpp"
#endif
struct Test {
#ifdef CHARGE
    Charge charge;
#endif
    const Path &p;
    int m, n, g;
    vector<Cut> cells;
    vector<Bound> cache2, cache3;
    Graph result;
    Test(int m, const Path &p)
        : p(p), m(m), n(12 * m), g(p.samples() / m), cache2(1 << cachebits), cache3(1 << cachebits) {
        assert(g > 0 && g * m == p.samples());
        result.m = m;
#ifdef REFINE
        result.v.reserve(65536);
        result.arcs.reserve(1 << 17);
#endif
        cells.reserve(n + 1);
        for (int i = 0; i <= n; i++)
            cells.push_back(p.cell(i, m));
    }
#ifdef CHARGE
    void use_charge() { charge.build(m, cells); }
#endif
    static double estimate(const Cut &a, const Cut &b) {
        double z = b.y - a.y;
        return z * z / (b.x - a.x);
    }
    // Use representative scores only to nominate a rival. The integer
    // comparison certifies it even when the chosen rival is suboptimal.
    Rival best(int i, int k, bool three) {
        I key = I(i) * (n + 1) + k;
        auto &z = (three ? cache3 : cache2)[(unsigned(key) * 2654435761u) >> (32 - cachebits)];
        if (z.id == key)
            return z.top;
        z.id = key;
        int lo = (i + m + 1) * g, hi = (k - m) * g;
        auto &a = cells[i];
        auto &b = cells[k];
        Rival q;
        if (!three) {
            double value = -1;
            const Cut *win = nullptr;
            for (int r = 0; r < npair; r++) {
                int x = lo + (hi - lo) * r / npair, y = lo + (hi - lo) * (r + 1) / npair;
                if (y <= x)
                    continue;
                auto e = p.query(x, y);
                for (auto s : {&p.bands[e.lo].low, &p.bands[e.hi].high}) {
                    double v = estimate(a, *s) + estimate(*s, b);
                    if (v > value)
                        value = v, win = s;
                }
            }
            if (win) {
                assert(win->x - win->r >= a.x + a.r + U && b.x - b.r >= win->x + win->r + U);
                q.split(a, *win, b);
            }
        } else {
            q = best(i, k, false);
            hi -= g * m;
            if (hi > lo) {
                const Cut *left[2 * ntriple];
                double prefix[2 * ntriple], value = -1;
                const Cut *u = nullptr, *v = nullptr;
                int count = 0;
                for (int r = 0; r < ntriple; r++) {
                    int x = lo + (hi - lo) * r / ntriple, y = lo + (hi - lo) * (r + 1) / ntriple;
                    if (x == y)
                        continue;
                    auto e = p.query(x, y), f = p.query(x + g * m, y + g * m);
                    for (auto s : {&p.bands[e.lo].low, &p.bands[e.hi].high}) {
                        left[count] = s;
                        prefix[count++] = estimate(a, *s);
                    }
                    for (auto s : {&p.bands[f.lo].low, &p.bands[f.hi].high}) {
                        double last = estimate(*s, b);
                        for (int j = 0; j < count; j++) {
                            auto t = left[j];
                            if (s->x - t->x < U + s->r + t->r)
                                continue;
                            double proposal = prefix[j] + last + estimate(*t, *s);
                            if (proposal > value)
                                value = proposal, u = t, v = s;
                        }
                    }
                }
                if (u) {
                    assert(u->x - u->r >= a.x + a.r + U && b.x - b.r >= v->x + v->r + U);
                    assert(v->x - v->r >= u->x + u->r + U);
                    Rival alt;
                    alt.triple(a, *u, *v, b);
                    if (alt.score > q.score)
                        q = alt;
                }
            }
        }
        return z.top = q;
    }
    int add(int i, int j, int k) {
        if (j - i < m || j - i > 2 * m || k - j < m || k - j > 2 * m || k > n)
            return -1;
        Edge a(cells[i], cells[j]), b(cells[j], cells[k]);
        if (k - i > 2 * m &&
            best(i, k, false)
                .beats(cells[i], cells[k], a.score + b.score + cells[j].change(a.slope, b.slope),
                       a.slope, b.slope))
            return -1;
        int r = int(result.v.size());
        if (r >= budget)
            throw Limit{};
        result.v.push_back(
            {i, j, k, 0, 0, i <= 2 * m ? min(inf, a.cost + b.cost) : inf, false, {}, a, b});
#ifdef CHARGE
        if (!charge.steps.empty()) {
            int value = charge.bound(best(i, k, false), cells, i, j, k);
            if (value < 0) {
                result.v.pop_back();
                return -1;
            }
            auto &node = result.v.back();
            node.pair_cost = value;
            if (i <= 2 * m) {
                node.prefix_i = 0;
                node.prefix_j = a.cost;
                node.value = max(node.value, value);
            }
        }
#endif
        return r;
    }
    void link(int r, int s) {
        if (s < 0)
            return;
        auto &a = result.v[r];
        auto &b = result.v[s];
        assert(a.j == b.i && a.k == b.j && r < s);
        const auto &x = a.left, &y = a.right, &z = b.right;
        I sum = x.score + y.score + z.score + cells[a.j].change(x.slope, y.slope) +
                cells[a.k].change(y.slope, z.slope);
        if (best(a.i, b.k, true).beats(cells[a.i], cells[b.k], sum, x.slope, z.slope))
            return;
        int update = a.value + z.cost;
#ifdef CHARGE
        if (!charge.steps.empty()) {
            int value = charge.bound(best(a.i, b.k, true), cells, a.i, a.j, a.k, b.k);
            if (value < 0)
                return;
            b.prefix_i = min(b.prefix_i, a.prefix_j);
            b.prefix_j = min(b.prefix_j, a.value);
            int extra = max(a.prefix_j + b.pair_cost, a.prefix_i + value);
            update = max(update, extra);
        }
#endif
        if (result.arcs.size() >= 4 * budget)
            throw Limit{};
        result.arcs.push_back(s);
        a.len++;
        b.value = min(b.value, update);
    }
    void go(Graph &last) {
        if (!last.m) {
            int r = m + 1;
            vector<int> ids((n + 1) * r * r, -1);
            auto id = [&](int i, int j, int k) -> int & {
                return ids[(i * r + j - i - m) * r + k - j - m];
            };
            for (int j = 2 * m; j < 10 * m; j++)
                for (int i = j - 2 * m; i <= j - m; i++)
                    for (int k = j + m; k <= j + 2 * m; k++)
                        id(i, j, k) = add(i, j, k);
            for (int src = 0; src < (int)result.v.size(); src++) {
                auto &a = result.v[src];
                if (a.value >= inf || a.k >= 10 * m)
                    continue;
                a.start = result.arcs.size();
                for (int l = a.k + m; l <= a.k + 2 * m; l++)
                    link(src, id(a.j, a.k, l));
            }
        } else {
            for (auto &a : last.v)
                if (a.alive)
                    for (int t = 0; t < 8; t++)
                        a.sub[t] =
                            add(2 * a.i + (t >> 2), 2 * a.j + ((t >> 1) & 1), 2 * a.k + (t & 1));
            for (auto &a : last.v)
                if (a.alive && a.k < 10 * last.m) {
                    for (int t = 0; t < 8; t++) {
                        int r = a.sub[t];
                        if (r < 0 || result.v[r].value >= inf)
                            continue;
                        result.v[r].start = result.arcs.size();
                        for (int j = a.start; j < a.start + a.len; j++) {
                            auto &b = last.v[last.arcs[j]];
                            link(r, b.sub[(t & 3) * 2]);
                            link(r, b.sub[(t & 3) * 2 + 1]);
                        }
                    }
                }
        }
        result.trim();
    }
};
#ifdef JOINT
constexpr int n = 1 << 14, cells = 12 * n, words = cells * 3, grid = 1 << 12;
#else
constexpr int n = 1 << 16, cells = 12 * n, words = cells * 2, grid = 1 << 12;
#endif
constexpr uint32_t prime = 2147483647;
using Seed = vector<uint32_t>;
double norm[30 * grid + 1], neglog[31 * grid + 1];

double interp(const double *table, uint32_t w) {
    int k = 31 - __builtin_clz(w);
    double u = double(w) * grid / (1u << k);
    int j = int(u), index = k * grid + j - grid;
    return table[index] + (u - j) * (table[index + 1] - table[index]);
}
double normal(uint32_t word, double &radius) {
    uint32_t w = min(word, prime - 1 - word);
    assert(w);
    if (w >= (1u << 30) - 1) {
        radius += 1e-7;
        return 0.;
    }
    double a = interp(norm, w), b = w + 2 == (1u << 30) ? 0. : interp(norm, w + 2);
    radius += (a - b) * .5 + 2e-8;
    return word < (1u << 30) ? (a + b) * .5 : -(a + b) * .5;
}
#ifdef JOINT
#include "local-extrema.hpp"
#else
bool range(Path &path, const Seed &seed) {
    static_assert(std::numeric_limits<double>::is_iec559 && sizeof(double) == 8);
    // Anchor at the left endpoint. Every test uses only increments.
    vector<double> w(cells + 1);
    double uncertainty = 0;
    for (int i = 0; i < cells; i++) {
        if (seed[i] == 0 || seed[i] == prime - 1)
            return false;
        w[i + 1] = w[i] + normal(seed[i], uncertainty) / 256;
        if (abs(w[i + 1]) > 28)
            return false;
    }
    if (uncertainty / 256 > .00015)
        return false;
    constexpr int pad = 512;
    path.end = Cut(6 * U, 0, int(w.back() * H), pad);
    constexpr int block = n / finest;
    path.bands.reserve(12 * finest);
    for (int i = 0; i < cells; i += block) {
        auto [l, r] = std::minmax_element(w.begin() + i, w.begin() + i + block + 1);
        Cut low(2 * int(l - w.begin()) - 6 * U, 0, int(*l * H), pad);
        Cut high(2 * int(r - w.begin()) - 6 * U, 0, int(*r * H), pad);
        double mid = *l + *r;
        int bottom = low.h, top = high.h;
        for (int j = i; j < i + block; j++) {
            uint32_t u = seed[cells + j];
            if (u < 4)
                return false;
            double e = interp(neglog, u);
            double a = w[j] + w[j + 1], b = w[j] - w[j + 1];
            double depth = std::sqrt(b * b + 2 * e / n);
            double guard = std::sqrt(b * b + 52. / n);
            int t = 2 * j + 1 - 6 * U;
            if (a <= mid) {
                int x = int(H * .5 * (a - depth));
                if (x < low.h)
                    low = Cut(t, 1, x, pad);
                top = max(top, int(H * .5 * (a + guard)));
            } else {
                int x = int(H * .5 * (a + depth));
                if (x > high.h)
                    high = Cut(t, 1, x, pad);
                bottom = min(bottom, int(H * .5 * (a - guard)));
            }
        }
        path.bands.push_back({low, high, min(low.h, bottom) - pad, max(high.h, top) + pad});
    }
    path.build();
    return true;
}
#endif
// Evaluate sample comparisons independently in uncentred chord coordinates.
// This also checks the units of the integer bounds against actual losses.
void score_checks() {
    struct Actual {
        long double x, h, y;
    };
    uint32_t state = 457;
    auto draw = [&]() { return state = state * 1664525u + 1013904223u; };
    long double exact = std::sqrt(6.859L);
    auto point = [&](Cut c) {
        long double x = (c.x + (draw() & (1u << 30) ? c.r : -c.r)) / (long double)U;
        long double h = (c.h + (draw() & (1u << 30) ? c.e : -c.e)) / (long double)H;
        return Actual{x, h, h + 0.5L * exact * x * x};
    };
    auto chord = [](Actual a, Actual b) { return (b.y - a.y) * (b.y - a.y) / (b.x - a.x); };
    for (int rep = 0; rep < 30000; rep++) {
        int r = 1 << (draw() % 14);
        auto make = [&](int x) {
            return Cut(x, r, int(draw() % (50 * H)) - 25 * H, int(draw() % (5 * H)));
        };
        Cut a = make(-2 * U), i = make(-U / 2), j = make(U), b = make(5 * U / 2);
        Cut x = make(-U / 4), y = make(11 * U / 8);
        auto A = point(a), I1 = point(i), J = point(j), B = point(b), X = point(x), Y = point(y);
        Edge l(a, i), c(i, j), h(j, b);
        long double len = J.x - I1.x, dh = J.h - I1.h;
        long double loss = (6.859L / 12 * (len * len - 1) + dh * dh / (len * len)) *
                           (min(1.L, J.x) - max(-1.L, I1.x));
        assert(c.cost <= loss * U + 1.e-6L);
        I old =
            l.score + c.score + h.score + i.change(l.slope, c.slope) + j.change(c.slope, h.slope);
        long double actual = chord(A, I1) + chord(I1, J) + chord(J, B);
        for (int m : {2, 3}) {
            Rival p;
            if (m == 2)
                p.split(a, x, b);
            else
                p.triple(a, x, y, b);
            long double alt = chord(A, X) + (m == 2 ? chord(X, B) : chord(X, Y) + chord(Y, B));
            I bound = old - p.score + a.change(p.first, l.slope) + b.change(h.slope, p.last);
            assert(actual - alt <= bound / 2199023255552.L + 1.e-10L);
        }
    }
}
#ifdef JOINT
constexpr int levels = 11;
static_assert((base << (levels - 1)) == finest && U == 8 * n);
#else
constexpr int levels = 9;
static_assert((base << (levels - 1)) == finest && U == 2 * n);
#endif
struct Row {
    int count[levels] = {}, completed = -1, value = 0, control = 12 * U;
};
Row solve(const Path &path, int through = finest) {
    Graph last;
    Row out;
    out.completed = 0;
    out.control = path.control;
#ifdef REFINE
    int limit = inf;
#endif
    for (int i = 0; i < levels && (base << i) <= through; i++) {
        try {
            Test test(base << i, path);
            test.go(last);
#ifdef REFINE
            test.result.value = min(test.result.value, limit);
#endif
            last = std::move(test.result);
            out.count[i] = min(32, max(0, 4 * last.value - 1) / U);
            if (i)
                out.count[i] = max(out.count[i], out.count[i - 1]);
            ++out.completed;
#ifdef JOINT
            out.value = max(out.value, min(48 * U, 4 * last.value));
            if (out.value == 48 * U)
                break;
#ifdef REFINE
            if (out.value >= 4 * limit)
                break;
            if (test.m >= 2048 && test.m < finest) {
                auto alive = [&]() {
                    int count = 0;
                    for (const auto &v : last.v)
                        count += v.alive;
                    return count;
                };
                // Start only when the previous protocol would have stopped.
                if (alive() > (test.m == 2048 ? 30000 : 12000)) {
                    for (int slack : {16, 8, 4, 2, 1}) {
                        int cap = min(limit, min(12 * U, last.value + slack * U / 64));
                        limit = min(limit, last.prune(cap));
                        if (alive() <= 12000)
                            break;
                    }
                    if (alive() > 18000)
                        break;
                }
            }
#else
            if (test.m >= 2048) {
                int alive = 0;
                for (auto &a : last.v)
                    alive += a.alive;
                if (alive > (test.m == 2048 ? 30000 : 12000))
                    break;
            }
#endif
#else
            if (out.count[i] == 32)
                break;
#endif
        } catch (const Limit &) {
            break;
        }
    }
    for (int i = max(1, out.completed); i < levels; i++)
        out.count[i] = out.count[i - 1];
    return out;
}
Row credit(const Seed &seed) {
    Path path;
    if (!range(path, seed)) {
        Row row;
        row.control = path.control;
        return row;
    }
    return solve(path);
}

// Direct small-mesh recurrence. Try all widths, without using the surviving
// vertices or links from the adaptive search. Check both generations of tests.
int direct(Test &fine, Test *coarse) {
    int m = fine.m, d = m + 1;
    vector<int> tab((fine.n + 1) * d * d, inf);
    auto state = [&](int i, int j, int k) -> int & {
        return tab[(i * d + j - i - m) * d + k - j - m];
    };
    auto valid = [&](int i, int j, int k, int l) {
        for (Test *u : {&fine, coarse}) {
            if (!u)
                continue;
            auto &c = u->cells;
            Edge a(c[i], c[j]), b(c[j], c[k]);
            I top = a.score + b.score + c[j].change(a.slope, b.slope);
            if (k - i > 2 * u->m && u->best(i, k, false).beats(c[i], c[k], top, a.slope, b.slope))
                return false;
            if (l >= 0) {
                Edge e(c[k], c[l]);
                top += e.score + c[k].change(b.slope, e.slope);
                if (u->best(i, l, true).beats(c[i], c[l], top, a.slope, e.slope))
                    return false;
            }
            i /= 2;
            j /= 2;
            k /= 2;
            l /= 2;
        }
        return true;
    };
    auto cost = [&](int i, int j) { return Edge(fine.cells[i], fine.cells[j]).cost; };
    int ans = inf;
    for (int j = 2 * m; j < 10 * m; j++)
        for (int i = j - 2 * m; i <= j - m; i++)
            for (int k = j + m; k <= j + 2 * m; k++) {
                if (!valid(i, j, k, -2))
                    continue;
                int v = state(i, j, k);
                if (i <= 2 * m)
                    v = min(v, cost(i, j) + cost(j, k));
                if (v == inf)
                    continue;
                if (k >= 10 * m)
                    ans = min(ans, v);
                else
                    for (int l = k + m; l <= k + 2 * m; l++)
                        if (valid(i, j, k, l))
                            state(j, k, l) = min(state(j, k, l), v + cost(k, l));
            }
    return ans;
}

uint32_t reduce(uint64_t x) {
    uint64_t s = (x & prime) + (x >> 31);
    return uint32_t(s >= prime ? s - prime : s);
}

// Add independent multiples of two geometric progressions, modulo prime.
void walk_step(Seed &state, const uint32_t *a) {
    uint64_t u = a[0], v = a[2];
    for (auto &x : state) {
        uint64_t sum = x + u + v;
        if (sum >= prime)
            sum -= prime;
        x = uint32_t(sum >= prime ? sum - prime : sum);
        u = reduce(u * a[1]);
        v = reduce(v * a[3]);
    }
}

// Compare the graph and direct recurrence on exact piecewise-linear
// paths. In the plateau example the half-shifted lattice has zero
// excess but a single two-bin split defeats every cheap list.
void plateau_checks() {
    static_assert(U % finest == 0 && H % U == 0);
    for (int height : {0, 5}) {
        Path path;
        auto at = [=](int t) {
            int noise = height * min(2 * abs(t), U) * (H / U);
            return Cut(t, 0, noise, 0);
        };
        for (int i = 0; i < 12 * finest; ++i) {
            Cut a = at(i * (U / finest) - 6 * U);
            Cut b = at((i + 1) * (U / finest) - 6 * U);
            if (a.h > b.h)
                std::swap(a, b);
            path.bands.push_back({a, b, a.h, b.h});
        }
        path.end = at(6 * U);
        path.build();
        Graph empty;
        Test first(base, path);
        first.go(empty);
        int cost = first.result.value;
        assert(cost == direct(first, nullptr));
        assert(height ? cost > 8 * U : cost == 0);
    }
}

#ifdef REFINE
// On the complete unpruned graph, find the cheapest path touching
// any vertex or arc dropped by the reverse pass.
void check_pruning(const Graph &g, int cap) {
    Graph kept = g;
    int bound = kept.prune(cap), first = inf;
    vector<int> suffix(g.v.size(), inf);
    for (int i = int(g.v.size()) - 1; i >= 0; --i) {
        const auto &a = g.v[i], &b = kept.v[i];
        if (!a.alive)
            continue;
        if (a.k >= 10 * g.m)
            suffix[i] = 0;
        auto start = kept.arcs.begin() + b.start, end = start + b.len;
        for (int j = a.start; j < a.start + a.len; j++) {
            int k = g.arcs[j];
            assert(k > i);
            int loss = g.v[k].right.cost + suffix[k];
            suffix[i] = min(suffix[i], loss);
            if (std::find(start, end, k) == end)
                first = min(first, a.value + loss);
        }
        if (!b.alive)
            first = min(first, a.value + suffix[i]);
    }
    assert(first == bound && (first == inf || first > cap));
}
#endif

void checks() {
    score_checks();
    plateau_checks();
    Seed p(words, prime / 2);
    assert(credit(p).count[levels - 1] == 0);
    p[0] = 0;
    assert(credit(p).completed == -1);
    p[0] = prime / 2;
#ifdef REFINE
    // The wider padding must cover an otherwise rejected Gaussian word.
    Path large;
    p[n] = 1;
    assert(range(large, p) && large.end.e == 1200);
    p[n] = prime / 2;
#endif
#ifdef JOINT
    p[cells] = prime - 1;
#else
    p[cells] = 0;
#endif
    assert(credit(p).completed == -1);
    for (uint32_t a : {0u, 1u, 123456789u, prime - 1}) {
        uint32_t b[] = {a, prime - 3, prime - 1, a};
        Seed s(4096, a);
        walk_step(s, b);
        uint64_t u = b[0], v = b[2];
        for (auto x : s) {
            assert(x == (a + u + v) % prime);
            u = (u * b[1]) % prime;
            v = (v * b[3]) % prime;
        }
    }
    for (unsigned a = 1; a <= 5; a++) {
        uint32_t x = a;
        for (auto &y : p) {
            x = x * 1664525u + 1013904223u;
            y = 8 + x % (prime - 16);
        }
        Path path;
        assert(range(path, p));
        Graph empty;
        Test first(base, path), second(2 * base, path);
        first.go(empty);
        second.go(first.result);
        assert(direct(first, nullptr) == first.result.value);
        assert(direct(second, &first) == second.result.value);
#ifdef REFINE
        for (int k : {0, 1, 4, 16, 48}) {
            check_pruning(first.result, k * U / 4);
            check_pruning(second.result, k * U / 4);
        }
#endif
    }
}

#ifdef RIGID
// Upper bound for N(Q3) using *all* phases i/n of a unit lattice.
// Each bin's squared increment gets its own overlap with [-1,1].
int rigid(const vector<double> &w, int err) {
    using Wide = __int128;
    constexpr Wide den = Wide(n) * H * H;
    auto square = [&](int j) {
        I a = abs(int(H * w[j+n]) - int(H * w[j])) + 2 * err;
        return Wide(a) * a;
    };
    int upper = 32;
    for (int i = 0; i < n; ++i) {
        int j = 4*n + i;
        Wide num = 4 * (i * square(j) + n * square(j+n) + (n-i) * square(j+2*n));
        assert(num > 0);
        upper = min(upper, int((num - 1) / den));
    }
    return upper;
}
#endif

#ifdef UPPER
#include "local-upper.hpp"
#endif
#ifdef COARSE
#include "local-coarse.hpp"
#endif

#ifdef CHARGE
struct Comparison {
    int count[7] = {};
};
Comparison compare(const Seed &seed, bool check) {
    Comparison out;
    Path path, keys;
    if (!range(path, seed))
        return out;
    auto original = solve(path, 16);
    out.count[0] = original.count[0];
    out.count[1] = original.count[1];
    if (!rounded_keys(path, keys))
        return out;
    out.count[2] = 1;
    auto plain = solve(keys, 16);
    Graph last;
    for (int i = 0; i < 2; ++i) {
        Test test(8 << i, keys);
        test.use_charge();
        if (check)
            test.charge.check(test.cells);
        test.go(last);
        last = std::move(test.result);
        out.count[3 + i] = plain.count[i];
        out.count[5 + i] = min(32, max(0, 4 * last.value - 1) / U);
    }
    out.count[6] = max(out.count[5], out.count[6]);
    return out;
}
#endif

int main(int argc, char **argv) {
    assert(argc == 2);
    int rows = std::atoi(argv[1]);
    assert(0 <= rows && rows <= 65536);
    assert(std::fread(norm, sizeof(double), 30 * grid + 1, stdin) == 30 * grid + 1);
    assert(std::fread(neglog, sizeof(double), 31 * grid + 1, stdin) == 31 * grid + 1);
#ifdef JOINT
    assert(std::fread(bridge::ex, sizeof(I), bridge::cutoff + 1, stdin) == bridge::cutoff + 1);
    bridge::build();
    if (!rows)
        bridge::examples();
#endif
    if (rows == 0) {
        checks();
#ifdef UPPER
        upper::checks();
#endif
        return 0;
    }
    Seed state(words), moves(4 * (rows - 1));
    for (auto a : {&state, &moves}) {
        assert(std::fread(a->data(), sizeof(uint32_t), a->size(), stdin) == a->size());
        for (auto x : *a)
            assert(x < prime);
    }
    assert(std::getchar() == EOF);
#ifdef RIGID
    vector<double> w(cells + 1);
    for (int i = 0; i < rows; ++i) {
        if (i)
            walk_step(state, &moves[4 * (i - 1)]);
        Path path;
        int err;
        int upper = gaussian_grid(path, state, w, err) ? rigid(w, err) : 32;
        std::cout << path.control << " " << upper << "\n";
    }
    return 0;
#endif
#ifdef UPPER
    vector<upper::Result> out(rows);
#elif defined(COARSE) || defined(CHARGE)
    vector<Comparison> out(rows);
#else
    vector<Row> out(rows);
#endif
    int next = 0;
#pragma omp parallel
    {
        Seed local;
        for (;;) {
            int i;
#pragma omp critical
            {
                i = next++;
                if (i < rows) {
                    if (i)
                        walk_step(state, &moves[4 * (i - 1)]);
                    local = state;
                    if (i % 256 == 0)
                        std::cerr << "Path " << i + 1 << " / " << rows << std::endl;
                }
            }
            if (i >= rows)
                break;
#ifdef UPPER
            out[i] = upper::bound(local);
#elif defined(COARSE)
            out[i] = coarse(local, i == 0);
#elif defined(CHARGE)
            out[i] = compare(local, i == 0);
#else
            out[i] = credit(local);
#endif
        }
    }
    for (auto &r : out) {
#ifdef UPPER
        std::cout << r.value << " " << r.local;
#elif defined(COARSE) || defined(CHARGE)
        for (int x : r.count)
            std::cout << x << " ";
#else
        std::cout << r.completed;
#ifdef JOINT
        std::cout << " " << r.control << " " << r.value;
#endif
        for (int c : r.count)
            std::cout << " " << c;
#endif
        std::cout << "\n";
    }
}
