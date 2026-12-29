// A movable dip with a choice of replies. See knot-noise.md.
// Time, height and score unit 1/K. Cost unit CS/K.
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
constexpr int K = 12800, big = 1000 * K, CS = 8, grid = 16, limit = 64;
static_assert(K % limit == 0 && K % (4 * CS) == 0 && limit == 4 * grid);
constexpr int L = 5;
constexpr int count_bands = 3 * grid;
using Labels = array<int, L>;
struct R {
    int l, h;
};
struct Item {
    int c, g;
};
I sq(I x) {
    return x * x;
}
struct Walls {
    Labels cap;
    array<R, count_bands> base;
    array<Labels, count_bands> floor;
    R range(int s, int t) const {
        assert(0 <= s && s < t && t <= 3 * K);
        R z = base[s * grid / K];
        for (int k = s * grid / K + 1; k * (K / grid) < t; k++) {
            z.l = min(z.l, base[k].l);
            z.h = max(z.h, base[k].h);
        }
        return z;
    }
};
// A lower bound on the cost in units of CS/K. The rate is
// minimised either at a width endpoint or by the AM-GM bound.
int cost(R M, R P, int a, int b, int weight) {
    int j = max({P.l - M.h, M.l - P.h, 0});
    I rate;
    if (7560LL * sq(a) >= 10000LL * K * j)
        rate = 5715 * (sq(a) - sq(K)) / (10000 * K) + K * sq(j) / sq(a);
    else if (7561LL * sq(b) <= 10000LL * K * j)
        rate = 5715 * (sq(b) - sq(K)) / (10000 * K) + K * sq(j) / sq(b);
    else
        rate = 15120LL * j / 10000 - 6859LL * K / 12000 - 1;
    return max(0, int(rate * weight / (K * CS)));
}
int trend(I x) {
    return (x < 0 ? 26190 * x / (10000 * K) - 1 : 26189 * x / (10000 * K));
}
template <size_t N> using Arms = array<vector<Item>, N>;

struct Table {
    int d, budget;
    R r;
    Walls &x, &y;
    map<array<int, 3>, Arms<1>> lhs;
    map<array<int, 3>, Arms<L>> rhs;
    Table(int d, int budget, R r, Walls &x, Walls &y) : d(d), budget(budget), r(r), x(x), y(y) {}
    // Short side: only G. Long side: G plus an optional
    // insertion at distance one, for each cap at that point.
    template <size_t N> Arms<N> &arm(map<array<int, 3>, Arms<N>> &cache, int s, R M) {
        auto [it, fresh] = cache.try_emplace(array<int, 3>{s, M.l, M.h});
        auto &result = it->second;
        if (!fresh)
            return result;
        int S = s + d;
        auto &walls = N == 1 ? x : y;
        int weight = clamp(K + (N == 1 ? r.l : -r.h) - S, 0, K);
        int q = weight ? 2 * d : K / 16;
        array<int, N> empty;
        empty.fill(big);
        vector<array<int, N>> best(budget + 1, empty);
        for (int a = K; a < 2 * K; a += d) {
            int b = a + d, u = s + a, U = S + b;
            R B = walls.range(u, U);
            for (int l = B.l; l < B.h; l += q) {
                R P{l, min(l + q, B.h)};
                int c = cost(M, P, a, b, weight);
                if (c > budget)
                    continue;
                // Fix the inner distance at S. Try the width endpoints
                // with the interpolation allowance applied below.
                int g = big;
                for (I w : {a, b}) {
                    I v = w + S;
                    int charge = 1715LL * S * w * v / (1000LL * K * K) + 1;
                    for (I p : {P.l, P.h}) {
                        // The minimum is at a height corner. Compare
                        // the two M endpoints before evaluating G.
                        I m = 26189 * w * w >= 10000LL * K * (M.l + M.h - 2 * p) ? M.l : M.h;
                        int h = (26189 * w * m - 26190 * S * p) / (10000 * K) + sq(p) / v -
                                sq(m - p) / w - charge - 2;
                        g = min(g, h);
                    }
                }
                g -= sq(P.h) * sq(d) / (4LL * u * u * u) + 1;
                // On the long side only, insert the additional cut
                // if the new bin can be split throughout this box.
                I val = u >= 2 * K ? 26189LL * (u - K) / 20000 + I(P.l) * K / U : 0;
                for (size_t i = 0; i < N; i++) {
                    I tilt = N == 1 ? 0 : max(I(0), val - walls.cap[i]);
                    int f = tilt ? g + sq(tilt) * U / (K * (U - K)) : g;
                    best[c][i] = min(best[c][i], f);
                }
            }
        }
        for (size_t i = 0; i < N; i++) {
            int g = big;
            for (int c = 0; c <= budget; c++)
                if (best[c][i] < g) {
                    g = best[c][i];
                    result[i].push_back({c, g});
                }
        }
        return result;
    }
    // Find the first cap index needing subdivision. A larger cap only lowers F.
    int unresolved(int s, int t, R M, R N, int end) {
        int p = max(K, s + t);
        int w = min(s, K + r.l) + min(t, K - r.h);
        int left = budget - cost(M, N, p, min(2 * K, s + t + 2 * d), w);
        if (left < 0)
            return end;
        const auto &a = arm(lhs, s, M)[0];
        if (a.empty() || a.front().c > left)
            return end;
        int base = 1714LL * min(I(s) * (p - s), I(t) * (p - t)) * p / (1000LL * K * K);
        int g = big;
        // For t >= 1 the cut at t stays and the last bin cancels.
        if (t >= K) {
            I h = N.l;
            for (I m : {M.l, M.h})
                for (I u : {t, t + d})
                    g = min(g, int(trend((u + s) * m + s * h) + sq(h) / u - sq(h - m) / (u + s) +
                                   base - 1));
            g -= sq(h) * sq(d) / (4LL * t * t * t) + 1;
            for (auto it = a.rbegin(); it != a.rend(); it++)
                if (it->c <= left)
                    return it->g + g <= 0 ? 0 : end;
            assert(false);
        }
        for (I m : {M.l, M.h})
            for (I h : {N.l, N.h})
                g = min(g, int(trend(p * (m + h)) - sq(h - m) / p + base - 1));
        // Use the same middle bin on both sides. The two
        // tables list all strict decreases in the lower gain.
        auto &bs = arm(rhs, t, N);
        for (int i = end - 1; i >= 0; i--) {
            auto &b = bs[i];
            int j = int(b.size()) - 1;
            bool pass = true;
            for (auto e : a) {
                while (j >= 0 && b[j].c + e.c > left)
                    j--;
                if (j < 0)
                    break;
                if (g + e.g + b[j].g <= 0) {
                    pass = false;
                    break;
                }
            }
            if (pass)
                return i + 1;
        }
        return 0;
    }
};
void visit(Table *u, int s, int t, int m, int n, int end) {
    int d = u->d;
    if (s > t || s + t + 2 * d <= K || s + t > 2 * K)
        return;
    int i = t * grid / K;
    auto &req = u->y.floor[i];
    R w = u->x.base[s * grid / K], z = u->y.base[i];
    R M{max(w.l, m), min(w.h, m + 2 * d)}, N{max(z.l, n), min(z.h, n + 2 * d)};
    // A height strictly above the existing floor is required.
    // The floors are nondecreasing in the cap index.
    while (end && req[end - 1] >= N.h)
        end--;
    if (!end || M.l > M.h || N.l > N.h)
        return;
    int k = u->unresolved(s, t, M, N, end);
    if (k >= end)
        return;
    // If subdivision ends without proving strict gain, remove
    // the entire height cell, on this side and time band only.
    if (d == K / limit) {
        for (int j = k; j < L; j++)
            req[j] = max(req[j], N.h);
        return;
    }
    for (int a : {s, s + d / 2})
        for (int b : {t, t + d / 2})
            for (int p : {m, m + d})
                for (int q : {n + d, n})
                    visit(u + 1, a, b, p, q, end);
}
void derive(int j, R r, Walls &x, Walls &y) {
    vector<Table> tables;
    int h = K / grid, q = 2 * h;
    for (int d = h; d >= K / limit; d /= 2)
        tables.emplace_back(d, j * K / (4 * CS), r, x, y);
    for (int s = 0; s < K; s += h)
        for (int t = max(s, K - h - s); s + t <= 2 * K && t < 2 * K; t += h) {
            R a = x.base[s * grid / K], b = y.base[t * grid / K];
            for (int m = a.l / q * q; m < a.h; m += q)
                for (int n = (b.h - 1) / q * q; n + q > b.l; n -= q)
                    visit(tables.data(), s, t, m, n, L);
        }
}
// Lower masses on a pair of half paths, in units of 2^(-46).
namespace mass {
using Big = __int128_t;
constexpr int bits = 46;
constexpr I S = I(1) << bits;
constexpr I pi_lo = 3141592, pi_hi = 3141593;
constexpr int step = K / 64;
I up(Big a, Big b) {
    assert(a >= 0 && b > 0);
    return (a + b - 1) / b;
}
I root(Big x) {
    assert(x >= 0 && x <= Big(S) * S);
    I y = S, z = 0;
    while (y) {
        if (Big(z + y) * (z + y) <= x)
            z += y;
        y >>= 1;
    }
    return z;
}
I mul(I x, I y) {
    return Big(x) * y >> bits;
}
// Lower and upper exponential bounds by repeated squaring.
I decay(I num, I den, bool upper) {
    assert(0 <= num && num <= den * (1LL << 22));
    I a = upper ? up(Big(S) * (den << 22), (den << 22) + num) : S - up(Big(S) * num, den << 22);
    for (int j = 0; j < 22; j++)
        a = (Big(a) * a + (upper ? S - 1 : 0)) >> bits;
    return a;
}
I normal(I tau, bool upper) {
    I pi = upper ? pi_lo : pi_hi;
    return root(Big(S) * S * 1000000 / (2 * pi * tau)) + (upper ? 1 : 0);
}
I entrance(int t, int width, R cell) {
    I tau = I(K) * t;
    assert(sq(width) >= tau);
    I z = normal(tau, false);
    auto f = [&](I y) { return y * mul(z, decay(y * y, 2 * tau, false)); };
    I u = 2 * width - cell.h;
    I loss = u * up(Big(normal(tau, true)) * decay(sq(u), 2 * tau, true), S);
    return Big(2 * (cell.h - cell.l)) * max(I(0), min(f(cell.l), f(cell.h)) - loss) / t;
}
// Uniform cells of width step with boundary cells discarded.
using Row = vector<I>;
using Matrix = vector<Row>;
using Cells = vector<R>;
Cells cells(int lo, int hi) {
    Cells v;
    for (int a = lo + ((step - lo % step) % step); a + step <= hi; a += step)
        v.push_back({a, a + step});
    return v;
}
// For one wall, upper bridge hitting odds and lower geometric
// mean survival over two uniform cells. A boundary cell has weight zero.
struct Half {
    I odds, mean;
};
struct Bridge {
    int n;
    vector<Half> table;
    Row free;
    Bridge(int dt) : n(6 * K / step + 1), table(n * n), free(n) {
        I tau = I(K) * dt;
        assert(tau >= sq(step));
        I density = normal(4 * tau, false);
        for (int i = 0; i < n; i++) {
            I f = mul(density, decay(sq(I(i) * step), 2 * tau, false));
            free[i] = Big(2 * step) * f * (24 * tau - 2 * sq(step)) / (24 * tau);
        }
        for (I i = 1; i < n; i++)
            for (I j = 1; j <= i; j++) {
                I a = step * i, b = step * j;
                I hit = decay(2 * a * b, tau, true);
                assert(hit < S && hit <= (S - hit) * 10000);
                I odds = up(Big(S) * hit, S - hit);
                assert(odds <= S * 10000);
                I m = S - decay((2 * a + step) * (2 * b + step), 2 * tau, true);
                m = Big(m) * (24 * i * (i + 1) - 1) / (24 * i * (i + 1));
                m = Big(m) * (24 * j * (j + 1) - 1) / (24 * j * (j + 1));
                table[i * n + j] = table[j * n + i] = {odds, m};
            }
    }
};
map<int, Bridge> cache;
Matrix kernel(const Cells &x, const Cells &y, int dt, R band) {
    auto &q = cache.try_emplace(dt, dt).first->second;
    int n = q.n;
    assert(band.l % step == 0 && band.h % step == 0);
    Matrix out(y.size(), Row(x.size()));
    for (int j = 0; j < int(y.size()); j++)
        for (int i = 0; i < int(x.size()); i++) {
            I f = q.free[abs(x[i].l - y[j].l) / step];
            if (!f)
                continue;
            auto a = q.table[(y[j].l - band.l) / step * n + (x[i].l - band.l) / step];
            auto b = q.table[(band.h - y[j].h) / step * n + (band.h - x[i].h) / step];
            if (!a.mean || !b.mean)
                continue;
            // Join the two one-wall bounds by subtracting the product
            // of the upper hitting odds from one.
            Big lost = (Big(a.odds) * b.odds + S - 1) >> bits;
            if (lost >= S)
                continue;
            out[j][i] = mul(f, mul(mul(a.mean, b.mean), S - I(lost)));
        }
    return out;
}
// Trim zero weights on both ends of a vector.
R support(const Row &x) {
    int a = 0, b = int(x.size());
    while (a < b && !x[a])
        a++;
    while (a < b && !x[b - 1])
        b--;
    return {a, b};
}
Matrix move(const Matrix &rows, const Matrix &k) {
    Matrix z(rows.size(), Row(k.size()));
    vector<R> sides;
    for (const auto &col : k)
        sides.push_back(support(col));
    for (int i = 0; i < int(rows.size()); i++) {
        auto &row = rows[i];
        R h = support(row);
        for (int j = 0; j < int(k.size()); j++) {
            auto &col = k[j];
            assert(row.size() == col.size());
            int a = max(h.l, sides[j].l), b = min(h.h, sides[j].h);
            const I *x = row.data(), *y = col.data();
            Big val = 0;
            for (int m = a; m < b; m++)
                val += Big(x[m]) * y[m];
            assert(val <= Big(8) * S * S);
            z[i][j] = val >> bits;
        }
    }
    return z;
}
struct Edge {
    I gap, w, prefix;
    int upper;
};
struct RowData {
    R x;
    vector<Edge> y;
};
I gap(R a, R b) {
    return sq(max(a.h - b.l, b.h - a.l));
}
using Side = vector<RowData>;
Side paths(Walls walls, int cap13 = 0) {
    for (int i = 0; i < count_bands; i++) {
        walls.base[i].h = walls.base[i].h / step * step;
        for (int &f : walls.floor[i])
            f = (f + step - 1) / step * step;
    }
    int n = 6 * K / step;
    // Different labels use disjoint height intervals at distance one.
    // Put them back together on the common grid at 1/2 and 3/2.
    Matrix acc(n, Row(n));
    for (int label = 0; label < L; label++) {
        vector<int> t;
        vector<R> v;
        vector<Cells> c;
        bool ok = true;
        for (int i = 0; i < count_bands; i++) {
            R z{walls.floor[i][label], walls.base[i].h};
            if (z.l >= z.h) {
                ok = false;
                break;
            }
            if (i == 0 || i == 8 || (cap13 && i == 13) || i == 16 || i == 24 ||
                v.back().l != z.l || v.back().h != z.h) {
                t.push_back(i * K / grid);
                v.push_back(z);
            }
        }
        if (!ok)
            continue;
        t.push_back(3 * K);
        v.push_back({0, 6 * K});
        c.emplace_back();
        for (int i = 1; i < int(t.size()); i++) {
            int lo = max(v[i - 1].l, v[i].l), hi = min(v[i - 1].h, v[i].h);
            if (cap13 && t[i] == 13 * K / grid)
                hi = min(hi, cap13 / step * step);
            if (t[i] == K) {
                lo = max(lo, label ? walls.cap[label - 1] : 0);
                hi = min(hi, walls.cap[label]);
            }
            c.push_back(cells(lo, hi));
            if (c.back().empty()) {
                ok = false;
                break;
            }
        }
        if (!ok)
            continue;
        int i = 1;
        assert(v[0].l == 0 && t[i] <= K / 2);
        Matrix before(1);
        for (R a : c[i])
            before.front().push_back(entrance(t[i], v[0].h, a));
        while (t[i] < K / 2) {
            before = move(before, kernel(c[i], c[i + 1], t[i + 1] - t[i], v[i]));
            i++;
        }
        assert(t[i] == K / 2);
        auto &x = c[i];
        Matrix f(x.size(), Row(x.size()));
        for (int j = 0; j < int(x.size()); j++)
            f[j][j] = before.front()[j];
        while (t[i] < 3 * K / 2) {
            f = move(f, kernel(c[i], c[i + 1], t[i + 1] - t[i], v[i]));
            i++;
        }
        assert(t[i] == 3 * K / 2);
        auto &y = c[i];
        int h = int(t.size()) - 1;
        Matrix after(1, Row(c[h].size(), S));
        while (h > i) {
            // Same cell widths at both ends, so the reverse kernel is the transpose.
            after = move(after, kernel(c[h], c[h - 1], t[h] - t[h - 1], v[h - 1]));
            h--;
        }
        for (int j = 0; j < int(x.size()); j++)
            for (int k = 0; k < int(y.size()); k++)
                acc[x[j].l / step][y[k].l / step] += mul(f[j][k], after.front()[k]);
    }
    // For each inner height, sort the outer heights by the
    // worst possible lattice increment and retain prefix sums.
    Side side;
    for (int i = 0; i < n; i++) {
        RowData e{{i * step, (i + 1) * step}, {}};
        for (int k = 0; k < n; k++)
            if (acc[i][k])
                e.y.push_back({gap(e.x, {k * step, (k + 1) * step}), acc[i][k], 0, (k + 1) * step});
        if (e.y.empty())
            continue;
        sort(e.y.begin(), e.y.end(), [](const Edge &a, const Edge &b) { return a.gap < b.gap; });
        I total = 0;
        for (auto &p : e.y) {
            total += p.w;
            p.prefix = total;
        }
        assert(total <= 8 * S);
        side.push_back(e);
    }
    return side;
}
// With a and b the shift endpoints, include both orientations.
// The result is in units of 2^(-60) to retain very small intersections.
constexpr int joint_bits = 60;
I crossing(I limit_sq, int a, int b, const Side &left, const Side &right,
           bool complementary = false, int cut_left = 0, int cut_right = 0) {
    assert(!complementary || (!cut_left && !cut_right));
    Big value = 0;
    for (const auto &u : left)
        for (const auto &v : right) {
            I budget = (limit_sq - gap(u.x, v.x)) * K;
            if (budget < 0)
                continue;
            int k = int(v.y.size()) - 1;
            // For an earlier level retain a cell only if at least
            // one outer height is below its short-cut wall.
            I below = 0;
            if (cut_right)
                for (auto p : v.y)
                    if (p.upper <= cut_right)
                        below += p.w;
            for (auto e : u.y) {
                while (k >= 0 && max((K / 2 + a) * e.gap + (K / 2 - a) * v.y[k].gap,
                                     (K / 2 + b) * e.gap + (K / 2 - b) * v.y[k].gap) > budget) {
                    if (v.y[k].upper <= cut_right)
                        below -= v.y[k].w;
                    k--;
                }
                if (k < 0)
                    break;
                assert(0 <= below && below <= v.y[k].prefix);
                I available = (!cut_left && !cut_right) || e.upper <= cut_left
                                  ? v.y[k].prefix : below;
                value += Big(e.w) * available;
            }
        }
    if (complementary) {
        // Both quantities use exactly the same lower weights, so the
        // difference sums the cells omitted by the lattice comparison.
        auto sum = [](const Side &side) {
            I total = 0;
            for (const auto &row : side)
                total += row.y.back().prefix;
            return total;
        };
        value = Big(sum(left)) * sum(right) - value;
    }
    assert(value >= 0 && value <= Big(S) * S);
    return (value * (b - a) / K) >> (2 * bits - joint_bits);
}

// Compare the sorted sums with direct enumeration. The outer
// heights can be out of order when the squared gaps increase.
void check_crossing() {
    Side side;
    for (int h : {32, 56, 88}) {
        RowData row{{h * step, (h + 1) * step}, {}};
        for (int i : {20, 31, 63, 70, 95, 98, 115, 127}) {
            R y{i * step, (i + 1) * step};
            row.y.push_back({gap(row.x, y), (i + h) * (S / 8192), 0, y.h});
        }
        sort(row.y.begin(), row.y.end(), [](auto x, auto y) { return x.gap < y.gap; });
        I sum = 0;
        for (auto &e : row.y)
            e.prefix = sum += e.w;
        side.push_back(row);
    }
    for (int i = 0; i < 5; i++)
        for (int j = 1; j <= 4; j++)
            for (int l : {0, 64, 112})
                for (int r : {0, 72, 96}) {
                    I limit = j * sq(K) / 4;
                    Big sum = 0;
                    for (auto &u : side)
                        for (auto &v : side)
                            for (auto x : u.y)
                                for (auto y : v.y) {
                                    if ((l || r) && x.upper > l * step && y.upper > r * step)
                                        continue;
                                    I p = 10 * gap(u.x, v.x) + 5 * (x.gap + y.gap);
                                    I d = x.gap - y.gap;
                                    if (p + i * d <= 10 * limit && p + (i + 1) * d <= 10 * limit)
                                        sum += Big(x.w) * y.w;
                                }
                    I direct = (sum / 10) >> (2 * bits - joint_bits);
                    assert(crossing(limit, i * K / 10, (i + 1) * K / 10,
                                    side, side, false, l * step, r * step) == direct);
                }
}
} // namespace mass

// Starting walls at multiples of 1/16. All changes made by
// the score calculation raise a lower wall.
Walls walls(int j, int panel) {
    Walls w{};
    int h = j - 8;
    auto unit = [](int thousandths) {
        assert(thousandths % 5 == 0);
        return thousandths * K / 1000;
    };
    int offset = panel >= 3 ? 50 : 0;
    for (int i = 0; i < count_bands; i++) {
        int lo = 0, hi = 4000;
        if (i >= 4)
            lo = 420 + 20 * h + offset;
        if (i >= 6)
            lo = 640 + 30 * h + offset;
        if (i >= 7)
            lo = 725 + 40 * h + offset;
        if (i >= 8)
            lo = 1000 + 40 * h;
        if (i >= 10)
            lo = 1150 + 50 * h;
        if (i >= 12)
            lo = 1350 + 50 * h;
        if (i >= 14)
            lo = 1450 + 50 * h;
        if (i >= 16)
            hi = 4325 + 50 * h;
        if (i >= 24)
            hi = 4125 + 50 * h;
        if (i >= 28)
            hi = 4075 + 50 * h;
        if (i >= 32)
            hi = 4150 + 50 * h;
        if (i >= 36)
            hi = 4400 + 50 * h;
        if (i >= 40)
            hi = 4600 + 50 * h;
        int floor = unit(lo);
        if (i >= 16) {
            // At the midpoint l (capped at two) start near the
            // increment needed to spend half the budget in width l.
            int k = min(64, 2 * i + 1);
            I v = max(I(0), I(1500) * j * 1024 - 6859 * (sq(k) - 1024));
            int bound = mass::root(sq(K * k / 32) * v / (12000 * 1024));
            floor = max(0, bound + unit(325) - max(0, i - 32) * unit(200));
            if (j <= 10 && panel >= 3)
                floor = max(floor, unit(i < 28   ? 1250 + 85 * h
                                        : i < 32 ? 950 + 90 * h
                                                 : 400 + 75 * h));
            if (i >= 36)
                floor = 0;
        }
        assert(0 <= floor && floor < unit(hi) && unit(hi) <= 6 * K);
        w.base[i] = {floor, unit(hi)};
        w.floor[i].fill(floor);
    }
    int k = 0;
    for (int j0 : {2575, 2800, 3025, 3300, 3675}) {
        int c = unit(j0 + 50 * h);
        w.cap[k++] = (c + mass::step / 2) / mass::step * mass::step;
    }
    assert(is_sorted(w.cap.begin(), w.cap.end()) && w.cap.back() < 6 * K);
    return w;
}

// A separate addition when the score-free paths have an increment
// of magnitude at least sqrt(j/2) between -1 and 1.
I supplement(int j, int panel, Walls x, Walls y) {
    int a = panel * K / 10, b = (panel + 1) * K / 10;
    constexpr int starts[] = {100, 96, 94, 90, 94};
    int lo = mass::step * (j + starts[panel]);
    int hi = lo + mass::root(j * sq(K) / 2);
    auto restrict = [&](Walls &w, int start, int stop) {
        for (int i = 0; i < count_bands; i++)
            if ((i + 1) * (K / grid) > start && i * (K / grid) < stop) {
                w.base[i].h = min(w.base[i].h, hi);
                for (auto &l : w.floor[i])
                    l = max(l, lo);
            }
    };
    restrict(x, K + a, K + b);
    restrict(y, K - b, K - a);
    auto left = mass::paths(x), right = mass::paths(y);
    return mass::crossing(j * sq(K) / 4, a, b, left, right, true);
}

I calculate(int j, bool scores_only) {
    I total = 0, simultaneous = 0, extra = 0;
    I earlier[3]{}, block = 0;
    int panels = j <= 16 ? 5 : 2;
    for (int i = 0; i < panels; i++) {
        int a = i * K / 10, b = (i + 1) * K / 10;
        Walls x = walls(j, i), y = x;
        derive(j, {a, b}, x, y);
        derive(j, {-b, -a}, y, x);
        for (const auto *side : {&x, &y})
            for (int k = 0; k < count_bands; k++)
                assert(is_sorted(side->floor[k].begin(), side->floor[k].end()));
        if (scores_only) {
            assert(j == 8);
            for (const auto *side : {&x, &y})
                for (int k = 0; k < count_bands; k++)
                    assert(side->floor[k].back() < side->base[k].h);
            continue;
        }
        auto left = mass::paths(x), right = mass::paths(y);
        total += mass::crossing(j * sq(K) / 4, a, b, left, right);
        if (j == 4) {
            // Left and right are at distances 1.5-r and 1.5+r
            // from the origin for the positive shift r.
            constexpr int l[] = {105, 150, 175};
            const int h[] = {i == 0 ? 95 : i <= 2 ? 85 : 60, i <= 2 ? 150 : 120, 175};
            for (int t = 0; t < 3; t++)
                earlier[t] += mass::crossing((t + 1) * sq(K) / 4, a, b, left, right, false,
                                             i <= 2 ? K * l[t] / 100 : 0, K * h[t] / 100);
        }
        if (j == 8)
            block += mass::crossing(3 * sq(K) / 4, a, b, left, right);
        if (j <= 10)
            extra += supplement(j, i, x, y);
        if (j == 32) {
            static_assert(2048LL * K * K % 10000 == 0);
            simultaneous += mass::crossing(2048 * sq(K) / 10000, a, b, left, right);
        }
    }
    if (j == 4) {
        for (int t = 0; t < 3; t++) {
            I bound = mass::Big(earlier[t]) * 1000000000000LL >> mass::joint_bits;
            assert(0 <= bound && earlier[t] <= total);
            cout << "Crossings through four, level and trillionths: " << t + 1 << " " << bound << endl;
        }
    }
    if (j == 8 && !scores_only) {
        I bound = mass::Big(block) * 1000000000000LL >> mass::joint_bits;
        assert(0 < bound && block <= total);
        cout << "Crossings three through eight, trillionths: " << bound << endl;
    }
    if (j == 32) {
        I bound = (mass::Big(simultaneous) * 1000000000000000000LL) >> mass::joint_bits;
        assert(bound > 0 && simultaneous <= total);
        cout << "All 32 levels on one event, units of 1e-18: " << bound << endl;
    }
    if (j <= 10 && !scores_only) {
        I bound = mass::Big(extra) * 1000000000000LL >> mass::joint_bits;
        assert(bound > 0);
        cout << "Outside the lattice cells, level and trillionths: " << j << " " << bound << endl;
    }
    return mass::Big(total) * 1000000000000LL >> mass::joint_bits;
}

// Disjoint crossings outside every tilted inner wall. Retain one
// cap at time one and observe a second cap at 13/16 on both arms.
I outside(int j) {
    assert(1 <= j && j <= 13);
    I total = 0;
    int H = K * (j + 19) / 20;
    int cap = j == 1 ? 1150 : j < 4 ? 1500 : 1100 + 100 * j;
    int top = j <= 2 ? 1800 : j == 3 ? 1900 : 1700 + 100 * j;
    for (int i = j < 4 ? 2 : 0; i <= 2; i++) {
        int a = i * K / 10, b = min(K / 4, (i + 1) * K / 10);
        Walls x = walls(j, i);
        for (int t = 0; t < count_bands; t++) {
            auto &w = x.base[t];
            if (t >= 12 && t <= 16)
                w.l = H - K / 4;
            if (1 <= t && t < 12)
                w.l = max(w.l, (H * (t + 1) + 12) / 13);
            if (1 <= t && t <= 8)
                w.l = max(w.l, min(H * 85 / 100, (t + 1) * K / 9));
            if (t >= 16)
                w.h = max(w.l + K / 16, K * (top + max(0, t - 32) * 70) / 1000);
            assert(0 <= w.l && w.l < w.h && w.h <= 6 * K);
            if (1 <= t && t < 12)
                assert(13 * w.l >= H * (t + 1));
            x.floor[t].fill(w.l);
        }
        x.cap.fill(K * cap / 1000 / mass::step * mass::step);
        Walls y = x;
        derive(j, {a, b}, x, y);
        derive(j, {-b, -a}, y, x);
        auto left = mass::paths(x, H), right = mass::paths(y, H);
        I gain = mass::crossing(j * sq(K) / 4, a, b, left, right);
        assert(gain > 0);
        total += gain;
    }
    return (mass::Big(total) * 1000000000000000000LL) >> mass::joint_bits;
}

int main() {
    static_assert(26189 * 26189 < 685900000 && 685900000 < 26190 * 26190);
    static_assert(5715 * 12 < 68590 && 1714 * 4 < 6859 && 6859 < 1715 * 4);
    static_assert(7560LL * 7560 * 12 < 685900000 && 685900000 < 7561LL * 7561 * 12);
    mass::check_crossing();
    int a = 0, b = 0, scores = 0;
    cin >> a >> b >> scores;
    assert(cin && ((scores == 2 && a == 1 && b == 13) ||
                   (scores != 2 && 4 <= a && a <= b && b <= 32)));
    cin >> ws;
    assert(cin.eof());
    if (scores == 2) {
        for (int j = a; j <= b; j++) {
            I p = outside(j);
            assert(p > 0);
            cout << "Outside all tilted walls, level and units of 1e-18: " << j << " " << p << endl;
        }
        return 0;
    }
    assert(scores == 0 || (scores == 1 && a == 8 && b == 8));
    for (int j = a; j <= b; j++) {
        I q = calculate(j, scores);
        if (!scores) {
            assert(q > 0);
            cout << "Movable dip, level and trillionths: " << j << " " << q << endl;
        }
    }
    cout << "All score comparisons passed." << endl;
    return 0;
}
