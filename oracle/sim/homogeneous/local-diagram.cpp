// Exact mean of Q23 for variance-matched binary walks on the cut lattice.
// g++ -O2 -std=c++17 local-diagram.cpp -o local-diagram
// ./local-diagram [--small]   (--small skips the 48-step walk)
// No error bound for Brownian motion is implied by these finite means.
#ifdef NDEBUG
#error Checks must stay enabled.
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <set>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

using I = std::int64_t;
using std::max;
using std::min;
using std::vector;

constexpr I common(int n) {
    I z = 1;
    for (int i = 2; i <= n; i++)
        z = std::lcm(z, I(i));
    return z;
}

// id -1 means no feasible list, 0 a constant. Nonnegative ids
// represent functions normalised to have minimum zero on finite leaves.
struct Value {
    int id = -1;
    I off = 0;
    Value plus(I t) const { return id < 0 ? Value{} : Value{id, off + t}; }
};

// A node tests sign v. x and y are child ids. d records the
// difference of child minima, or zero with one child infeasible.
struct Key {
    int v, x, y;
    I d;
    bool operator==(Key r) const { return v == r.v && x == r.x && y == r.y && d == r.d; }
};
struct Hash {
    size_t operator()(Key k) const {
        std::uint64_t u = k.v;
        return ((u * 1000003 + k.x) * 1000033 + k.y) * 1000037 + std::uint64_t(k.d);
    }
};
struct Diagram {
    vector<Key> nodes = {{0, 0, 0, 0}};
    std::unordered_map<Key, int, Hash> intern;
    std::unordered_map<Key, Value, Hash> memo;
    Value node(int v, Value l, Value r) {
        if (l.id == r.id && l.off == r.off)
            return l;
        I b = l.id < 0 ? r.off : r.id < 0 ? l.off : min(l.off, r.off);
        Key k{v, l.id, r.id, (l.id < 0 || r.id < 0) ? 0 : r.off - l.off};
        auto [p, fresh] = intern.emplace(k, int(nodes.size()));
        if (fresh) {
            assert(nodes.size() < (1u << 30));
            nodes.push_back(k);
        }
        return {p->second, b};
    }
    Value child(Value a, int v, bool bit) const {
        Key k = nodes[a.id];
        if (k.v < v)
            return a;
        assert(k.v == v);
        int id = bit ? k.y : k.x;
        return id < 0 ? Value{} : Value{id, a.off + max<I>(0, bit ? k.d : -k.d)};
    }
    // top variable is the last sign in the interval. A constant
    // offset can be kept outside either addition or minimum.
    Value apply(Value a, Value b, bool add) {
        if (a.id < 0 || b.id < 0)
            return add ? Value{} : (a.id < 0 ? b : a);
        if (a.id > b.id)
            std::swap(a, b);
        if (add && !a.id)
            return b.plus(a.off);
        if (!add && a.id == b.id)
            return {a.id, min(a.off, b.off)};
        if (!add && !a.id && a.off <= b.off)
            return a;
        I base = add ? a.off + b.off : min(a.off, b.off);
        if (add)
            a.off = b.off = 0;
        else {
            a.off -= base;
            b.off -= base;
        }
        Key k{int(add), a.id, b.id, b.off - a.off};
        auto it = memo.find(k);
        if (it != memo.end())
            return it->second.plus(base);
        int v = max(nodes[a.id].v, nodes[b.id].v);
        Value l = apply(child(a, v, false), child(b, v, false), add);
        Value r = apply(child(a, v, true), child(b, v, true), add);
        Value f = node(v, l, r);
        memo.emplace(k, f);
        return f.plus(base);
    }
    Value build(int start, vector<Value> &row) {
        int n = int(row.size());
        for (int t = 1; n > 1; t++, n /= 2)
            for (int i = 0; i < n / 2; i++)
                row[i] = node(start + t, row[2 * i], row[2 * i + 1]);
        return row[0];
    }
    // Different reachable ids after t signs are the equivalence
    // classes of remaining functions modulo additive constants.
    int width(Value root, int n) const {
        std::set<int> st{root.id};
        int peak = 1;
        std::printf("width,1");
        for (int t = n; t >= 1; t--) {
            std::set<int> next;
            for (int id : st)
                for (bool bit : {false, true}) {
                    int v = child({id, 0}, t, bit).id;
                    assert(v >= 0);
                    next.insert(v);
                }
            st.swap(next);
            std::printf(",%zu", st.size());
            peak = max(peak, int(st.size()));
        }
        std::puts("");
        return peak;
    }
    // Sum over all sign words, accounting for variables skipped
    // by the diagram. Every word in the layer has the same weight.
    __int128 integrate(int id, vector<__int128> &known) const {
        if (id == 0)
            return 0;
        assert(id > 0);
        if (known[id] >= 0)
            return known[id];
        Key k = nodes[id];
        __int128 ret = 0;
        for (bool bit : {false, true}) {
            Value w = child({id, 0}, k.v, bit);
            assert(w.id >= 0);
            ret +=
                (integrate(w.id, known) << (k.v - 1 - nodes[w.id].v)) + (__int128(w.off) << (k.v - 1));
        }
        return known[id] = ret;
    }
    // Unnormalised sum over the remaining t unknown signs.
    __int128 residual(int id, int t, vector<__int128> &known) const {
        assert(id >= 0 && nodes[id].v <= t);
        return integrate(id, known) << (t - nodes[id].v);
    }
    // Given the exact graph, drop nonconstant continuations except
    // the K most valuable at a layer. Every offset earned up to
    // that point counts even on a prefix about to be discarded.
    std::pair<__int128, I> retain(Value root, int n, int k, bool every, vector<__int128> &known) const {
        std::unordered_map<int, I> current{{root.id, 1}}, next;
        I finished = 0;
        __int128 paid = __int128(root.off) << n;
        for (int t = n; t >= 1; t--) {
            next.clear();
            for (auto [id, count] : current)
                for (bool bit : {false, true}) {
                    Value x = child({id, 0}, t, bit);
                    assert(x.id >= 0);
                    paid += (__int128(count) * x.off) << (t - 1);
                    // A zero remainder has already been scored in full.
                    if (x.id == 0)
                        finished += count << (t - 1);
                    else
                        next[x.id] += count;
                }
            if (t > 1 && (every || t - 1 == n / 2) && int(next.size()) > k) {
                using Job = std::pair<__int128, std::pair<I, int>>;
                vector<Job> jobs;
                for (auto [id, count] : next)
                    jobs.push_back({count * residual(id, t - 1, known), {count, id}});
                std::sort(jobs.rbegin(), jobs.rend());
                next.clear();
                for (int i = 0; i < k; i++)
                    next.insert({jobs[i].second.second, jobs[i].second.first});
            }
            current.swap(next);
            if (!every && t - 1 == n / 2) {
                I mass = 0;
                for (auto [id, count] : current) {
                    paid += count * residual(id, t - 1, known);
                    mass += count;
                }
                return {paid, finished + (mass << (t - 1))};
            }
        }
        return {paid, finished};
    }
    void report(Value root, int n, I denom, __int128 full) const {
        vector<__int128> known(nodes.size(), -1);
        std::puts("K,centre mean,centre mass,every mean,every mass");
        for (int k = 0; k <= 262144; k = (k ? 2 * k : 1)) {
            bool complete = true;
            std::printf("%d", k);
            for (bool every : {false, true}) {
                auto [paid, mass] = retain(root, n, k, every, known);
                assert(paid >= 0 && paid <= full && mass <= (I(1) << n));
                std::printf(",%.9Lf,%.9Lf", (long double)paid / (__int128(denom) << n),
                            (long double)mass / (I(1) << n));
                if (mass < (I(1) << n))
                    complete = false;
                else
                    assert(paid == full);
            }
            std::puts("");
            if (complete)
                break;
        }
    }

    __int128 total(Value root, int n) const {
        vector<__int128> known(nodes.size(), -1);
        return (integrate(root.id, known) << (n - nodes[root.id].v)) + (__int128(root.off) << n);
    }
};

// Exact scores a + b sqrt(rad) after a common scaling. For the
// stated meshes, rad is never square (the exponent of 19 is odd).
template <int m> struct Dual {
    I a, b;
    static constexpr I rad = 6859LL * 1000 * m * m * m;
    Dual(I a = 0, I b = 0) : a(a), b(b) {}
    Dual operator+(Dual x) const { return {a + x.a, b + x.b}; }
    bool operator==(Dual x) const { return a == x.a && b == x.b; }
    bool operator<(Dual x) const {
        __int128 u = x.a - a, v = x.b - b;
        if (u >= 0 && v >= 0)
            return u || v;
        if (u <= 0 && v <= 0)
            return false;
        return v > 0 ? u * u < rad * v * v : u * u > rad * v * v;
    }

    bool operator>(Dual x) const { return x < *this; }
    bool operator<=(Dual x) const { return !(x < *this); }
};
template <int m> struct Grid {
    static_assert(1 <= m && m <= 4);
    static constexpr int n = 12 * m;
    static constexpr I L = common(2 * m), D = 361LL * 1200 * m * m * L * L * 2 * m;
    Diagram a;
    Value allowed[m + 1][m + 1][m + 1];
    Value costs[n + 1][m + 1];
    Value dp[n + 1][m + 1][m + 1];
    using Word = unsigned;
    using It = vector<Word>::const_iterator;
    // The sorted list contains the words that pass. Sign 1 is
    // the low bit, so splitting on the high bit uses the last sign.
    Value mask_tree(It first, It last, int depth) {
        if (first == last)
            return {};
        if (last - first == (1 << depth))
            return {0, 0};
        assert(depth > 0);
        Word split = ((*first >> depth) << depth) + (1u << (depth - 1));
        auto mid = std::lower_bound(first, last, split);
        Value l = mask_tree(first, mid, depth - 1);
        Value r = mask_tree(mid, last, depth - 1);
        return a.node(depth, l, r);
    }
    Value translate(Value x, int n) {
        if (x.id <= 0 || !n)
            return x;
        Key k{2, x.id, n, 0};
        auto it = a.memo.find(k);
        if (it != a.memo.end())
            return it->second;
        Key t = a.nodes[x.id];
        assert(x.off == 0 && t.d == 0);
        Value l = translate({t.x, 0}, n);
        Value r = translate({t.y, 0}, n);
        Value z = a.node(t.v + n, l, r);
        a.memo.emplace(k, z);
        return z;
    }
    // Both pairs must beat all alternative two-bin splits on their
    // own intervals. Check the full triple against two and three bins.
    // Keep every tie. The local score subtracts an affine function
    // of time, harmless for alternatives with the same outer cuts.
    void masks() {
        vector<unsigned char> pair[m + 1][m + 1];
        vector<Word> words[m + 1][m + 1][m + 1];
        for (int l = 2 * m; l <= 6 * m; l++) {
            std::vector<std::array<int, 3>> choices;
            for (int g = m; g <= 2 * m; g++) {
                if (l - g >= m && l - g <= 2 * m)
                    pair[g - m][l - g - m].resize(1 << l);
                for (int h = m; h <= 2 * m; h++)
                    if (l - g - h >= m && l - g - h <= 2 * m)
                        choices.push_back({g, h, l - g - h});
            }
            for (Word word = 0; word < (1u << l); word++) {
                I y[6 * m + 1] = {};
                int w = 0;
                for (int t = 1; t <= l; t++) {
                    w += (word >> (t - 1)) & 1 ? 1 : -1;
                    y[t] = w;
                }
                auto s = [&](int i, int j) {
                    constexpr I M = common(6 * m);
                    I z = y[j] - y[i], g = j - i, p = i + j - l;
                    return Dual<m>(6859 * M * g * p * p + 4000LL * m * m * m * z * z * (M / g),
                                   4 * M * p * z);
                };
                Dual<m> best = -1;
                if (l <= 4 * m) {
                    for (int i = m; i <= l - m; i++)
                        best = max(best, s(0, i) + s(i, l));
                    for (int g = max(m, l - 2 * m); g <= min(l - m, 2 * m); g++)
                        pair[g - m][l - g - m][word] = (s(0, g) + s(g, l) == best);
                }
                Dual<m> local = -1;
                for (auto [g, h, r] : choices)
                    if (pair[g - m][h - m][word % (1u << (g + h))] && pair[h - m][r - m][word >> g])
                        local = max(local, s(0, g) + s(g, g + h) + s(g + h, l));
                if (local < 0 || best > local)
                    continue;
                if (best < 0)
                    for (int i = m; i <= l - m; i++)
                        best = max(best, s(0, i) + s(i, l));
                for (int i = m; i <= l - 2 * m && best <= local; i++)
                    for (int j = i + m; j <= l - m; j++) {
                        best = max(best, s(0, i) + s(i, j) + s(j, l));
                        if (best > local)
                            break;
                    }
                if (best > local)
                    continue;
                assert(best == local);
                for (auto [g, h, r] : choices)
                    if (s(0, g) + s(g, g + h) + s(g + h, l) == best)
                        words[g - m][h - m][r - m].push_back(word);
            }
            for (auto [g, h, r] : choices) {
                auto &v = words[g - m][h - m][r - m];
                allowed[g - m][h - m][r - m] = mask_tree(v.begin(), v.end(), l);
                vector<Word>().swap(v);
            }
        }
    }
    Value mask(int start, int g, int h, int r) { return translate(allowed[g - m][h - m][r - m], start); }
    Value cost(int b, int g) {
        int len = max(0, min(b, 7 * m) - max(b - g, 5 * m));
        if (!len)
            return {0, 0};
        vector<Value> entries(1 << g);
        for (int i = 0; i < 1 << g; i++) {
            I z = 2 * __builtin_popcount(i) - g;
            entries[i] = {
                0, len * (361 * 361 * g * g * L * L + 228000LL * m * m * m * z * z * (L / g) * (L / g))};
        }
        return a.build(b - g, entries);
    }
    // dp[b][r-m][h-m] ends with cuts j,k,b, gaps h,r. A start
    // at j in the left strip wins over any earlier history reaching
    // the same cuts. Stop at the first cut in the right strip.
    Value solve() {
        masks();
        Value result;
        for (int b = m; b <= n; b++) {
            for (int r = m; r <= min(b, 2 * m); r++)
                costs[b][r - m] = cost(b, r);
            for (int r = m; r <= 2 * m; r++)
                for (int h = m; h <= 2 * m; h++) {
                    int k = b - r, j = k - h;
                    if (j < 0 || k >= 10 * m)
                        continue;
                    Value v;
                    if (j <= 2 * m)
                        v = costs[k][h - m];
                    else
                        for (int g = m; g <= 2 * m; g++) {
                            int i = j - g;
                            Value old = dp[k][h - m][g - m];
                            if (i < 0 || old.id < 0)
                                continue;
                            Value part = a.apply(old, mask(i, g, h, r), true);
                            v = a.apply(v, part, false);
                        }
                    Value z = dp[b][r - m][h - m] = a.apply(v, costs[b][r - m], true);
                    if (b >= 10 * m)
                        result = a.apply(result, z, false);
                }
            if (a.memo.size() > 2000000)
                a.memo.clear();
        }
        return result;
    }
};
#ifndef DIAGRAM_LIBRARY
#include <cmath>
#include <random>
// Floating-point control independent of the exact sum. For a
// given sign word, enumerate cut lists using the raw chord scores.
using R = long double;

template <int m> R ref(const vector<int> &sign, R scale) {
    int n = 12 * m;
    R t = 1.9L / m, w[12 * m + 1] = {}, y[12 * m + 1] = {};
    for (int i = 1; i <= n; i++) {
        w[i] = w[i - 1] + scale * sign[i];
        y[i] = w[i] + i * i * t * t / 2;
    }
    auto score = [&](int i, int j) { return (y[i] - y[j]) * (y[i] - y[j]) / ((j - i) * t); };
    auto loss = [&](int i, int j) {
        R len = (j - i) * t, u = (w[j] - w[i]) / len;
        return max(0, min(j, 7 * m) - max(i, 5 * m)) * (len * len / 12 + u * u) / (2 * m);
    };
    int cuts[13] = {};
    R ans = 1e10L;
    auto go = [&](auto &self, int k, R cost) -> void {
        int j = cuts[k];
        if (cost > ans)
            return;
        if (k >= 3) {
            int a = cuts[k - 3], b = cuts[k - 2], c = cuts[k - 1];
            R old = score(a, b) + score(b, c) + score(c, j);
            for (int p = a + m; p <= j - m; p++) {
                if (score(a, p) + score(p, j) > old + 1e-12L)
                    return;
                for (int q = p + m; q <= j - m; q++)
                    if (score(a, p) + score(p, q) + score(q, j) > old + 1e-12L)
                        return;
            }
        }
        if (j >= 10 * m) {
            ans = cost;
            return;
        }
        for (int x = j + m; x <= j + 2 * m; x++) {
            cuts[k + 1] = x;
            self(self, k + 1, cost + loss(j, x));
        }
    };
    for (int i = 0; i <= 2 * m; i++) {
        cuts[0] = i;
        go(go, 0, 0.L);
    }
    return ans;
}
template <int m> void check(int rows) {
    Grid<m> g;
    auto root = g.solve();
    int n = 12 * m;
    auto sum = g.a.total(root, g.n), den = __int128(g.D) << g.n;
    int width = g.a.width(root, g.n);
    auto decimal = [](__int128 t) {
        std::string s;
        do {
            s.push_back(char('0' + t % 10));
            t /= 10;
        } while (t);
        std::reverse(s.begin(), s.end());
        return s;
    };
    std::printf("m=%d nodes=%zu sum=%s denominator=%s mean=%.12Lf peak=%d\n", m, g.a.nodes.size(),
                decimal(sum).c_str(), decimal(den).c_str(), (long double)sum / den, width);
    std::fflush(stdout);
    g.a.report(root, n, g.D, sum);
    R scale = std::sqrt(1.9L / m);
    std::mt19937_64 gen(19273);
    for (int i = 0; i < rows; i++) {
        auto bits = m == 1 ? i : gen();
        vector<int> s(n + 1);
        for (int j = 1; j <= n; j++)
            s[j] = (bits >> (j - 1) & 1) ? 1 : -1;
        Value r = root;
        for (int j = n; j >= 1; j--)
            r = g.a.child(r, j, s[j] > 0);
        R val = R(r.off) / g.D;
        R other = ref<m>(s, scale);
        if (fabsl(val - other) > 1e-10L) {
            printf("FAIL m%d i%d val=%.10Lf brute=%.10Lf\n", m, i, val, other);
            std::exit(1);
        }
    }
    printf("m%d %.10Lf %d direct controls passed\n", m, scale, rows);
}
int main(int argc, char **argv) {
    bool small = argc == 2 && std::string(argv[1]) == "--small";
    if (argc != 1 && !small)
        return 2;
    check<1>(4096);
    check<2>(5000);
    check<3>(5000);
    if (!small)
        check<4>(5000);
}
#endif
