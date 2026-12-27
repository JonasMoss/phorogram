// Coupled continuous lower score and 1024-cell mesh score in block units.
// See oracle/notes/cart-ancestry.md for the conditional path laws and bounds.
#define CART_COMPARE
#include "ancestry.cpp"
#include <cmath>
#include <algorithm>
#include <iomanip>
#include <cstdint>
#include <vector>
#include <array>
#include <cassert>
#include <limits>
#include <random>
#include <unordered_map>
using namespace std;
constexpr double A = 3.464101615137754587, K = 12;
struct Point {
    double x, w;
    bool real;
};
struct Bound {
    int m, n;
    mt19937_64 rng;
    normal_distribution<double> norm;
    double h;
    vector<double> grid;
    vector<Point> p;
    vector<int> off, pts;
    vector<vector<vector<int>>> hull;
    unordered_map<uint64_t, double> memo;
    double lo = 0, hi = 0;
    int miss = 0, edge = 0, cut = 0, neg = 0;
    bool fail = false;
    bool stable;
    int repaired = 0;
    double U() { return (double(rng() >> 12) + 0.5) * 0x1p-52; }
    double ig(double a, double b, double h) {
        double z = norm(rng), v = z * z * h / (2 * a * b);
        double r = 1 / (1 + v + sqrt(v * (v + 2)));
        return a / b * (U() * (1 + r) < 1 ? r : 1 / r);
    }
    int leg(Point *q, int sign, double x, double y, double d, double b, double cutoff = K) {
        int k = 0;
        double slope = 0;
        while (true) {
            if (!(d > 0 && b > 0) || k >= 50) {
                fail = true;
                q[k++] = {x + sign * d, y, false};
                return k;
            }
            double ratio = b / d, c = ratio * U();
            slope += c;
            if (slope > cutoff) {
                q[k++] = {x + sign * d, y + cutoff * d, false};
                return k;
            }
            double z = norm(rng);
            double t = d * z * z / (z * z + d * (ratio - c) * (ratio - c));
            x += sign * t;
            y += slope * t;
            q[k++] = {x, y, true};
            b = (ratio - c) * d;
            // The formula for T can round up to d. In the replay,
            // recover the remaining duration without subtraction.
            if (stable && t >= d) {
                double w = d * (ratio - c) * (ratio - c);
                d = d * w / (z * z + w);
                ++repaired;
            } else {
                d -= t;
            }
        }
    }
    void cell(int i) {
        double a = grid[i], b = grid[i + 1], v = a - b;
        double w = (a + b - sqrt(v * v - 2 * h * log(U()))) / 2;
        lo = min(w, lo);
        double l = a - w, r = b - w;
        if (!(l > 0 && r > 0)) {
            fail = true;
            return;
        }
        double u = U() * (l + r) < r ? ig(l, r, h) : 1 / ig(r, l, h);
        double t = h * u / (1 + u), x = i * h + t;
        Point buf[52];
        int left = leg(buf, -1, x, w, t, l);
        buf[left - 1].x = i * h;
        while (left--)
            add(buf[left], i);
        add({x, w, true}, i);
        double remaining = h - t;
        if (stable && remaining <= 0) {
            remaining = h / (1 + u);
            ++repaired;
        }
        int right = leg(buf, 1, x, w, remaining, r);
        buf[right - 1].x = (i + 1) * h;
        for (int j = 0; j < right; j++)
            add(buf[j], i);
    }
    void add(Point z, int i) {
        double d = z.x - h * i;
        z.w += A * d * (h - d);
        p.push_back(z);
    }
    Bound(int cells, int seed, bool replay)
        : m(cells), n(770 * m), rng(seed), h(1. / m), grid(n + 1), off(n + 1),
          stable(replay) {
        for (int i = 0; i < n; i++) {
            grid[i + 1] = grid[i] + sqrt(h) * norm(rng);
            hi = max(hi, grid[i + 1]);
        }
        p.reserve(4 * n);
        for (int i = 0; i < n; i++) {
            off[i] = p.size();
            cell(i);
        }
        off[n] = p.size();
    }
    // Test support against grid points and nearby observed vertices.
    bool contact(int i, int a) {
        double L = -K, H = K;
        auto test = [&](double d, double z) {
            if (d > 0) H = min(H, z / d + 1.82 * d);
            if (d < 0) L = max(L, z / d + 1.82 * d);
        };
        for (int k = 0; k < m; k++) {
            test((i - k) * h - p[a].x, grid[i - k] - p[a].w);
            test((i + k + 1) * h - p[a].x, grid[i + k + 1] - p[a].w);
            if (H < L - 1e-8) return false;
        }
        for (int k = off[i - m]; k < off[i + m + 1]; k++)
            if (k != a && p[k].real) {
                double d = p[k].x - p[a].x;
                if (abs(d) <= 1) test(d, p[k].w - p[a].w);
                if (H < L - 1e-8) return false;
            }
        return true;
    }
    void contacts() {
        for (int i = m; i < n - m; i++) {
            for (int a = off[i]; a < off[i + 1]; a++) {
                if (!p[a].real) continue;
                // grid witnesses at distances between 0.75 and 1 bound the slope.
                if (grid[i + m] - p[a].w > 9 || grid[i + 1 - m] - p[a].w > 9) fail = true;
                if (contact(i, a)) pts.push_back(a);
            }
        }
    }
    // For tiles meeting the window, merge the lower hulls of S on dyadic ranges.
    static constexpr int C = 16;
    void build() {
        for (int d = C; d <= 32 * m; d *= 2) {
            hull.emplace_back(n / d);
            for (int i = 193 * m / d; i < n / d && i * d < 577 * m; i++) {
                auto &v = hull.back()[i];
                auto push = [&](int j) {
                    while (!v.empty()) {
                        auto b = p[v.back()], c = p[j];
                        if (b.x == c.x) {
                            if (b.w <= c.w) return;
                            v.pop_back();
                            continue;
                        }
                        if (v.size() == 1) break;
                        auto a = p[v[v.size() - 2]];
                        double f =
                            (b.w - a.w) / (b.x - a.x) - (c.w - b.w) / (c.x - b.x) - A * (c.x - a.x);
                        if (f <= 1e-12) break;
                        v.pop_back();
                    }
                    v.push_back(j);
                };
                if (d == C) {
                    for (int j = off[i * d]; j < off[(i + 1) * d]; j++)
                        push(j);
                } else {
                    auto &prev = hull[hull.size() - 2];
                    for (int k : {2 * i, 2 * i + 1})
                        for (int j : prev[k])
                            push(j);
                }
            }
        }
    }
    // Refine a clipped cell at the search boundary. Each gap above
    // a face is a Bessel bridge with one or both end values zero.
    unordered_map<int, pair<int, int>> fine;
    void refine(int i, double x) {
        if (fine.count(i) || samples.count(i)) return;
        int start = p.size();
        for (int j = off[i] + 1; j < off[i + 1]; j++) {
            Point a = p[j - 1], b = p[j];
            if (!(a.x < x && x < b.x)) {
                p.push_back(a);
                p.push_back(b);
                continue;
            }
            double d = b.x - a.x, r = x - a.x, t = b.x - x;
            double l = a.real ? 0 : grid[i] - a.w, u = b.real ? 0 : grid[i + 1] - b.w;
            double sd = sqrt(r * t / d);
            double y1 = (t * l + r * u) / d + sd * norm(rng), y2 = sd * norm(rng),
                   y3 = sd * norm(rng);
            double y = hypot(y1, y2, y3);
            auto put = [&](Point q) {
                double s = q.x - a.x;
                q.w += a.w + (b.w - a.w) * s / d + A * s * (d - s);
                p.push_back(q);
            };
            // On each side of x, work in heights above the original line.
            auto piece = [&](double left, double right, double f, double g) {
                double len = right - left, base = 0, z = f ? right : left;
                if (f && g) {
                    double e = -.5 * len * log1p(U() * expm1(-2 * f * g / len));
                    base = (f + g - sqrt((f - g) * (f - g) + 4 * e)) / 2;
                    double a = f - base, b = g - base;
                    if (!(a > 0 && b > 0)) {
                        fail = true;
                        return;
                    }
                    double v = U() * (a + b) < b ? ig(a, b, len) : 1 / ig(b, a, len);
                    z = left + len * v / (1 + v);
                }
                Point tmp[52];
                if (f) {
                    int n = leg(tmp, -1, z, base, z - left, f - base, 40);
                    tmp[n - 1].x = left;
                    while (n--)
                        put(tmp[n]);
                }
                put({z, base, true});
                if (g) {
                    int n = leg(tmp, 1, z, base, right - z, g - base, 40);
                    tmp[n - 1].x = right;
                    for (int k = 0; k < n; k++)
                        put(tmp[k]);
                }
            };
            piece(a.x, x, l, y);
            piece(x, b.x, y, u);
        }
        fine[i] = {start, p.size()};
    }
    struct Query {
        const Bound &s;
        Point a, b;
        double slope, best = -1, obs = 0;
        int at = -1;
        Query(const Bound &ss, int i, int j)
            : s(ss), a(s.p[i]), b(s.p[j]), slope((b.w - a.w) / (b.x - a.x)) {}
        void offer(double x, double w, int id) {
            double l = x - a.x, r = b.x - x, g = l * r;
            double z = (l * slope - (w - a.w) + A * g) / sqrt(g);
            if (z > best) {
                best = z;
                at = id;
            }
            if (id >= 0 && s.p[id].real) obs = max(obs, abs(z));
        }
        void test(int id) {
            auto z = s.p[id];
            offer(z.x, z.w, id);
        }
        void partial(int i, double l, double r) {
            auto it = s.fine.find(i);
            int lo = it == s.fine.end() ? s.off[i] : it->second.first;
            int hi = it == s.fine.end() ? s.off[i + 1] : it->second.second;
            for (int j = lo; j < hi; j++) {
                auto z = s.p[j];
                if ((z.x > l || (z.x == l && j + 1 < hi && s.p[j + 1].x > l)) &&
                    (z.x < r || (z.x == r && j > lo && s.p[j - 1].x < r)))
                    test(j);
                if (j == lo) continue;
                auto e = s.p[j - 1];
                for (double x : {l, r})
                    if (e.x < x && x < z.x) {
                        double w =
                            e.w + (z.w - e.w) * (x - e.x) / (z.x - e.x) + A * (x - e.x) * (z.x - x);
                        offer(x, w, -1);
                    }
            }
        }
        void find() {
            double l = (3 * a.x + b.x) / 4, r = (a.x + 3 * b.x) / 4;
            int i = int(l * s.m), j = int(r * s.m);
            partial(i, l, r);
            partial(j, l, r);
            ++i;
            while (i < j && i % C) {
                for (int k = s.off[i]; k < s.off[i + 1]; k++)
                    test(k);
                i++;
            }
            while (i < j && j % C) {
                --j;
                for (int k = s.off[j]; k < s.off[j + 1]; k++)
                    test(k);
            }
            i /= C;
            j /= C;
            for (int d = 0; i < j; d++) {
                if (i % 2)
                    for (int k : s.hull[d][i++])
                        test(k);
                if (j % 2)
                    for (int k : s.hull[d][--j])
                        test(k);
                i /= 2;
                j /= 2;
            }
        }
#ifdef CART_BRIDGE_CHECK
        // Direct scan in extended precision, bypassing the dyadic hulls.
        // Check the envelope at both ends of every clipped segment.
        void check() const {
            long double top = 0, length = b.x - a.x;
            double left = (3 * a.x + b.x) / 4, right = (a.x + 3 * b.x) / 4;
            int first = int(left * s.m), last = int(right * s.m);
            for (int i = first; i <= last; ++i) {
                int lo = s.off[i], hi = s.off[i + 1];
                auto it = s.fine.find(i);
                if ((i == first || i == last) && it != s.fine.end()) {
                    lo = it->second.first;
                    hi = it->second.second;
                }
                for (int j = lo; j + 1 < hi; ++j) {
                    Point l = s.p[j], r = s.p[j + 1];
                    double start = max(l.x, left), end = min(r.x, right);
                    if (start >= end) continue;
                    for (long double x : {start, end}) {
                        long double f = (x - l.x) / (r.x - l.x);
                        long double w = (1 - f) * l.w + f * r.w + A * (x - l.x) * (r.x - x);
                        long double t = (x - a.x) / length;
                        long double u = (1 - t) * a.w + t * b.w - w;
                        long double g = length * sqrt(t * (1 - t));
                        top = max(top, u / g + A * g);
                    }
                }
            }
            assert(abs(top - max(0., best)) < 1e-7);
        }
#endif
    };
    // Additional negative witnesses, sampled once on a conditional
    // three-dimensional bridge. Never resample a previously refined cell.
    unordered_map<int, vector<Point>> samples;
    void witness(int i, Query &q) {
        if (fine.count(i)) return;
        auto &v = samples[i];
        if (v.empty())
            for (int j = off[i] + 1; j < off[i + 1]; j++) {
                Point a = p[j - 1], b = p[j];
                double d = b.x - a.x;
                double l = a.real ? 0 : grid[i] - a.w, u = b.real ? 0 : grid[i + 1] - b.w;
                double x = l, y = 0, z = 0;
                int n = 1 + int(64 * d * m);
                for (int k = 1; k < n; k++) {
                    double r = 1. / (n + 1 - k), s = d * k / n, sd = sqrt((1 - r) * d / n);
                    x += r * (u - x) + sd * norm(rng);
                    y += -r * y + sd * norm(rng);
                    z += -r * z + sd * norm(rng);
                    double w =
                        a.w + (b.w - a.w) * s / d + A * s * (d - s) + sqrt(x * x + y * y + z * z);
                    v.push_back({a.x + s, w, true});
                }
            }
        double len = q.b.x - q.a.x;
        for (auto z : v) {
            double d = z.x - q.a.x;
            if (d >= len / 4 && d <= .75 * len) {
                double g = d * (len - d);
                q.obs = max(q.obs, (z.w - q.a.w - d * q.slope - A * g) / sqrt(g));
            }
        }
    }
    double residual(int a, int b) {
        double l = p[b].x - p[a].x;
        if (l <= .125) return 0;
        uint64_t key = (uint64_t(a) << 32) | unsigned(b);
        auto it = memo.find(key);
        if (it != memo.end()) return it->second;
        Query q(*this, a, b);
        q.find();
        if (q.best >= q.obs && (q.at < 0 || !p[q.at].real)) {
            double left = (3 * q.a.x + q.b.x) / 4, right = (q.a.x + 3 * q.b.x) / 4;
            refine(int(left * m), left);
            refine(int(right * m), right);
            q.best = -1;
            q.obs = 0;
            q.at = -1;
            q.find();
        }
#ifdef CART_BRIDGE_CHECK
        // Always check searches involving refined edge cells. Thin the rest.
        if (memo.size() % 512 == 0 || fine.count(int(m * (3*q.a.x + q.b.x) / 4)) ||
            fine.count(int(m * (q.a.x + 3*q.b.x) / 4))) q.check();
#endif
        if (l < 4 && q.best <= 2.4) {
            int from = ceil(m * (p[a].x + l / 4)), to = floor(m * (p[b].x - l / 4));
            double threshold = max(0., q.best);
            for (int i = from; i <= to; i++) {
                double x = i * h - p[a].x, g = x * (l - x);
                double w = grid[i] - p[a].w - x * q.slope - A * g;
                q.obs = max(q.obs, w / sqrt(g));
                if (q.obs > q.best && q.obs >= .5 * l) break;
                if (w + .065 >= threshold * sqrt(g)) {
                    witness(i - 1, q);
                    witness(i, q);
                }
            }
        }
        double v = 4 * l * l * l;
        double pay = 1.5 * l * sqrt(l) + q.obs * sqrt(l);
        v = min(v, pay * pay);
        if (q.best >= q.obs) {
            if (q.at >= 0 && p[q.at].real) {
                cut++;
                int k = q.at;
                double d = p[k].x - p[a].x, g = d * (l - d);
                double u = d * q.slope - (p[k].w - p[a].w);
                double noise = u * u * l / g;
                if (noise < v) {
                    double left = residual(a, k);
                    v = min(v, noise + left + residual(k, b));
                }
            } else {
                if (q.at < 0)
                    edge++;
                else
                    miss++;
                double z = max(0., q.obs - A * l * .5);
                v = min(v, l * z * z);
            }
        } else
            neg++;
        memo.emplace(key, v);
        return v;
    }
    double score() {
        if (fail || hi - lo + 1 > 64 * 64 / 25.) return 0;
        contacts();
        if (fail) return 0;
        build();
        int N = pts.size();
        auto x = [&](int i) { return p[pts[i]].x; };
        vector<vector<double>> tab(N);
        auto solve = [&](auto &&self, int i, int j) -> double {
            double a = x(i), b = x(j), l = b - a;
            if (b <= 257 || a >= 513) return 0;
            auto &out = tab[j][i];
            if (out >= 0) return out;
            if (l <= 64) {
                double w = p[pts[j]].w - p[pts[i]].w;
                return out = min(8., (w * w / l + residual(pts[i], pts[j])) / l) *
                             (min(513., b) - max(257., a));
            }
            double mid = (a + b) / 2, rad = min(l / 4, sqrt(2 * (hi - lo + 1.)));
            int k = lower_bound(pts.begin(), pts.end(), mid - rad,
                                [&](int id, double t) { return p[id].x < t; }) -
                    pts.begin();
            Query q(*this, pts[i], pts[j]);
            int win = -1;
            for (; k < j && x(k) <= mid + rad; k++) {
                q.test(pts[k]);
                if (q.at == pts[k]) win = k;
            }
#ifdef CART_BRIDGE_CHECK
            // Check the radius restriction against the full contact list.
            if ((i + j) % 1024 == 0) {
                Query full(*this, pts[i], pts[j]);
                for (int h = i + 1; h < j; ++h)
                    if (abs(x(h) - mid) <= l / 4) full.test(pts[h]);
                assert(full.at == q.at);
            }
#endif
            if (win < 0) return out = INFINITY;
            return out = self(self, i, win) + self(self, win, j);
        };
        vector<double> dp(N, INFINITY);
        double best = 8 * 256;
        for (int j = 0; j < N; j++) {
            double b = x(j);
            if (b <= 257) {
                dp[j] = 0;
                continue;
            }
            tab[j].assign(j, -1);
            for (int i = j - 1; i >= 0 && b - x(i) <= 256; i--) {
                if (x(i) >= 513 || b - x(i) <= 64) continue;
                dp[j] = min(dp[j], dp[i] + solve(solve, i, j));
            }
            if (b >= 513) best = min(best, dp[j]);
        }
        return fail ? 0 : best / 256;
    }
    double mesh() {
        double L = 2 * cbrt(6.);
        Tree t{L / 1024, vector<double>(770 * 1024 + 1)};
        t.cutoffCells = 128;
        for (int j = 0; j <= 770 * 1024; j++)
            t.w[j] = sqrt(L) * grid[j * (m / 1024)];
        Window w(1024, 256, 64, 256, t);
#ifdef CART_BRIDGE_CHECK
        return w.confirm(true);
#else
        return w.confirm(false);
#endif
    }
};
int main(int argc, char **argv) {
    bool replay = argc == 4 && string(argv[1]) == "stable";
    if (!replay && argc != 3) return 1;
    int m = stoi(argv[1 + replay]), seed = stoi(argv[2 + replay]);
    if (m != 1024) return 1;
    Bound b(m, seed, replay);
    double val = b.score();
    assert(0 <= val && val <= 8);
    cerr << seed << " " << val << " p=" << b.p.size() << " pts=" << b.pts.size()
         << " sample=" << b.samples.size() << " fine=" << b.fine.size() << " memo=" << b.memo.size()
         << " cuts=" << b.cut << " neg=" << b.neg << " miss=" << b.miss << " edge=" << b.edge
         << " fail=" << b.fail << " repairs=" << b.repaired << endl;
    cout << seed << "," << setprecision(17) << val << "," << b.mesh() << endl;
}
