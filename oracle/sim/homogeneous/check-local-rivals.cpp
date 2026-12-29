// Early cut barriers and a split near zero. See knot-noise.md.
// Times and heights are in hundredths unless noted. Score checks for these
// walls are in check-local-groups.py. Requires C++17 with __int128.
#ifdef NDEBUG
#error "assertions required"
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using namespace std;

using I = int64_t;
using Big = __int128_t;
constexpr I S = 1000000000;
constexpr int H = 700, W = 500, A = 250;
struct Bounds { I lo, hi; };

I up(Big x, Big y) {
    assert(x >= 0 && y > 0);
    return I(x / y) + (x % y != 0);
}

I root(Big x) {
    // Floor of the square root. Floating point gives a first guess only.
    assert(x >= 0 && x <= Big(S) * S);
    I n = I(sqrt(double(x)));
    while (Big(n + 1) * (n + 1) <= x) ++n;
    while (Big(n) * n > x) --n;
    return n;
}

Bounds exponential(I x, I y) {
    constexpr I one = S * S, N = I(1) << 28;
    assert(x >= 0 && y > 0 && x < y * N);
    I l = one - up(Big(one) * x, y * N);
    I h = up(Big(one) * y * N, y * N + x);
    for (int k = 0; k < 28; k++) {
        l = I(Big(l) * l / one);
        h = up(Big(h) * h, one);
    }
    return {l, h};
}

// Geometric mean of a free density, or a density killed at a lower wall,
// times one height cell. Shift the indices before using the killed matrix.
using Vec = array<uint32_t, H>;
struct Kernel {
    vector<I> phi;
    vector<uint32_t> matrix;
    explicit Kernel(int t) : phi(4 * H + 1), matrix(H * H) {
        assert(0 < t && t <= 300);
        constexpr I pi = 3141592653590;
        I factor = root(Big(S) * S * 1000000000000LL / (Big(200) * pi * t));
        for (int i = 0; i <= 4 * H; i++)
            phi[i] = Big(factor) * exponential(i * i, 800 * t).lo / (S * S);
        auto correction = [](I i) { return i == 1 ? 735000000 : S - up(S, 6 * (i * i - 1)); };
        vector<I> survive(6400 * t);
        for (int k = 0; k < int(survive.size()); k++)
            survive[k] = S - up(exponential(k, 200 * t).hi, S);
        for (int i = 0; i < H; i++) {
            I x = 2 * i + 1, sum = 0;
            for (int j = 0; j < H; j++) {
                I y = 2 * j + 1;
                I stay = x * y < 6400 * t ? survive[x * y] : S - 1;
                I p = phi[abs(x - y)] * stay / S;
                p = p * correction(x) / S * correction(y) / S;
                matrix[i * H + j] = uint32_t(p);
                sum += p;
            }
            assert(sum <= S);
        }
        I cost = S - up(S, 1200 * t);
        for (I& z : phi) z = z * cost / S;
        for (auto& z : matrix) z = I(z) * cost / S;
    }

    Vec back(const Vec& v, int lower) const {
        assert(0 <= lower && lower < H);
        Vec b{};
        for (int i = lower; i < H; i++) {
            const auto* row = &matrix[(i - lower) * H];
            uint64_t value = 0;
            for (int j = lower; j < H; j++) value += uint64_t(row[j - lower]) * v[j];
            b[i] = value / S;
        }
        return b;
    }
};

const Kernel& kernel(int t) {
    static map<int, Kernel> bank;
    return bank.try_emplace(t, t).first->second;
}

struct Step { int end, wall; };
struct Level {
    bool move;
    int j, h, C;
    vector<Step> steps;
};
const Level levels[] = {
    {false, 1, 20, 6, {{145,105}, {160,95}, {180,85}, {200,50}, {300,10}}},
    {false, 2, 31, 13, {{182,125}, {200,95}, {220,70}, {245,35}, {300,15}}},
    {false, 3, 41, 23, {{221,145}, {250,95}, {300,45}}},
    {true, 1, 16, 4, {{145,115}, {160,105}, {180,95}, {200,60}, {300,20}}},
    {true, 2, 18, 5, {{182,150}, {200,120}, {220,95}, {245,60}, {300,40}}},
    {true, 3, 18, 5, {{221,175}, {250,125}, {300,75}}}
};

// Minimise .5715(a^2-1) + g^2/(a^2+s) over a>=c.
// Input g and output in millionths. c in hundredths, s in thousandths.
I rate(I c, I g, I s) {
    I p = 10 * s + c * c;
    if (5715 * p * p >= g * g)
        return 5715 * (c * c - 10000) / 100 + g * g / (100 * p);
    return 15119 * g / 10000 - (5715 * (1000 + s) + 9) / 10;
}

struct Barriers : Level {
    map<int, Vec> far;
    explicit Barriers(Level l) : Level(l) {
        assert(1 <= j && j <= 3 && h <= 41 && 2000000 * C >= 26190 * h * h);
        assert(steps.front().end > 100 + h && steps.back().end == 300);
        assert(75595LL * 75595 < 5715000000LL && 5715 * 12 < 68590);
    }

    // Lower bound over all steps which could contain the right outer end.
    // q is the lower overlap in hundredths. y is the height to subtract,
    // in millionths. k bounds the term added to the squared right width.
    I right(int q, I y, int k) const {
        int r = 100;
        I best = 1000000000;
        for (auto [end, height] : steps) {
            int c = max(100, r - 100 + q);
            best = min(best, rate(c, max(I(0), 10000 * height - y), k));
            r = end;
        }
        return best;
    }

    // d is the early upper wall plus the credited depth z. Work in
    // coordinates translated up by z for all distances beyond one.
    void short_cut(int d, vector<int>& wall) const {
        int R = steps.front().end;
        assert(R - h >= 200 ||
               6859LL * (100 - h) * ((R - h) * (R - h) - 10000) >= 3000000000LL * j);
        for (int s = 0; s < 10 * h; s++) {
            // s is in thousandths and q in hundredths. Remaining loss
            // in billionths after charging for the two other widths.
            I remaining = 0;
            for (int q = 0; 10 * q <= s; q++) {
                I rest = 250000000LL * j - 1143000 * max(0, s - 10 * q - 10);
                remaining = max(remaining, rest - 10 * q * right(q, 10000 * d, s + 1));
            }
            for (int r = 100 + s / 10; r < R; r++) {
                int a = max(100, r - (s + 10) / 10);
                int& f = wall[r - 100];
                while ((999 - s) * rate(a, max(0, f - d) * 10000, 0) <= remaining) ++f;
            }
        }
    }

    // If retaining t and moving the other cut gives no gain, bound the
    // largest possible height at the left outer end. The boxes are for
    // q=(1-t)_+, delta=s-q and the left width, all in hundredths.
    void retain_cut(int d, vector<int>& wall) const {
        assert(h <= 20);
        for (int q = 0; q < h; q++)
            for (int l = 0; l < 40; l++) {
                I D = l + 1, o = 100 + l, w = 100 - (q + 1) - D;
                // Upper bound in thousandths on q times the right
                // variance factor, excluding the outer width term.
                int k = 10 * (q + 1) + up((q + 1) * D * D, 40 * w)
                                     + up((q + 1) * D * D, 40 * o);
                for (int a = 100; a < 200; a += 2) {
                    I B = a + 2;
                    I cost = o * (o * o - 10000) + w * (a * a - 10000);
                    I rest = 250000000LL * j - 5715 * cost / 10;
                    if (rest < 0) break;
                    // K, V and J in millionths. rest is in billionths.
                    I K = up(26190 * D * (B + D - 100), 400);
                    I V = up(2500 * (2 * B + D) * (2 * B + D), w) + up(2500 * D * D, o);
                    I ratio = (100 + D) * (2 * B + D);
                    I J = up(D * (root(100000 * rest / w) + 1) * (ratio - 200 * w),
                             200 * ratio);
                    rest -= 10 * q * right(q, 10000 * d + K + J, k);
                    if (rest < 0) continue;
                    int bound = d + up(K + root(V * rest / 1000) + 1, 10000);
                    int start = q + l + a - 100;
                    for (int i = start; i < start + 4; i++)
                        wall.at(i) = max(wall[i], bound);
                }
            }
    }

    const Vec& follow(int d) {
        auto [it, fresh] = far.try_emplace(d);
        if (fresh) {
            vector<int> wall(200);
            int t = 100 + h;
            for (auto [end, lower] : steps)
                while (t < end) wall[t++ - 100] = lower;
            if (move) retain_cut(d, wall);
            else short_cut(d, wall);

            vector<Step> runs;
            for (int i = 0; i < 200;) {
                int end = min(i + 5, i < h ? h : 200);
                int f = *max_element(wall.begin() + i, wall.begin() + end);
                if (runs.empty() || runs.back().wall != f) runs.push_back({100 + end, f});
                else runs.back().end = 100 + end;
                i = end;
            }
            Vec v;
            v.fill(S);
            for (int i = int(runs.size()) - 1; i >= 0; i--) {
                int duration = runs[i].end - (i ? runs[i - 1].end : 100);
                v = kernel(duration).back(v, runs[i].wall);
            }
            it->second = v;
        }
        return it->second;
    }
};

// Probability that a bridge from zero to [x,x+1] at h stays above
// -z-Ct/h and below u. The finite image sum is evaluated in billionths.
struct Strip {
    int C;
    vector<Bounds> bank;
    Strip(int h, int C) : C(C), bank(1600 * h) {
        for (int i = 0; i < int(bank.size()); i++) {
            auto [a, b] = exponential(i, 50 * h);
            bank[i] = {a / S, up(b, S)};
        }
    }

    Bounds term(int n) const {
        assert(n >= 0);
        return n < int(bank.size()) ? bank[n] : Bounds{0, 1};
    }

    // Image sum with 1 and both single-wall hit terms removed.
    Bounds remainder(int z, int u, int x) const {
        assert(z >= 5 && u >= 5 && x < u && x >= -z - C);
        int a = z + u, b = a + C;
        int m = 2;
        while ((m - 1) * m * a * b < int(bank.size())) ++m;
        I l = -1, r = 1;
        for (int k = -m; k <= m; k++) {
            if (k) {
                int p = k * (k * a * b + a * x + C * u);
                l += term(p + max(0, k * a)).lo;
                r += term(p + min(0, k * a)).hi;
            }
            if (k != 0 && k != -1) {
                int q = (z + k * a) * (x + z + C + k * b);
                l -= term(q + min(0, z + k * a)).hi;
                r -= term(q + max(0, z + k * a)).lo;
            }
        }
        return {l, r};
    }

    array<I, 3> states(int z, int u, int x) const {
        int e = z + 5;
        if (x >= u || x < -e - C) return {};
        // The sum of the two one-wall hit terms is convex.
        auto hits = [&](int y) {
            I worst = 0;
            for (int v : {x, x + 1})
                worst = max(worst, term(y * (v + y + C)).hi + term(u * (u - v)).hi);
            return worst;
        };
        auto b = remainder(e, u, x);
        I both = max(I(0), S + b.lo - hits(e));
        if (!z || x < -z - C) return {0, both, both};
        auto a = remainder(z, u, x);
        I shallow = max(I(0), S + a.lo - hits(z));
        // The upper-wall hits cancel. The difference of the lower-wall
        // hits is log concave in the endpoint, so use the smaller endpoint.
        I visit = S;
        for (int v : {x, x + 1})
            visit = min(visit, term(z * (v + z + C)).lo - term(e * (v + e + C)).hi);
        return {shallow, max(I(0), b.lo - a.hi + visit), both};
    }
};

using Row = array<I, W>;
Big match(const Row& p, const Row& q, int gap) {
    I prefix[W + 1]{};
    for (int i = 0; i < W; i++) prefix[i + 1] = prefix[i] + q[i];
    Big result = 0;
    for (int i = 0; i < W; i++)
        result += Big(p[i]) * (prefix[min(W, i + gap)] - prefix[max(0, i + 1 - gap)]);
    return result;
}

void solve(Level level) {
    Barriers path(level);
    int j = path.j, h = path.h;
    Strip early(h, path.C);
    const auto& first = kernel(h);
    const auto& bridge = kernel(100 - h);
    vector<uint32_t> jump(W * W);
    for (int y = 0; y < W; y++)
        for (int x = 0; x < W; x++) jump[y * W + x] = bridge.phi[2 * abs(y - (x - A))];

    Big total = 0;
    int gap = root(j * 5000);
    for (int z = 0; z <= 100; z += 5) {
        // Three alternatives for the depth. Below z, in [z,z+.05),
        // or below z+.05. Allocate mass separately for each alternative.
        Row assigned[3]{};
        Big sums[3][W]{};
        for (int u = 5; u <= 250; u += 5) {
            uint32_t weights[3][W]{};
            for (int x = 0; x < W; x++) {
                auto val = early.states(z, u, x - A);
                for (int k = 0; k < 3; k++) {
                    I amount = max(I(0), val[k] - assigned[k][x]);
                    assigned[k][x] += amount;
                    weights[k][x] = amount * first.phi[abs(2 * (x - A) + 1)] / S;
                }
            }
            const auto& suffix = path.follow(u + z);
            for (int y = 0; y < W; y++) {
                if (!suffix[y + z]) continue;
                for (int k = 0; k < 3; k++) {
                    const auto* row = &jump[y * W];
                    uint64_t value = 0;
                    for (int x = 0; x < W; x++) value += uint64_t(weights[k][x]) * row[x];
                    sums[k][y] += Big(value) * suffix[y + z];
                }
            }
        }
        Row p[3]{};
        for (int k = 0; k < 3; k++) {
            Big sum = 0;
            for (int i = 0; i < W; i++) {
                p[k][i] = I(sums[k][i] / S);
                sum += p[k][i];
            }
            assert(sum <= Big(S) * S);
        }
        total += match(p[1], p[2], gap) + match(p[0], p[1], gap);
    }
    assert(0 < total && total <= Big(S) * S * S * S);
    cout << (path.move ? "Joint" : "Two") << " level " << j << " in trillionths "
         << I(total / (S * S) / 1000000) << endl;
}

int main(int argc, char** argv) {
    bool sample = argc == 2 && string(argv[1]) == "--third";
    if (argc != 1 && !sample) {
        cerr << "usage: check-local-rivals [--third]\n";
        return 2;
    }
    for (const auto& l : levels) {
        if (sample && !(l.move && l.j == 3)) continue;
        // Match the profiles actually used in the Python score proof.
        cout << "Rival profile " << int(l.move) << " " << l.j << " " << l.h << " " << l.C;
        for (const auto& [end, wall] : l.steps) cout << " " << end << " " << wall;
        cout << endl;
        solve(l);
    }
}
