// Integer simulation of the two finite score differences in knot-noise.md.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using I = std::int64_t;
using U = std::uint64_t;
using std::array;
constexpr I unit = I(1)<<28, grid = GRID, scale = 1000*grid*grid;
constexpr U mass = U(1)<<42;
constexpr int levels = 6*grid+1, limit = 944;
constexpr I missing = -(I(1)<<61);
using Law = array<U, levels>;
using List = array<I, limit+1>;
constexpr array<int,16> lag{97,56,27,7,-7,-19,-27,-32,-35,-37,-35,-32,-27,-18,-2,10};

void check(bool ok) {
    if (!ok) throw std::runtime_error("invalid input or internal check failed");
}

// After each call, x is uniform below w conditional on all outputs so far.
struct Source {
    std::vector<unsigned char> bytes;
    U pos = 0, w = 1, x = 0;
    explicit Source(const char *name) {
        std::ifstream file(name, std::ios::binary);
        check(bool(file));
        bytes.assign(std::istreambuf_iterator<char>(file), {});
        check(!file.bad());
    }
    U bit() {
        if (pos >= bytes.size()*8) throw std::runtime_error("bit file exhausted, no test");
        const U j = pos++;
        return (bytes[j/8]>>(7-j%8))&1;
    }
    I magnitude(const Law &law) {
        for (;;) {
            while (w < (U(1)<<61)) {
                w *= 2;
                x = 2*x+bit();
            }
            const U d = w/mass;
            if (x >= d*mass) {
                x -= d*mass;
                w -= d*mass;
                continue;
            }
            const int j = int(std::upper_bound(law.begin(),law.end(),x/d)-law.begin());
            const U below = j ? law[j-1] : 0;
            x -= d*below;
            w = (law[j]-below)*d;
            check(x < w);
            return j;
        }
    }
};

struct Model {
    Law normal, rayleigh;
    array<I,33> cost{};
    I lower, upper;
    Model() {
        for (auto law: {&normal,&rayleigh}) {
            U prior = 0;
            for (auto &v: *law) {
                std::cin >> v;
                check(prior < v && v <= mass);
                prior = v;
            }
            check(prior == mass);
        }
        for (int p=16; p<=32; ++p) {
            std::cin >> cost[p];
            check(0 < cost[p] && cost[p] < 300*unit);
        }
        std::cin >> lower >> upper;
        check(bool(std::cin) && 0 < lower && lower <= upper && upper < scale);
    }
};

I radius(I z, I v) {
    I r2 = (z/2)*(z/2)+(v/2)*(v/2);
    I r = I(std::sqrt(double(r2)));
    if (r*r < r2) ++r;
    check(r*r >= r2 && (r == 0 || (r-1)*(r-1) < r2));
    return 2*r;
}

struct Control {
    I sum = 0;
    bool active = true;
    void add(I value, I worst, I budget) {
        if (sum+budget < worst) active = false;
        if (active) sum += value;
        check(value >= -worst && sum >= -budget);
    }
};

void sample(Source &src, const Model &m, int k, I budget, bool audit) {
    const int n = k == 64 ? 944 : 768;
    List z, low, pref, drop, rise, first, second;
    Control positive, negative;
    I walk = 0, sum = 0;
    auto step = [&](List &dp, int start, int j) {
        if (start == j) { dp[j] = 0; return; }
        I best = missing;
        for (int p=16; p<=std::min(j-start,32); ++p) {
            if (dp[j-p] != missing)
                best = std::max(best,dp[j-p]-m.cost[p]-p*(low[j-p]+low[j]));
        }
        dp[j] = best;
    };
    I lo = -missing, hi = missing, prev = missing;
    int matched = 0, stop = n;
    for (int i=0; i<=n; ++i) {
        I a = src.magnitude(m.normal);
        z[i] = src.bit() ? -a : a;
        I v = src.magnitude(m.rayleigh);
        if (i < k) {
            I history = 0;
            for (int j=1; j<=std::min(i,16); ++j) history += lag[j-1]*z[i-j];
            I term = 75*a*a+15*v*v+z[i]*history;
            I cross = 6*grid*std::abs(history);
            positive.add(term-m.upper,m.upper+cross,budget*scale);
            negative.add(m.lower-term,90*36*grid*grid+cross,budget*scale);
        }
        I dz = z[i]*(unit/grid), dv = v*(unit/grid);
        I r = radius(dz,dv);
        drop[i] = (r-dz)/2;
        rise[i] = (r+dz)/2;
        low[i] = walk-drop[i];
        pref[i] = sum += 2*walk;
        walk += dz;
        step(first,0,i);
        if (i >= k) step(second,k,i);
        if (i < k+16) continue;
        check(first[i] != missing && second[i] != missing);
        I d = first[i]-second[i]+pref[k]-pref[0];
        matched = d == prev ? matched+1 : 1;
        prev = d;
        if (i >= n-31) {
            lo = std::min(lo,d);
            hi = std::max(hi,d);
        }
        if (matched == 32 && stop == n) {
            stop = i;
            lo = std::min(lo,d);
            hi = std::max(hi,d);
            if (!audit) break;
        }
        if (i > stop) check(matched > 32);
    }
    if (audit) {
        // Recompute from the original centred edges, without the early exit.
        auto direct = [&](List &raw, int start) {
            List dp;
            dp.fill(missing);
            dp[start] = 0;
            for (int j=start; j<=n; ++j) {
                if (dp[j] == missing) { check(raw[j] == missing); continue; }
                check(dp[j] == raw[j]+pref[j]-pref[start]);
                for (int p=16; p<=32 && j+p<=n; ++p) {
                    I s = p*(rise[j]+drop[j+p])-m.cost[p];
                    for (int i=1; i<p; ++i) s += (p-2*i)*(rise[j+i]-drop[j+i]);
                    dp[j+p] = std::max(dp[j+p],dp[j]+s);
                }
            }
            return dp;
        };
        auto f = direct(first,0), g = direct(second,k);
        I l = -missing, h = missing;
        for (int j=n-31; j<=n; ++j) {
            l = std::min(l,f[j]-g[j]);
            h = std::max(h,f[j]-g[j]);
        }
        check(l == lo && h == hi);
    }
    check(lo <= hi);
    std::cout << hi << ' ' << -lo << ' ' << positive.sum << ' ' << negative.sum
              << ' ' << stop << ' ' << src.pos << '\n';
}

int main(int argc, char **argv) try {
    check(argc == 2);
    Model m;
    int k, count, budget, audit;
    std::cin >> k >> count >> budget >> audit;
    check(bool(std::cin) && (k == 64 || k == 512) && count > 0 && count <= 100000);
    check(grid == (k == 64 ? 512 : 128));
    check(1 <= budget && budget <= 64 && (audit == 0 || audit == 1));
    Source src(argv[1]);
    for (int j=0; j<count; ++j) sample(src,m,k,budget,audit);
    return 0;
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
}
