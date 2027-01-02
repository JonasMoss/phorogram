// Two-bridge test from notes/micro-excursions.md. See pinned.md for the law.
// g++ -O3 -std=c++17 -Wall -Wextra pinned.cpp -o /tmp/pinned
// /tmp/pinned S pairs seed [check]
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <limits>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using Real = long double;

struct Point {
    Real r, y, dt = 0, residual = 0;
};
struct Jump { Real r, d; };
struct Fit {
    Real cost, count, clipped;
};
struct Sample {
    Real t, l, count, clipped;
    size_t marks;
};

// Subtract the cubes of the single-step clock increments, common to all paths.
// Extending an edge of duration d by a adds a*d*(a+d)/4 to its reduced bias.
Fit solve(const vector<Point>& p, Real cap, bool brute = false) {
    vector<Real> dp(p.size(), numeric_limits<Real>::infinity());
    vector<size_t> pred(p.size());
    dp[0] = 0;
    for (size_t j = 1; j < p.size(); ++j) {
        Real d = 0, bias = 0;
        for (size_t i = j; i-- > 0; ) {
            Real a = p[i+1].dt;
            bias += a*d*(a+d)/4;
            d += a;
            if (!brute && bias > min(dp[j], cap)) break;
            Real dy = p[j].y - p[i].y;
            Real cost = dp[i] + (brute ? d*d*d/12 : bias) + dy*dy/d;
            if (cost < dp[j] && cost <= cap) {
                dp[j] = cost;
                pred[j] = i;
            }
        }
    }
    if (!isfinite(dp.back())) throw runtime_error("lost the feasible path");
    Fit out{dp.back(), 0, 0};
    for (size_t j = p.size()-1; j > 0; j = pred[j]) {
        Real d = 0;
        for (size_t i = j; i > pred[j]; --i) d += p[i].dt;
        out.count++;
        out.clipped += min(1.L, d);  // D = 1
    }
    return out;
}

struct Sampler {
    mt19937_64 gen;
    normal_distribution<Real> normal;
    explicit Sampler(unsigned long seed) : gen(seed) {}
    Real unit() {
        Real u;
        do { u = generate_canonical<Real, 64>(gen); } while (u <= 0 || u >= 1);
        return u;
    }

    // Conditional stable increments of local lengths a and b summing to t.
    pair<Real, Real> split(Real a, Real b, Real t) {
        bool reverse = unit() < a/(a+b);
        if (reverse) swap(a,b);
        Real z = normal(gen), v = z*z*t/(2*a*b);
        Real m = a/b, x = m/(1+v+sqrt(v*(2+v)));
        if (unit() > m/(m+x)) x = m*(m/x);
        Real left = t*x/(1+x), right = t/(1+x);
        if (reverse) swap(left, right);
        return {left, right};
    }

    // Superpose a new independent Poisson height band. Refine the residual
    // clock conditionally, then add the previously exposed jumps in each gap.
    vector<Point> widen(const vector<Point>& old, const vector<Jump>& jumps,
                        Real inner, Real outer) {
        if (outer <= inner) return old;
        const Real width = outer-inner;
        vector<Point> pts{old.front()};
        size_t k = 0;
        auto add = [&](Point p) {
            p.dt = p.residual;
            while (k < jumps.size() && jumps[k].r <= p.r) p.dt += jumps[k++].d;
            assert(p.dt > 0 && p.r > pts.back().r);
            pts.push_back(p);
        };
        Real r = -log(unit())/(2*width);
        for (size_t j = 1; j < old.size(); ++j) {
            Real end = old[j].r, t = old[j].residual;
            while (r < end) {
                auto part = split(r-pts.back().r, end-r, t);
                Real y = (inner+unit()*width)*(unit() < .5L ? 1 : -1);
                add({r,y,0,part.first});
                t = part.second;
                r -= log(unit())/(2*width);
            }
            add({end,old[j].y,0,t});
        }
        assert(k == jumps.size());
        return pts;
    }

    Sample bridge(Real S, bool check) {
        Real t = S*pow(unit(),2.L/3), l = sqrt(-2*t*log(unit()));
        // Size-biased order of the stable jumps. The remaining clock is
        // again a stable bridge with the same local length.
        Real rest = t;
        vector<Jump> jumps;
        while (rest > 1) {
            Real z = normal(gen), x = rest*z*z/(l*l);
            jumps.push_back({l*unit(), rest*x/(1+x)});
            rest /= 1+x;
        }
        sort(jumps.begin(), jumps.end(), [](Jump a, Jump b){return a.r < b.r;});
        Real full = t*t/sqrt(48.L);
        Real first = min(full, pow(t,.75L));
        auto pts = widen({{0,0},{l,0,t,rest}}, jumps, 0, first);
        Real band = first, cap = numeric_limits<Real>::infinity();
        Fit fit;
        for (;;) {
            fit = solve(pts,cap);
            if (band >= full) break;
            // U = feasible cost minus the cubes of the revealed jumps / 12.
            // Accumulate by positive terms to avoid cancellation at big jumps.
            Real U = fit.cost;
            size_t k = 0;
            for (size_t i = 1; i < pts.size(); ++i) {
                Real d = pts[i].residual;
                U += d*d*d/12;
                while (k < jumps.size() && jumps[k].r <= pts[i].r) {
                    Real a = jumps[k++].d;
                    U += a*d*(a+d)/4;
                    d += a;
                }
            }
            cap = min(cap, U*(1+1e-10L)+1e-12L);
            Real next = min({full, 2*band, sqrt(cap*t)/2});
            if (next <= band) break;
            pts = widen(pts,jumps,band,next);
            band = next;
        }
        if (check) {
            auto all = widen(pts,jumps,band,full);
            Fit ref = solve(all,numeric_limits<Real>::infinity(),true);
            Real duration = 0, direct = fit.cost;
            for (const auto& p : pts) {
                duration += p.dt;
                direct += p.dt*p.dt*p.dt/12;
            }
            if (abs(duration-t)>1e-10L*t || abs(ref.cost-direct)>1e-10L*(1+direct)
                || ref.count!=fit.count || abs(ref.clipped-fit.clipped)>1e-10L)
                throw runtime_error("full-box comparison failed");
        }
        return {t,l,fit.count,fit.clipped,pts.size()-2};
    }
};

int main(int argc, char** argv) {
    if (argc != 4 && (argc != 5 || string(argv[4]) != "check")) return 2;
    Real S = stold(argv[1]);
    int n = stoi(argv[2]);
    if (!(S>0 && isfinite(S)) || n<1) return 2;
    Sampler sim(stoul(argv[3]));
    cout << setprecision(15) << "S,pair,side,t,L,N,F1,marks\n";
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < 2; ++j) {
            auto p = sim.bridge(S,argc==5);
            cout << S << ',' << i << ',' << j << ',' << p.t << ',' << p.l << ','
                 << p.count << ',' << p.clipped << ',' << p.marks << '\n';
        }
}
