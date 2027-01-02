// See oracle/notes/count-optimism.md. Compile with g++ -O3 -std=c++17.
// f(x)=1+b(2x-1). No endpoint pseudo-counts. All costs per observation.
#include <algorithm>
#include <cmath>
#include <iomanip>
#include <iostream>
#include <limits>
#include <random>
#include <stdexcept>
#include <vector>

using Row = std::vector<double>;
using Rows = std::vector<Row>;
constexpr double b = 0.8, floorWidth = 0.1;
constexpr double inf = std::numeric_limits<double>::infinity();

struct Stats {
    double sum = 0, sq = 0;
    int n = 0;
    void add(double x) { sum += x; sq += x*x; ++n; }
    double mean() const { return sum/n; }
    double se() const { return std::sqrt((sq/n-mean()*mean())/(n-1)); }
};

double sq(double x) { return x*x; }

// max_j v[j] - a(i-j)^2. Lines of increasing slope, queried in order.
Row step(const Row &v, double a) {
    const int m = v.size();
    std::vector<int> hull(m);
    Row start(m), out(m);
    int last = 0;
    start[0] = -inf;
    for (int j = 1; j < m; ++j) {
        double x;
        for (;;) {
            int h = hull[last];
            x = 0.5*(h+j) + (v[h]-v[j])/(2*a*(j-h));
            if (x > start[last]) break;
            --last;
        }
        hull[++last] = j;
        start[last] = x;
    }
    int pos = 0;
    for (int i = 0; i < m; ++i) {
        while (pos < last && start[pos+1] <= i) ++pos;
        out[i] = v[hull[pos]] - a*sq(i-hull[pos]);
    }
    return out;
}

// Rows contain the independent Brownian rewards including sigma.
// Both end displacements are pinned at grid index m/2.
double optimum(const Rows &r, double a) {
    Row v = r.front();
    const int m = v.size();
    for (int i = 0; i < m; ++i) v[i] -= a*sq(i-m/2);
    for (size_t j = 1; j < r.size(); ++j) {
        v = step(v,a);
        for (int i = 0; i < m; ++i) v[i] += r[j][i];
    }
    double best = -inf;
    for (int i = 0; i < m; ++i) best = std::max(best,v[i]-a*sq(i-m/2));
    return best;
}

double brute(const Rows &r, double a, size_t j, int prev) {
    const int m = r.front().size();
    if (j == r.size()) return -a*sq(prev-m/2);
    double best = -inf;
    for (int i = 0; i < m; ++i)
        best = std::max(best, r[j][i]-a*sq(prev-i)+brute(r,a,j+1,i));
    return best;
}

void check() {
    std::mt19937_64 rng(412);
    std::normal_distribution<double> normal;
    for (int t = 0; t < 100; ++t) {
        Rows r(1+t%4,Row(9));
        for (auto &v : r) for (auto &x : v) x = normal(rng);
        double a = 0.001*(1+t);
        if (std::abs(optimum(r,a)-brute(r,a,0,4)) > 1e-10)
            throw std::runtime_error("exhaustive search disagrees");
    }
}

void brownian(int k, int reps) {
    std::mt19937_64 rng(917+k);
    std::normal_distribution<double> normal;
    // Compare nested meshes on the same path and halve the box separately.
    constexpr double dx = 1./512;
    const int radius = 8*k*512;
    Stats fine, mesh, box;
    for (int trial = 0; trial < reps; ++trial) {
        Rows r(k-1,Row(2*radius+1)), coarse, inner;
        for (int j = 1; j < k; ++j) {
            double s = 4*b/k*std::sqrt((1+b*(2.*j/k-1))*dx);
            Row &v = r[j-1];
            for (int i = 1; i <= radius; ++i) {
                v[radius+i] = v[radius+i-1]+s*normal(rng);
                v[radius-i] = v[radius-i+1]+s*normal(rng);
            }
            Row u;
            for (int i = 0; i <= 2*radius; i += 4) u.push_back(v[i]);
            coarse.push_back(std::move(u));
            inner.emplace_back(v.begin()+radius/2,v.end()-radius/2);
        }
        double a = sq(b*dx)/k, value = optimum(r,a);
        fine.add(value);
        double dm = value-optimum(coarse,16*a); mesh.add(dm);
        double db = value-optimum(inner,a); box.add(db);
        if (dm < -1e-9 || db < -1e-9) throw std::runtime_error("nested grids");
    }
    std::cout << k << " " << reps << " " << fine.mean() << " " << fine.se()
              << " " << mesh.mean() << " " << box.mean() << " " << 4*fine.mean()/3 << "\n";
}

// For two bins and a fixed left count the profiled reward is convex
// in t. Enumerate the two sides of every observation and both width limits.
void sample(int n, int reps) {
    std::mt19937_64 rng(1901+n);
    std::uniform_real_distribution<double> unif;
    Row x(n);
    Stats A,B,O;
    for (int trial = 0; trial < reps; ++trial) {
        for (auto &v : x)
            v = (std::sqrt(sq(1-b)+4*b*unif(rng))-(1-b))/(2*b);
        std::sort(x.begin(),x.end());
        double best = -inf, t = 0, p = 0;
        auto test = [&](double u, int i) {
            double q = double(i)/n;
            double reward = sq(q)/u+sq(1-q)/(1-u);
            if (reward > best) { best = reward; t = u; p = q; }
        };
        for (double u : {floorWidth,1-floorWidth})
            test(u,std::lower_bound(x.begin(),x.end(),u)-x.begin());
        for (int i = 0; i < n; ++i) if (floorWidth < x[i] && x[i] < 1-floorWidth) {
            test(x[i],i);
            test(x[i],i+1);
        }
        const double q0 = (std::lower_bound(x.begin(),x.end(),0.5)-x.begin())/double(n);
        const double baseTrain = 1+sq(b/2)-2*(q0*(1-b/2)+(1-q0)*(1+b/2));
        const double F = t*(1-b+b*t);
        const double excess = sq(b*(t-.5))+sq(p-F)/(t*(1-t));
        const double scale = std::pow(double(n),2./3);
        A.add(scale*excess);
        B.add(scale*(baseTrain+best));
        O.add(scale*(excess+baseTrain+best));
    }
    std::cout << n << " " << reps << " " << A.mean() << " " << B.mean() << " "
              << O.mean() << " " << O.se() << " " << B.mean()/A.mean() << "\n";
}

int main() {
    check();
    std::cout << std::fixed << std::setprecision(5)
              << "k reps C_grid SE fine_minus_coarse fine_minus_inner 4C_grid/3\n";
    for (int k : {2,4,8}) brownian(k, k == 2 ? 4000 : 1000);
    std::cout << "n reps scaled_A scaled_B scaled_optimism SE_optimism B/A\n";
    for (int n : {250,2000,16000}) sample(n,4000);
}
