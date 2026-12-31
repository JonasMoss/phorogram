// Exploratory pooled noise on the paths used by knot-long.csv.
// Compile as in knot-run.sh and run in this directory.
#define KNOT_LIBRARY
#include "knot.cpp"
#include <array>
#include <fstream>
#ifdef NDEBUG
#error Assertions required
#endif

struct Pool {
    int i, j, bins;
    double y, noise;
    double height() const { return y / (j - i); }
};

struct Pooled {
    double n = 0, b = 0, a = 0;
    int m = 0, multiple = 0;
};

Pooled pool(const vector<double> &w, const vector<int> &cuts, double h, double p) {
    vector<Pool> stack;
    double linear = 0;
    for (size_t t = 1; t < cuts.size(); ++t) {
        int i = cuts[t - 1], j = cuts[t];
        double l = h * (j - i), mid = h * (i + j) / 2, z = w[j] - w[i];
        Pool x{i, j, 1, p * mid * l + z, z};
        linear -= mid * x.y;
        while (!stack.empty() && stack.back().height() >= x.height()) {
            auto a = stack.back();
            stack.pop_back();
            x.i = a.i;
            x.bins += a.bins;
            x.noise += a.noise;
            x.y += a.y;
        }
        stack.push_back(x);
    }
    Pooled out;
    for (auto x : stack) {
        double l = h * (x.j - x.i), mid = h * (x.i + x.j) / 2;
        linear += mid * x.y;
        out.m++;
        out.multiple += x.bins > 1;
        out.b += l * l * l / 12;
        out.n += x.noise * x.noise / l;
    }
    if (p == 1.) {
        // Integrate the squared distance from each slope to its supporting
        // cut. Clipping the fit to [0,L] leaves two endpoint corrections.
        const double L = h * cuts.back();
        auto cube = [](double x) { return x * x * x; };
        double value = 0, left = 0;
        for (auto x : stack) {
            double a = x.i * h, b = x.j * h, u = x.height() / h;
            assert(abs(u - (a + b) / 2 - (w[x.j] - w[x.i]) / (b - a)) < 1e-7);
            double right = clamp(u, 0., L);
            assert(left <= right);
            value += (cube(right - a) - cube(left - a)) / 3;
            value += (u - right) * (u + right - a - b) * (b - a);
            left = right;
        }
        value += cube(L - left) / 3;
        assert(abs(value - out.b - out.n) < 1e-5);
    }
    out.a = linear;
    assert(out.a >= -1e-4);
    return out;
}

// For each slope a, keep only cuts within R of a. On intervals where
// this list is constant, the best cut is determined by affine comparisons.
double local_distance(const vector<double> &w, const vector<int> &cuts, double h, double R) {
    int m = int(cuts.size()), lo = 0, hi = 0;
    double L = h * cuts.back(), value = 0, a = 0;
    auto x = [&](int i) { return h * cuts[i]; };
    auto cube = [](double u) { return u * u * u; };
    while (a < L) {
        while (lo < m && x(lo) + R <= a)
            ++lo;
        while (hi < m && x(hi) - R <= a)
            ++hi;
        double b = L;
        if (hi < m)
            b = min(b, x(hi) - R);
        if (lo < m)
            b = min(b, x(lo) + R);
        assert(a < b);
        double mass = 0;
        if (lo == hi) {
            value += (b - a) * R * R;
            mass = b - a;
        }
        for (int i = lo; i < hi; ++i) {
            double l = a, r = b;
            for (int j = lo; j < hi; ++j)
                if (j != i) {
                    double t = (x(i) + x(j)) / 2 + (w[cuts[j]] - w[cuts[i]]) / (x(j) - x(i));
                    if (i < j)
                        r = min(r, t);
                    else
                        l = max(l, t);
                }
            if (l >= r)
                continue;
            value += (cube(r - x(i)) - cube(l - x(i))) / 3;
            mass += r - l;
        }
        assert(abs(mass - (b - a)) < 1e-8);
        a = b;
    }
    return value;
}

struct Stat {
    double x = 0, xx = 0;
    void add(double y) {
        x += y;
        xx += y * y;
    }
    double se(int count) const {
        return sqrt(max(0., (xx - x * x / count) / (count - 1) / count));
    }
};
constexpr int paths = 96, top = 128, units = 512;
struct Run {
    double m, n, b, fall, del, np, mp, charge, residual, rough, mono, local;
    array<double, 4> noises, counts;
};
Run one(const vector<double> &w, int rate, double d, double lambda) {
    double h = d / rate;
    vector<int> cuts;
    auto v = fit(w, rate, d, lambda, true, &cuts);
    assert(cuts.size() == size_t(v.count) + 1 && cuts.front() == 0 &&
           cuts.back() == units * rate);
    auto q = pool(w, cuts, h, 1.);
    double mu = sqrt(d * d * d / 2), b = mu + sqrt(lambda);
    double beta = b * sqrt(2 / acos(-1.)) * exp(-b * b / 2) / erfc(b / sqrt(2.)) - mu * mu;
    double delta = v.count - q.m;
    assert(v.fall <= delta && delta <= v.count);
    assert(q.b >= v.bias - 1e-5 && q.n <= v.noise + 1e-5);
    assert(v.noise + v.bias - q.n - q.b >= 2 * q.a - 1e-4);
    Run r{};
    r.m = v.count;
    r.n = v.noise;
    r.b = v.bias;
    r.fall = v.fall;
    r.del = delta;
    r.mono = q.b + q.n;
    r.local = local_distance(w, cuts, h, 2 * d);
    assert(r.local <= r.mono + 1e-5);
    r.np = q.n;
    r.mp = q.m;
    r.charge = q.n - q.m + q.b - v.bias + min(beta, d * d * d) * q.multiple;
    r.residual = q.n - q.m + q.b - v.bias + q.a;
    r.rough = q.n - q.m + (mu * mu + min(beta, d * d * d)) * delta;
    for (int i = 0; i < 4; i++) {
        auto s = pool(w, cuts, h, ldexp(1., -2 * i));
        assert(s.m <= q.m && s.n <= q.n + 1e-6);
        r.noises[i] = s.n;
        r.counts[i] = s.m;
    }
    return r;
}
int main() {
    ifstream saved("knot-long.csv");
    string line;
    assert(getline(saved, line));
    vector<vector<Run>> reference(paths, vector<Run>(4));
    for (int i = 0; i < paths; i++)
        for (int j = 0; j < 4; j++) {
            assert(getline(saved, line));
            replace(line.begin(), line.end(), ',', ' ');
            istringstream row(line);
            int a, b;
            double d, p, l, c, t;
            auto &v = reference[i][j];
            assert(row >> a >> b >> d >> p >> l >> v.m >> v.b >> v.n >> c >> t >> v.fall);
            assert(a == i && b == (top >> j) && d == 1.58 && p == .24);
        }
    assert(!getline(saved, line));
    cout << "d price rate original pooled simple multiple area removed mono base with_area "
            "with_price risk local local_with_falls n/m by remaining slope "
            "1 1/4 1/16 1/64\n";
    cout << fixed << setprecision(6);
    for (auto [d, p] : vector<pair<double, double>>{{1.58, .24},
                                                    {1.9, 0.},
                                                    {1.17, 0.},
                                                    {1.9, 1.48},
                                                    {2.4, 0.},
                                                    {1.74, .24},
                                                    {1.58, 0.},
                                                    {2.1, 0.},
                                                    {1.42, .48}}) {
        vector<array<Run, 4>> data(paths);
#pragma omp parallel for schedule(dynamic)
        for (int i = 0; i < paths; i++) {
            mt19937_64 engine(928302 + i);
            normal_distribution<double> norm;
            vector<double> z(units * top + 1);
            for (int j = 1; j <= units * top; j++)
                z[j] = z[j - 1] + norm(engine) / sqrt(top);
            for (int j = 0; j < 4; j++) {
                int rate = top >> j;
                vector<double> w(units * rate + 1);
                for (int k = 0; k <= units * rate; k++)
                    w[k] = sqrt(d) * z[k << j];
                auto &r = data[i][j];
                r = one(w, rate, d, p);
                if (d == 1.58 && p == .24) {
                    auto &v = reference[i][j];
                    assert(r.m == v.m && r.fall == v.fall);
                    assert(abs(r.b - v.b) < 1e-7 && abs(r.n - v.n) < 1e-7);
                }
            }
        }
        for (int j = 0; j < 4; j++) {
            array<Stat, 13> stats{};
            array<double, 4> n{}, m{};
            for (auto &row : data) {
                auto &r = row[j];
                int t = 0;
                for (double x : {r.n - r.m, r.np - r.mp, r.rough, r.charge, r.residual, r.del,
                                 r.mono, r.mono + r.del, r.b + r.m + r.residual,
                                 r.b + r.m + r.charge, r.n + r.b, r.local, r.local + r.fall})
                    stats[t++].add(x / (d * units));
                for (int z = 0; z < 4; z++) {
                    n[z] += r.noises[z];
                    m[z] += r.counts[z];
                }
            }
            cout << d << ' ' << p << ' ' << (top >> j);
            for (auto &x : stats)
                cout << ' ' << x.x / paths << "(" << x.se(paths) << ")";
            for (int z = 0; z < 4; z++)
                cout << ' ' << n[z] / m[z];
            cout << endl;
        }
    }
}
