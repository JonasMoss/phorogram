// Mesh diagnostic for cart-signed §§7–8. Every method visits the same signed tree.
// Usage: short R sites_per_unit repetitions [images]
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <random>
#include <vector>
#include <string>

using namespace std;
using Results = array<double, 6>;
int mesh;
vector<double> path;

// Conditional calculation from §8. Floating-point diagnostic only.
namespace wedge {
double normal(double lo, double hi) {
    const double r = sqrt(2.);
    return .5*(lo > 0 ? erfc(lo/r)-erfc(hi/r) : erfc(-hi/r)-erfc(-lo/r));
}

double image(double h, double c, double a, double b, double x0, double x1, int k) {
    static const double f0 = 1./sqrt(2*acos(-1.));
    const double mean = h-2*k*a, e = 2*k*a*(k*(a-b)-h);
    if (e > 50) return NAN;
    const double left = x0-mean, right = x1-mean;
    const double fl = f0*exp(-.5*left*left), fr = f0*exp(-.5*right*right);
    const double i0 = normal(left, right), i1 = fl-fr;
    const double z = mean+2*k*b;
    double val = i1+z*i0;
    if (isfinite(c)) {
        const double i2 = i0+left*fl-(isfinite(right) ? right*fr : 0.);
        val = val*(mean+c-h)+z*i1+i2;
    }
    return exp(e)*val;
}

double miss(double h, double c, double a, double b, int pairs) {
    const double start = max(0., h-c);
    if (start >= b || a <= 0) return 0.;
    if (a*b < .25) return 1.e-6;
    if (start-h > 6) return 1.;
    const double mass = image(h, c, a, b, start, INFINITY, 0);
    double sum = image(h, c, a, b, start, b, 0);
    for (int j = 1; j <= pairs; j++) {
        const double l = image(h, c, a, b, start, b, -j);
        const double r = image(h, c, a, b, start, b, j);
        if (isnan(l+r)) break;
        sum += l+r;
    }
    return clamp(sum/mass, 0., 1.);
}

// Upper bound on the bracket in cart-walls (4) for 0 <= Ut <= v.
double upper(double p, double m, double A, double v) {
    const double q = 1-p, k = 2*A*p*sqrt(p);
    double d = -INFINITY;
    for (int i = 0; i < 8; i++) {
        const double u = v*i/8, w = v*(i+1)/8;
        d = max(d, m/(sqrt(q+(m > 0 ? u : w))+sqrt(q))-k/(1+w));
    }
    return d;
}

double line(double p, double m, double A) {
    return p < 1./3 ? INFINITY : .5*upper(p, m, A, 1./3);
}

double arm(double p, double A, double m, double z, double y, double h, int mode) {
    if (m+y <= 0) return 0.;
    const double q = 1-p, v = 4*p-1, k = 2*A*p*sqrt(p), r = sqrt(v);
    if (v <= 1e-9) return 1.;
    const double H = r*upper(p, m, A, v);
    const double c = mode < 2 ? INFINITY : (2*h*sqrt(p)-z*sqrt(q))/r;
    const int pairs = mode == 3 ? 3 : mode == 0 ? 0 : 1;
    double best = 1;
    for (double t : {.625, .9, .4, .15}) {
        const double f = (y*sqrt(q+v*t)+m*sqrt(q))/r+k*r*t/(1+v*t);
        const double slope = y*r/(2*sqrt(q+v*t))+k*r/pow(1+v*t, 2);
        const double a = f-t*slope;
        best = min(best, miss(H, c, a, a+slope+H, pairs));
        if (mode != 3) break;
    }
    return best;
}
} // namespace wedge

bool images;
void visit(int a, int n, Results& sums, double hl = INFINITY, double hr = INFINITY) {
    const double l = double(n)/mesh;
    const double b = l*l*l/12;
    if (l < 1.5) {
        for (auto& x : sums) x += b*(1-.063*pow(l/1.5, 10));
        return;
    }
    auto noise = [&](int i) {
        const double p = double(i)/n;
        return (path[a+i]-path[a]-p*(path[a+n]-path[a]))/sqrt(l*p*(1-p));
    };
    auto signal = [&](int i) {
        const double p = double(i)/n;
        return .5*l*sqrt(l*p*(1-p));
    };
    const int start = (n+3)/4;
    double m = -INFINITY, v = -INFINITY;
    int j = start;
    for (int i = start; i <= n-start; i++) {
        const double d = noise(i)+signal(i);
        if (d > m) {
            m = d;
            j = i;
        }
        v = max(v, -d);
    }
    const double g = signal(j)*signal(j), z = noise(j);
    const double low = sqrt(.75)*l*sqrt(l)/4, y = max(m, sqrt(b)-low);
    const double base = min({g, z*z, g-max(0., b-pow(low+abs(m), 2))});
    sums[0] += base;
    if (images) {
        const double p = double(j)/n, q = 1-p, A = l*sqrt(l)/4;
        for (int k = 0; k < 4; k++) {
            double pay = base;
            if (l < 5) {
                const double prob = wedge::arm(p, A, m, z, y, hl, k)*wedge::arm(q, A, m, z, y, hr, k);
                pay += (g-base)*(1-prob);
            }
            sums[k+1] += pay;
        }
        sums[5] += l < 5 && v > y ? g : base;
        visit(a, j, sums, sqrt(p)*hl-.5*z*sqrt(q), wedge::line(p, m, A));
        visit(a+j, n-j, sums, wedge::line(q, m, A), sqrt(q)*hr-.5*z*sqrt(p));
        return;
    }
    for (int k = 1; k <= 3; k++) {
        bool crossed = false;
        if (l < 5) {
            const int steps = k == 1 ? 2 : k == 2 ? 8 : 16;
            for (int h = 0; h <= steps; h++) {
                const int i = start + ((n-2*start)*h+steps/2)/steps;
                if (-noise(i)-signal(i) > y) crossed = true;
            }
        }
        sums[k] += crossed ? g : base;
    }
    sums[4] += l < 5 && v > y ? g : base;
    sums[5] += v > y ? g : base;
    visit(a, j, sums);
    visit(a+j, n-j, sums);
}

int main(int argc, char** argv) {
    images = argc == 5 && string(argv[4]) == "images";
    if (argc != 4 && !images) return 1;
    const int root = atoi(argv[1]), reps = atoi(argv[3]);
    mesh = atoi(argv[2]);
    if (mesh < 16 || root < 1 || reps < 2 || root > 100000000/mesh) return 1;
    path.resize(root*mesh+1);
    mt19937_64 gen(388949);
    normal_distribution<double> norm(0, 1/sqrt(mesh));
    Results mean{}, var{};
    for (int r = 1; r <= reps; r++) {
        for (size_t i = 1; i < path.size(); i++) path[i] = path[i-1]+norm(gen);
        Results sums{};
        visit(0, root*mesh, sums);
        for (size_t k = 0; k < sums.size(); k++) {
            const double x = (1+sums[k])*cbrt(48.)/root;
            const double d = x-mean[k];
            mean[k] += d/r;
            var[k] += d*(x-mean[k]);
        }
    }
    cout << fixed << setprecision(5) << root << " " << mesh << " " << reps << "\n";
    for (size_t k = 0; k < mean.size(); k++)
        cout << k << " " << mean[k] << " " << sqrt(var[k]/reps/(reps-1)) << "\n";
}
