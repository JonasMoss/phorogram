#pragma once
#include <algorithm>
#include <cmath>

// Conditional calculation from §8. Floating-point diagnostic only.
namespace wedge {
using namespace std;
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
