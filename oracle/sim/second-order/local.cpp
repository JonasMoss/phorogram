// The local model: cost h^3/12 + (increment)^2/h per bin, summed over a partition of [0,T]. T in natural lengths.
// Modes (every mean is followed by its standard error):
//  W m T R seed      Brownian motion, edges on a mesh 1/m: cost/T, cost of a forced cut at T/2
//  P m T R seed g    compensated Poisson process with m points per unit; edges before or after points, or on a mesh 1/(g m)
//  Q m U R seed      density with a critical point: f = f0 + x^2/2, |u| <= U natural lengths, mesh 1/m in u. cost
//  X m T R seed p..  loss of the bins picked by a pilot minus that of the best, over T, and the share of T where the bins differ.
//                    pilots p: S:eta slope 1+eta; O:w:e slope error a wave; B:e error e times an independent Brownian motion;
//                    M:k moving least squares line, E:k Epanechnikov kernel, both from the sample, window k
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>
using namespace std;
typedef vector<double> V;
const double HMAX = 6;  // longest bin, in natural lengths
static double dp(const double *x, const double *w, int n, double *L) {
  L[0] = 0; int a = 0;
  for (int j = 1; j < n; j++) {
    while (x[j] - x[a] > HMAX) a++;
    double b = 1e300, xj = x[j], wj = w[j];
#pragma omp simd reduction(min : b)
    for (int l = a; l < j; l++) {
      double h = xj - x[l] + 1e-13, d = wj - w[l], t = L[l] + h * h * h / 12 + d * d / h;
      b = t < b ? t : b;
    }
    L[j] = b;
  }
  return L[n - 1];
}
struct Mean { double s = 0, q = 0; int n = 0; void add(double v) { s += v; q += v * v; n++; }
  void out() { double m = s / n; printf(" %.5f %.5f", m, sqrt((q / n - m * m) / (n - 1))); } };
int main(int c, char **v) {
  char M = v[1][0]; int m = atoi(v[2]); double T = atof(v[3]); int R = atoi(v[4]);
  mt19937_64 r(atoi(v[5])); int g = M == 'P' ? atoi(v[6]) : 0;
  normal_distribution<double> Z; uniform_real_distribution<double> U(0, 1);
  printf("%c %d %g %d", M, m, T, R); if (g) printf(" g=%d", g);
  if (M == 'W' || M == 'P') {
    Mean C, E;
    for (int q = 0; q < R; q++) {
      V x, w; int mid = 0;
      if (M == 'W') {
        int n = lround(T * m); double s = 0;
        for (int i = 0; i <= n; i++) { x.push_back((double)i / m); w.push_back(s); s += Z(r) / sqrt(m); }
        mid = n / 2;
      } else {
        int n = lround(T * m * g); double t = -log(U(r)) / m; int k = 0; double z = 1 / sqrt(m);
        for (int i = 0; i <= n; i++) {
          double y = (double)i / (m * g);
          while (t < y) { x.push_back(t); w.push_back((k - m * t) * z); k++; x.push_back(t); w.push_back((k - m * t) * z); t -= log(U(r)) / m; }
          if (i == n / 2) mid = x.size();
          x.push_back(y); w.push_back((k - m * y) * z);
        }
      }
      V L(x.size()); int n = x.size();
      double a = dp(&x[0], &w[0], n, &L[0]), b = L[mid];
      b += dp(&x[mid], &w[mid], n - mid, &L[0]);
      C.add(a / T); E.add(b - a);
    }
    C.out(); E.out();
  }
  if (M == 'Q') {  // u = (3/5) sign(x) |x|^(5/3); noise has variance dx; bias exact
    Mean C; int n = lround(2 * T * m) + 1; V x(n), w(n), L(n), a1(n), a2(n), u(n);
    for (int i = 0; i < n; i++) { u[i] = -T + (double)i / m; x[i] = copysign(pow(5 * fabs(u[i]) / 3, .6), u[i]); a1[i] = pow(x[i], 3) / 6; a2[i] = pow(x[i], 5) / 20; }
    for (int q = 0; q < R; q++) {
      for (int i = 1; i < n; i++) w[i] = w[i - 1] + Z(r) * sqrt(x[i] - x[i - 1]);
      L[0] = 0; int a = 0;
      for (int j = 1; j < n; j++) {
        while (u[j] - u[a] > 2 * HMAX) a++;
        double b = 1e300;
#pragma omp simd reduction(min : b)
        for (int l = a; l < j; l++) {
          double h = x[j] - x[l], p = a1[j] - a1[l], d = w[j] - w[l], t = L[l] + a2[j] - a2[l] + (d * d - p * p) / h;
          b = t < b ? t : b;
        }
        L[j] = b;
      }
      C.add(L[n - 1]);
    }
    C.out();
  }
  if (M == 'X') {  // further arguments: pilots, as kind:number:number
    int n = lround(T * m) + 1, pad = 40 * m; V x(n), w(n), L(n), t(n), D(n), z(n + 2 * pad), W(n + 2 * pad + 1); vector<int> from(n);
    vector<Mean> E(c - 5), S(c - 5); double s = 1 / sqrt(m);
    for (int i = 0; i < n; i++) x[i] = (double)i / m;
    for (int q = 0; q < R; q++) {
      for (int i = 0; i < (int)z.size(); i++) { z[i] = Z(r) * s; W[i + 1] = W[i] + z[i]; }
      for (int i = 0; i < n; i++) w[i] = W[i + pad] - W[pad];
      double base = 0, ph = 2 * M_PI * U(r); vector<char> e0;
      for (int k = 5; k < c; k++) {
        // the error d of the pilot on the mesh cells, D its integral. k == 5 is the oracle
        char kind = 0; double p = 0, e = 0; if (k > 5) sscanf(v[k], "%c:%lf:%lf", &kind, &p, &e);
        V ker; if (kind == 'E') { int b = lround(p * m / 2); double tot = 0; for (int a = -b; a <= b; a++) { double y = (double)a / b; ker.push_back(1 - y * y); tot += 1 - y * y; } for (auto &y : ker) y *= m / tot; }
        double b = 0;
        for (int i = 0; i + 1 < n; i++) {
          double y = x[i] + .5 / m, d = 0;
          if (kind == 'S') d = p * (y - T / 2);                        // slope error p
          if (kind == 'O') d = p ? e * sin(p * y + ph) / p * sqrt(2) : 0; // slope error a wave of frequency p, root mean square e
          if (kind == 'B') { d = b * p; b += Z(r) * s; }                // independent Brownian motion times p
          if (kind == 'M') { int a = lround(p * m / 2); d = (W[i + pad + a + 1] - W[i + pad - a]) / (p + 1. / m); } // moving least squares line, window p
          if (kind == 'E') { int a = ker.size() / 2; for (int j = -a; j <= a; j++) d += ker[j + a] * z[i + pad + j]; } // Epanechnikov kernel, window p
          D[i + 1] = D[i] + d / m;
        }
        int a = 0; L[0] = 0;
        for (int j = 1; j < n; j++) {
          while (x[j] - x[a] > 10) a++;
          double b = 1e300, *tt = &t[0];
#pragma omp simd reduction(min : b)
          for (int l = a; l < j; l++) {
            double h = x[j] - x[l], dw = w[j] - w[l];
            double y = L[l] + h * h * h / 12 + dw * dw / h - 2 * (.5 * (x[j] + x[l]) + dw / h) * (D[j] - D[l]); tt[l] = y; b = y < b ? y : b;
          }
          int l = a; while (t[l] > b) l++;
          L[j] = b; from[j] = l;
        }
        double cost = 0, diff = 0; vector<char> ed(n, 0); ed[0] = 1;
        for (int j = n - 1; j > 0; j = from[j]) { int l = from[j]; double h = x[j] - x[l], d = w[j] - w[l]; cost += h * h * h / 12 + d * d / h; ed[j] = 1; }
        if (k == 5) { base = cost; e0 = ed; }
        for (int j = n - 1; j > 0; j = from[j]) { int l = from[j]; bool same = e0[l] && e0[j]; for (int i = l + 1; i < j && same; i++) same = !e0[i]; if (!same) diff += x[j] - x[l]; }
        E[k - 5].add((k > 5 ? cost - base : cost) / T); S[k - 5].add(diff / T);
      }
    }
    puts(""); for (int k = 5; k < c; k++) { if (k > 5) printf("  %-12s", v[k]); else printf("  oracle      "); E[k - 5].out(); S[k - 5].out(); puts(""); }
  } else puts("");
}
