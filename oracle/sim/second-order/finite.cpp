// Real densities. Loss int (H-f)^2 of the best histogram for the sample and of histograms picked by pilots.
// Usage: finite n density samples seed g mode.   density 0: 1/2+x, 1: 3x^2, 2: 1+sin(2 pi x)/2, 3: 0.7 + 0.3 normal(0.5,0.05)
// Edges: before or after an observation and on a grid of g n cells; if g < 0 only on a grid of |g| n^(1/3) cells.
// mode p: the oracle for n observations and for a Poisson number of them (same points). mode r: the oracle and the rules.
// Prints a line per quantity: n density name samples mean sd  mean and sd of its difference to the oracle. All times n^(2/3).
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <random>
#include <string>
#include <vector>
using namespace std;
typedef vector<double> V;
int den, n; const double pi = M_PI;
double Ph(double z) { return .5 * erfc(-z / sqrt(2)); }
double f(double x) { double z = (x - .5) / .05; return den == 0 ? .5 + x : den == 1 ? 3 * x * x : den == 2 ? 1 + .5 * sin(2 * pi * x) : .7 + .3 * exp(-z * z / 2) / (.05 * sqrt(2 * pi)); }
double F(double x) { double z = (x - .5) / .05; return den == 0 ? .5 * x + .5 * x * x : den == 1 ? x * x * x : den == 2 ? x + .5 * (1 - cos(2 * pi * x)) / (2 * pi) : .7 * x + .3 * Ph(z); }
double S(double x) { double z = (x - .5) / .05; return den == 0 ? pow(.5 + x, 3) / 3 : den == 1 ? 9 * pow(x, 5) / 5 : den == 2 ? x + (1 - cos(2 * pi * x)) / (2 * pi) + .25 * (x / 2 - sin(4 * pi * x) / (8 * pi)) : .49 * x + .42 * Ph(z) + .09 * Ph(sqrt(2) * z) / (2 * sqrt(pi) * .05); }
V x, N;  // nodes and share of the observations before them
// Best partition for a target with integral A and square integral B at the nodes; returns its loss against f.
double pick(const V &A, const V &B, const V &F0, const V &S0) {
  int m = x.size(), a = 0; static V L, t; static vector<int> k; L.assign(m, 0); t.assign(m, 0); k.assign(m, 0);
  double lim = 12. * 4 / n;
  for (int j = 1; j < m; j++) {
    while (a < j - 1 && x[j] - x[a] > 0 && B[j] - B[a] - pow(A[j] - A[a], 2) / (x[j] - x[a]) > lim) a++;
    double b = 1e300, *tt = &t[0], xj = x[j], Aj = A[j], Bj = B[j], Nj = N[j]; const double *X = &x[0], *AA = &A[0], *BB = &B[0], *NN = &N[0], *LL = &L[0];
#pragma omp simd reduction(min : b)
    for (int l = a; l < j; l++) {
      double h = xj - X[l] + 1e-15, p = Nj - NN[l], y = LL[l] + Bj - BB[l] + p * (p - 2 * (Aj - AA[l])) / h; tt[l] = y; b = y < b ? y : b;
    }
    int l = a; while (t[l] > b) l++;
    L[j] = b; k[j] = l;
  }
  double c = 0;
  for (int j = m - 1; j > 0; j = k[j]) { int l = k[j]; double h = x[j] - x[l], p = N[j] - N[l]; c += S0[j] - S0[l] + p * (p - 2 * (F0[j] - F0[l])) / h; }
  return c;
}
const int M = 4096;  // pilots are stored as piecewise linear functions on M cells
double rule(const V &g, double s, const V &F0, const V &S0) {  // pilot s*g
  V P(M + 1), Q(M + 1), A(x.size()), B(x.size());
  for (int i = 0; i < M; i++) { P[i + 1] = P[i] + (g[i] + g[i + 1]) / 2 / M; Q[i + 1] = Q[i] + (g[i] * g[i] + g[i] * g[i + 1] + g[i + 1] * g[i + 1]) / 3 / M; }
  for (size_t j = 0; j < x.size(); j++) {
    double y = x[j] * M; int i = min(M - 1, (int)y); double u = y - i, e = g[i] + u * (g[i + 1] - g[i]);
    A[j] = s * (P[i] + u * (g[i] + e) / 2 / M); B[j] = s * s * (Q[i] + u * (g[i] * g[i] + g[i] * e + e * e) / 3 / M);
  }
  return pick(A, B, F0, S0);
}
// least squares on a basis, K = number of functions; cross-validation score in sc
typedef void (*Basis)(double, int, double *);
void hats(double y, int q, double *b) { fill(b, b + q + 1, 0); double z = y * q; int i = min(q - 1, (int)z); b[i] = 1 - (z - i); b[i + 1] = z - i; }
void poly(double y, int q, double *b) { double z = 2 * y - 1, p0 = 1, p1 = z; for (int d = 0; d <= q; d++) { double p = d == 0 ? 1 : d == 1 ? z : ((2 * d - 1) * z * p1 - (d - 1) * p0) / d; if (d > 1) { p0 = p1; p1 = p; } b[d] = p * sqrt(2 * d + 1); } }
V fit(const V &X, int q, Basis B, double &sc) {
  int K = q + 1; static map<pair<int, int>, vector<V>> inv; auto &I = inv[{q, B == hats}];
  if (I.empty()) {  // inverse Gram matrix
    vector<V> G(K, V(2 * K, 0)); for (int i = 0; i < K; i++) { G[i][K + i] = 1; if (B == poly) G[i][i] = 1; }
    if (B == hats) for (int i = 0; i < q; i++) { G[i][i] += 1. / 3 / q; G[i + 1][i + 1] += 1. / 3 / q; G[i][i + 1] += 1. / 6 / q; G[i + 1][i] += 1. / 6 / q; }
    for (int i = 0; i < K; i++) { double d = G[i][i]; for (auto &v : G[i]) v /= d; for (int j = 0; j < K; j++) if (j != i) { double e = G[j][i]; if (e) for (int l = 0; l < 2 * K; l++) G[j][l] -= e * G[i][l]; } }
    for (auto &r : G) I.push_back(V(r.begin() + K, r.end()));
  }
  V c(K, 0), a(K, 0), b(K); double diag = 0;
  for (double y : X) {
    B(y, q, &b[0]); for (int i = 0; i < K; i++) c[i] += b[i];
    if (B == hats) { int i = min(q - 1, (int)(y * q)); diag += b[i] * b[i] * I[i][i] + 2 * b[i] * b[i + 1] * I[i][i + 1] + b[i + 1] * b[i + 1] * I[i + 1][i + 1]; } else for (double v : b) diag += v * v;
  }
  double sq = 0, nn = X.size();
  for (int i = 0; i < K; i++) { for (int j = 0; j < K; j++) a[i] += I[i][j] * c[j]; sq += a[i] * c[i]; a[i] /= nn; }
  sc = sq / nn / nn - 2 / (nn * (nn - 1)) * (sq - diag);
  V g(M + 1); for (int i = 0; i <= M; i++) { B((double)i / M, q, &b[0]); for (int j = 0; j < K; j++) g[i] += a[j] * b[j]; }
  return g;
}
V kernel(const V &X) {  // Gaussian, reflected, bandwidth by cross-validation; counts in 1024 cells
  const int m = 1024; V c(m, 0), best; double sb = 1e300, nn = X.size(); for (double y : X) c[min(m - 1, (int)(y * m))]++;
  for (double h = .5; h > 2.5 / m; h /= 1.3) {
    int w = ceil(5 * h * m); V k(w + 1), g(m, 0); for (int i = 0; i <= w; i++) k[i] = exp(-.5 * pow(i / (h * m), 2)) / (h * sqrt(2 * pi));
    double diag = 0;
    for (int j = 0; j < m; j++) if (c[j]) for (int i = -w; i <= w; i++) { int a = ((j + i) % (2 * m) + 2 * m) % (2 * m); if (a >= m) a = 2 * m - 1 - a; g[a] += c[j] * k[abs(i)]; if (a == j) diag += c[j] * k[abs(i)]; }
    double sq = 0, cr = 0; for (int i = 0; i < m; i++) { sq += g[i] * g[i] / m; cr += g[i] * c[i]; }
    double s = sq / nn / nn - 2 / (nn * (nn - 1)) * (cr - diag); if (s < sb) { sb = s; best = g; }
  }
  V g(M + 1); for (int i = 0; i <= M; i++) { double y = (double)i / M * m - .5; int a = max(0, min(m - 2, (int)floor(y))); double u = max(0., min(1., y - a)); g[i] = ((1 - u) * best[a] + u * best[a + 1]) / nn; }
  return g;
}
int main(int, char **v) {
  n = atoi(v[1]); den = atoi(v[2]); int R = atoi(v[3]), g = atoi(v[5]); char mode = v[6][0];
  mt19937_64 r(atoi(v[4])); uniform_real_distribution<double> U(0, 1);
  map<string, array<double, 5>> out; vector<string> names; double z = pow(n, 2. / 3);
  auto rec = [&](string s, double l, double o) { if (!out.count(s)) { names.push_back(s); out[s] = {}; } auto &a = out[s]; l *= z; o *= z; a[0]++; a[1] += l; a[2] += l * l; a[3] += l - o; a[4] += (l - o) * (l - o); };
  for (int q = 0; q < R; q++) {
    int T = mode == 'p' ? poisson_distribution<int>(n)(r) : n; V all(max(T, n));
    for (auto &y : all) { double u = U(r), a = 0, b = 1; for (int i = 0; i < 45; i++) { double m = (a + b) / 2; (F(m) < u ? a : b) = m; } y = (a + b) / 2; }
    auto nodes = [&](V X) {
      sort(X.begin(), X.end()); x.clear(); N.clear(); int G = g > 0 ? max(g * n, 400) : -g * cbrt(n); size_t i = 0;
      for (int j = 0; j <= G; j++) {
        double t = (double)j / G;
        while (i < X.size() && X[i] < t) { if (g > 0) { x.push_back(X[i]); N.push_back((double)i / n); x.push_back(X[i]); N.push_back((i + 1.) / n); } i++; }
        x.push_back(t); N.push_back((double)i / n);
      }
    };
    V X(all.begin(), all.begin() + n); nodes(X);
    auto FS = [&](V &A, V &B) { A.clear(); B.clear(); for (double y : x) { A.push_back(F(y)); B.push_back(S(y)); } };
    V A, B; FS(A, B); double o = pick(A, B, A, B); rec("oracle", o, o);
    if (mode == 'p') { nodes(V(all.begin(), all.begin() + T)); FS(A, B); rec("poisson", pick(A, B, A, B), o); continue; }
    V gs, gp, l1; double bs = 1e300, bp = 1e300, sc;
    for (int k = 1; (double)k * k * k <= n; k *= 2) { V h = fit(X, k, hats, sc); if (sc < bs) { bs = sc; gs = h; } }
    for (int k = 1; k <= 20; k++) { V h = fit(X, k, poly, sc); if (k == 1) l1 = h; if (sc < bp) { bp = sc; gp = h; } }
    V gk = kernel(X);
    rec("spline", rule(gs, 1, A, B), o); rec("spline*1.25", rule(gs, 1.25, A, B), o); rec("spline*1.5", rule(gs, 1.5, A, B), o);
    rec("poly", rule(gp, 1, A, B), o); rec("poly*1.25", rule(gp, 1.25, A, B), o);
    rec("kernel", rule(gk, 1, A, B), o); rec("kernel*1.25", rule(gk, 1.25, A, B), o);
    if (!den) { rec("line", rule(l1, 1, A, B), o); rec("line*1.25", rule(l1, 1.25, A, B), o); }
    double be = 1e300, le = 0;  // equal bins by cross-validation
    for (int m = 1; m <= 6 * cbrt(n) + 5 * (den == 3) * cbrt(n); m++) {
      vector<int> c(m, 0); for (double y : X) c[min(m - 1, (int)(y * m))]++;
      double s2 = 0, l = S(1) - S(0); for (int i = 0; i < m; i++) { double p = (double)c[i] / n; s2 += m * p * p; l += m * p * (p - 2 * (F((i + 1.) / m) - F((double)i / m))); }
      double s = -s2 + 2. / (n - 1) * (m - s2); if (s < be) { be = s; le = l; }
    }
    rec("equal cv", le, o);
  }
  for (auto &s : names) { auto &a = out[s]; double m = a[1] / a[0], d = a[3] / a[0]; printf("%d %d %-12s %g %.5f %.5f %.5f %.5f\n", n, den, s.c_str(), a[0], m, sqrt(a[2] / a[0] - m * m), d, sqrt(max(0., a[4] / a[0] - d * d))); }
}
