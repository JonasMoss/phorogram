// Can one histogram be nearly the best one for two slopes?
// Local model: data r t dt + dW on a lattice, true slope r = 1 or 0. For a partition with bins of length h
//   K_s = sum (dW)^2/h + r(2s-r) h^3/12 - 2(s-r) int (W - chord),
// which is affine in s, and K_r is the loss. V(s) = min K_s over partitions with bins <= cap.
// For every partition H and all s, t:  [K_s(H)-V(s)] + [K_t(H)-V(t)] >= 2V((s+t)/2)-V(s)-V(t),
// with equality for the best H at (s+t)/2.
// Usage: gap mesh length cap seed r.  Prints per unit of length: t, K_r(H_t)-V(r), the bound, V(r).
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <random>
#include <vector>
using namespace std;
int main(int c, char** v) {
  int M = atoi(v[1]), T = atoi(v[2]), cap = atoi(v[3]) * M, n = T * M;
  mt19937_64 g(atoi(v[4]));
  double r = atof(v[5]);
  normal_distribution<double> z(0, sqrt(1.0 / M));
  double d = 1.0 / M;
  vector<double> W(n + 1), A(n + 1);              // path and its integral (trapezoid)
  for (int i = 1; i <= n; i++) { W[i] = W[i-1] + z(g); A[i] = A[i-1] + d * (W[i] + W[i-1]) / 2; }
  auto bin = [&](int i, int j, double s) {
    double h = (j - i) * d, D = W[j] - W[i];
    return D * D / h + r * (2 * s - r) * h * h * h / 12 - 2 * (s - r) * (A[j] - A[i] - h * (W[i] + W[j]) / 2);
  };
  auto best = [&](double s, double* loss) {
    vector<double> V(n + 1, 1e300); vector<int> P(n + 1); V[0] = 0;
    for (int j = 1; j <= n; j++)
      for (int i = max(0, j - cap); i < j; i++) {
        double x = V[i] + bin(i, j, s);
        if (x < V[j]) { V[j] = x; P[j] = i; }
      }
    if (loss) { *loss = 0; for (int j = n; j; j = P[j]) *loss += bin(P[j], j, r); }
    return V[n];
  };
  double V1 = best(r, 0);
  vector<double> ts = r ? vector<double>{0.5, 0.75, 0.9, 1.1, 1.25, 1.5, 2, 3} : vector<double>{1};
  for (double t : ts) {
    double L, Vt = best(t, &L), Vm = best((r + t) / 2, 0);
    printf("%g %.6f %.6f %.6f\n", t, (L - V1) / T, (2 * Vm - V1 - Vt) / T, V1 / T);
  }
}
