// The least loss of a histogram at a finite n, for f = 1/2 + x on [0,1].
// Edges may lie just before or after an observation, or on a grid of g*n points. Exact dynamic program over these edges.
// Usage: oracle n samples g seed. Prints one line: n, g, samples, mean and sd of the loss, mean number of bins.
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>
using namespace std;
int main(int, char **v) {
  int n = atoi(v[1]), R = atoi(v[2]), g = atoi(v[3]);
  mt19937_64 r(atoi(v[4]));
  uniform_real_distribution<double> U(0, 1);
  double s = 0, s2 = 0, sb = 0;
  for (int q = 0; q < R; q++) {
    vector<double> X(n), x, F, S, N, L;
    for (auto &t : X) t = -.5 + sqrt(.25 + 2 * U(r));
    sort(X.begin(), X.end());
    auto add = [&](double t, int i) {
      x.push_back(t); F.push_back(.5 * t + .5 * t * t); S.push_back(pow(.5 + t, 3) / 3); N.push_back((double)i / n);
    };
    int G = max(g * n, 200), i = 0;
    for (int j = 0; j <= G; j++) {
      double t = (double)j / G;
      while (i < n && X[i] < t) { add(X[i], i); add(X[i], i + 1); i++; }
      add(t, i);
    }
    int m = x.size();
    vector<int> k(m, 0);
    L.assign(m, 0);
    for (int j = 1; j < m; j++) {
      double best = 1e9; int a = 0;
      for (int l = j - 1; l >= 0; l--) {
        double h = x[j] - x[l];
        if (h <= 0) continue;
        if (h * h * h / 12 > best) break; // the bias alone is too large
        double p = F[j] - F[l], P = N[j] - N[l], t = L[l] + S[j] - S[l] - (2 * P * p - P * P) / h;
        if (t < best) { best = t; a = l; }
      }
      L[j] = best; k[j] = k[a] + 1;
    }
    s += L[m - 1]; s2 += L[m - 1] * L[m - 1]; sb += k[m - 1];
  }
  double M = s / R;
  printf("%d %d %d %.8g %.8g %.3f\n", n, g, R, M, sqrt(s2 / R - M * M), sb / R);
}
