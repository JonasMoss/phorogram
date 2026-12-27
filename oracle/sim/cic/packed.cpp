// Loss per unit length of penalised least squares for dS = x dx + dW on [0,T],
// least width 1, ordinary price p per bin of either sign, cuts on a mesh 1/m.
// Equal bins of width 1 have loss 13/12, the limit of price -infinity.
// g++ -std=c++17 -O3 oracle/sim/cic/packed.cpp -o /tmp/packed && /tmp/packed
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <random>
#include <vector>
using V = std::vector<double>;
int main() {
  const int T = 240;
  printf("mesh  price  bins/length  loss   se      loss-13/12\n");
  for (int m : {4, 8, 16}) for (double p : {-80., -40., -20., -10., -5., -2., 0., .5, 1., 2., 3., 4., 6., 9.}) {
    std::mt19937_64 rng(7);  // same paths at every price
    std::normal_distribution<double> gauss;
    const int G = T * m, longest = 14 * m, reps = m == 16 ? 60 : 150;
    V W(G + 1), A(G + 1), best(G + 1), loss(G + 1), count(G + 1);
    double s = 0, s2 = 0, k = 0;
    for (int r = 0; r < reps; r++) {
      for (int i = 1; i <= G; i++) {
        double d = gauss(rng) / std::sqrt(m);
        W[i] = W[i - 1] + d;
        A[i] = A[i - 1] + (i - .5) / m * d;
      }
      for (int j = 1; j <= G; j++) {
        best[j] = 1e18;
        for (int L = m; L <= std::min(j, longest); L++) {
          int i = j - L;
          if (best[i] > 1e17) continue;
          double l = double(L) / m, u = W[j] - W[i], B = l * l * l / 12, N = u * u / l;
          double X = A[j] - A[i] - (i + j) * .5 / m * u, v = best[i] + B - N + 2 * X + p;
          if (v < best[j]) best[j] = v, loss[j] = loss[i] + B + N, count[j] = count[i] + 1;
        }
      }
      double x = loss[G] / T;
      s += x, s2 += x * x, k += count[G] / T;
    }
    s /= reps, s2 /= reps, k /= reps;
    printf("1/%-3d %5.1f  %.4f       %.3f  %.3f  %6.3f\n", m, p, k, s, std::sqrt((s2 - s * s) / (reps - 1)), s - 13. / 12);
  }
}
