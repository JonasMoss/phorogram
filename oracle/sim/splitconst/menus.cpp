// Extra cost of oracles with a few split fractions over free knots, on common paths.
// A Brownian path of length L is sampled on a mesh of `per` points per unit and is
// also read on the coarser meshes per/2, ..., per/2^(levels-1). For each menu all mesh
// intervals are solved by dynamic programming. A cut is the mesh point nearest to
// l+p(r-l), at least one cell from each end. For lengths 1,2,4,...,L the cost per unit
// length is compared with the best free knots (bins at most 10) on the same intervals,
// which start at multiples of a quarter of their length. Both have the same ends, so
// the cost of the two forced end knots cancels.
// Usage: menus per levels L reps seed [menu ...]
// Output: mesh seed menu length cost cost-minus-free
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <string>
#include <vector>
using namespace std;
struct Menu { string name; vector<double> p; };
int main(int c, char** v) {
  int per0 = atoi(v[1]), levels = atoi(v[2]), L = atoi(v[3]), reps = atoi(v[4]);
  unsigned seed = atoi(v[5]);
  vector<Menu> M;
  for (int i = 6; i < c; i++) { string s = v[i]; Menu m; m.name = s;
    if (s[0] == 'e') { int q = atoi(s.c_str() + 1); for (int j = 1; j <= q; j++) m.p.push_back(j / (q + 1.)); }
    else for (size_t a = 0; a < s.size();) { size_t b = s.find('-', a); if (b == string::npos) b = s.size();
      m.p.push_back(atof(s.substr(a, b - a).c_str()) / 100); a = b + 1; }
    M.push_back(m); }
  mt19937_64 g(seed); normal_distribution<double> Z;
  int N0 = per0 * L; vector<float> tab((size_t)N0 * (N0 + 1) / 2 + N0 + 1); vector<double> B0(N0 + 1);
  for (int r = 0; r < reps; r++) {
    for (int i = 1; i <= N0; i++) B0[i] = B0[i-1] + Z(g) / sqrt(per0);
    for (int lev = 0; lev < levels; lev++) {
      int per = per0 >> lev, N = per * L; vector<float> B(N + 1);
      for (int i = 0; i <= N; i++) B[i] = B0[(size_t)i << lev];
      vector<float*> V(N + 1); { float* p = tab.data(); for (int l = 1; l <= N; l++) { V[l] = p; p += N - l + 1; } }
      vector<pair<int, vector<float>>> fr;
      for (int l = per; l <= N; l *= 2) { vector<float> o; int H = min(l, 10 * per);
        vector<float> W(H + 1), K(H + 1); for (int h = 1; h <= H; h++) { float x = float(h) / per; W[h] = x*x*x/12; K[h] = 1/x; }
        for (int s = 0; s + l <= N; s += max(1, l / 4)) { vector<float> F(l + 1); const float* b = &B[s];
          for (int j = 1; j <= l; j++) { float m = 1e30f; int a = max(0, j - H); float bj = b[j]; const float *f = F.data(), *w = W.data() + j, *k = K.data() + j;
            for (int i = a; i < j; i++) { float d = bj - b[i], t = f[i] + w[-i] + d*d*k[-i]; m = t < m ? t : m; } F[j] = m; }
          o.push_back(F[l]); }
        fr.push_back({l, o}); }
      for (auto& m : M) {
        for (int l = 1; l <= N; l++) {
          float h = float(l) / per, a = h*h*h/12, k = 1/h; float* o = V[l]; int n = N - l + 1; const float *b0 = B.data(), *b1 = b0 + l;
          for (int i = 0; i < n; i++) { float d = b1[i] - b0[i]; o[i] = a + d*d*k; }
          if (l < 2) continue; int last = -1;
          for (double p : m.p) { int x = min(l - 1, max(1, (int)floor(p * l + .5 + 1e-9))); if (x == last) continue; last = x;
            const float *u = V[x], *w = V[l-x] + x;
            for (int i = 0; i < n; i++) { float t = u[i] + w[i]; o[i] = t < o[i] ? t : o[i]; } }
        }
        for (auto& e : fr) { int l = e.first; double t = 0, x = 0; int n = N - l + 1; for (int i = 0; i < n; i++) t += V[l][i];
          for (size_t s = 0; s < e.second.size(); s++) x += V[l][s * max(1, l / 4)] - e.second[s];
          printf("%d %u %s %d %.7f %.7f\n", per, seed, m.name.c_str(), l / per, t / n / l * per, x / e.second.size() / l * per); }
      }
    }
  }
}
