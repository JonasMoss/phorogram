// Optimal chains of the Brownian model on fine meshes, and their clusters of knots.
// Cost of a bin of length L: L^3/12 + (dW)^2/L + (e/r)/L, knots on a mesh with r points per unit
// length, both ends of [0,T] are knots. The minimum is exact: a branch and bound over the last
// knot, with blocks of 8, 64, 512, ... mesh points. e > 0 is the penalty of notes/phi-law-finite.md
// (delta = 1/r here; the tax for steps above 8 standard deviations never occurs in practice).
// The same path is used on the meshes r, r/2, ..., rmin.
//
// Usage: chain r rmin T paths seed e file
// stdout, one line for each path and mesh: V path r e cost/T bins/T variation/T M_2 ... M_8
//   M_k: sum of |kink| over the knots with a bin shorter than 2^-k, divided by T.
// file, one line for each cluster: r path rho size netkink knots left right
//   A cluster at threshold rho is a maximal run of knots with bins shorter than rho between them.
//   left, right: fraction of the mesh points above the chord of the outer bin, at distances in
//   (max(size, 4/r), rho/2] from the cluster. Clusters within 3 of the ends of [0,T] are left out.
//   Clusters larger than 1/4 are left out.
// Compile: g++ -O3 -march=native -o chain chain.cpp
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
#include <vector>
using namespace std;
struct Mesh {
  int r, M; double h, pen; const vector<double>& W;
  vector<double> V; vector<int> p;
  vector<vector<double>> mv, lo, hi;            // block minima of V, range of W
  double best; int arg; long long work = 0;
  static const int S = 3;                       // block sizes 2^(S*(k+1))
  Mesh(const vector<double>& W_, int r_, double e) : r(r_), M(W_.size()-1), h(1.0/r_), pen(e/r_), W(W_) {
    V.assign(M+1, 0); p.assign(M+1, 0);
    for (int s = S; (1<<s) <= max(8, 2*r); s += S) {
      int n = (M>>s)+1; mv.emplace_back(n, 1e300); lo.emplace_back(n, 1e300); hi.emplace_back(n, -1e300);
    }
  }
  void put(int i) {
    int s = S;
    for (size_t k = 0; k < mv.size(); k++, s += S) {
      int b = i>>s; mv[k][b] = min(mv[k][b], V[i]); lo[k][b] = min(lo[k][b], W[i]); hi[k][b] = max(hi[k][b], W[i]);
    }
  }
  void leaf(int j, int i) { double L = (j-i)*h, d = W[j]-W[i], c = V[i]+L*L*L/12+(d*d+pen)/L; work++;
    if (c < best) { best = c; arg = i; } }
  // all i in block b of level k with i < j
  void visit(int j, int k, int b) {
    int s = S*(k+1), a = b<<s, z = min(j, a+(1<<s));
    if (a >= j) return;
    double L0 = (j-z+1)*h, L1 = (j-a)*h, d = max(0.0, max(W[j]-hi[k][b], lo[k][b]-W[j]));
    work++;
    if (mv[k][b]+L0*L0*L0/12+(d*d+pen)/L1 >= best) return;
    if (k == 0) { for (int i = z-1; i >= a; i--) leaf(j, i); return; }
    for (int c = (z-1)>>(s-S); c >= (a>>(s-S)); c--) visit(j, k-1, c);
  }
  void solve() {
    put(0); int K = mv.size()-1, s = S*(K+1);
    for (int j = 1; j <= M; j++) {
      best = 1e300; arg = j-1; leaf(j, j-1); leaf(j, p[j-1]);
      for (int b = (j-1)>>s; b >= 0; b--) {
        double L0 = max(1, j-((b+1)<<s)+1)*h;
        if (L0*L0*L0/12 + 0 >= best - 0) break;   // V >= 0
        visit(j, K, b);
        if (L0 > 8) break;                         // bins longer than 8 lose against two halves
      }
      V[j] = best; p[j] = arg; put(j);
    }
  }
};
int main(int c, char** v) {
  if (c < 8) { fprintf(stderr, "usage\n"); return 1; }
  int r = atoi(v[1]), rmin = atoi(v[2]), T = atoi(v[3]), P = atoi(v[4]), seed = atoi(v[5]); double e = atof(v[6]);
  FILE* f = fopen(v[7], "w");
  const double R[] = {0.1, 0.2, 0.4};
  for (int q = 0; q < P; q++) {
    mt19937_64 g(1000003ull*seed+q); normal_distribution<double> N;
    vector<double> W0(r*T+1, 0); for (int i = 1; i <= r*T; i++) W0[i] = W0[i-1]+sqrt(1.0/r)*N(g);
    for (int m = r; m >= rmin; m /= 2) {
      int st = r/m; vector<double> W(m*T+1); for (int i = 0; i <= m*T; i++) W[i] = W0[i*st];
      Mesh D(W, m, e); D.solve();
      if (c > 8) {                                 // compare with the plain program
        vector<double> U(m*T+1, 0); double x = 0;
        for (int j = 1; j <= m*T; j++) { double b = 1e300; for (int i = max(0, j-8*m); i < j; i++) {
          double L = (j-i)/(double)m, d = W[j]-W[i]; b = min(b, U[i]+L*L*L/12+(d*d+e/m)/L); } U[j] = b; x = max(x, fabs(b-D.V[j])); }
        fprintf(stderr, "check r %d largest difference %g work per point %.1f\n", m, x, D.work/(double)(m*T));
      }
      vector<int> k; for (int j = m*T; j > 0; j = D.p[j]) k.push_back(j); k.push_back(0); reverse(k.begin(), k.end());
      int n = k.size(); vector<double> s(n-1); double tv = 0, sh[9] = {0};
      for (int i = 0; i+1 < n; i++) { s[i] = (W[k[i+1]]-W[k[i]])*m/(k[i+1]-k[i]); if (i) {
        double a = fabs(s[i]-s[i-1]), b = min(k[i+1]-k[i], k[i]-k[i-1])/(double)m; tv += a;
        for (int u = 2; u <= 8; u++) if (b < pow(2., -u)) sh[u] += a; } }
      double F = D.V[m*T]; printf("V %d %d %g %.8f %.5f %.6f", q, m, e, F/T, (n-1)/(double)T, tv/T);
      for (int u = 2; u <= 8; u++) printf(" %.6f", sh[u]/T);
      printf("\n");
      for (double rho : R) for (int i = 1; i+1 < n;) {
        int l = i; while (l+2 < n && k[l+1]-k[l] < rho*m) l++;
        // knots i..l; the bins i-1 and l are the outer bins
        if (k[i]-k[i-1] >= rho*m && k[l+1]-k[l] >= rho*m && k[i] > 3*m && k[l] < (T-3)*m && k[l]-k[i] <= 0.25*m) {
          int d = k[l]-k[i], a = max(d, 4)+1, z = (int)(rho*m/2); double x = 0, y = 0;
          for (int u = a; u <= z; u++) { x += W[k[i]-u] > W[k[i]]-u*s[i-1]/m; y += W[k[l]+u] > W[k[l]]+u*s[l]/m; }
          int w = max(1, z-a+1);
          fprintf(f, "%d %d %g %.7f %.6f %d %.4f %.4f\n", m, q, rho, d/(double)m, s[l]-s[i-1], l-i+1, x/w, y/w);
        }
        i = l+1;
      }
    }
    fflush(stdout);
  }
  fclose(f);
}
