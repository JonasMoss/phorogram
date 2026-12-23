// Test of the local law (Proposition 4 of notes/phi-law-finite.md): what one knot loses when it must
// leave the odd points of the fine mesh, and whether these losses add up to V(coarse) - V(fine).
//
// Fine mesh: delta = 1/(2r). Coarse mesh: even points. Cost: sum of L^3/12 + (dW)^2/L + e delta/L, with
// the same penalty on both meshes and no tax. All minima are exact.
// For each path of length T:
//   V0, Vh, V1: minimum if no window, each window with probability 1/2, every window is coarse.
//               A window has N fine cells. In a coarse window the odd points are forbidden.
//   G: sum over the windows c of V({c}) - V0, everything reoptimized (this is f'(0)).
//   fine chain, each knot: loss = least cost of an even place (or no knot) between the two
//               neighbours, minus the old cost. All other knots are fixed.
//   coarse chain, each knot: gain = old cost minus the least cost over all places (or no knot)
//               between the two neighbours. All other knots are fixed.
// Everything is counted for knots at distance > 3 from the ends, V and G on all of [0,T].
// Usage: gain r T paths seed e N [check]
// stdout: P path V0 Vh V1 G beta0 betah beta1  (V, G, beta divided by T)
//         K path chain unit class number sum|kink| sum(loss or gain) sum(V({c})-V0)   (divided by T-6)
//   The last number is 0 for chain 1. For chain 0 the loss of a window is given to its knot with the
//   shortest bin (two knots in one window have a bin shorter than the window).
//   chain 0 fine, 1 coarse. n = shorter bin. unit 0: n/sqrt(delta), 1: n/delta, 2: n|kink|/sqrt(delta).
//   class k: value in [2^k, 2^(k+1)); class 0 contains all below 2, class 9 all above.
// Compile: g++ -O3 -march=native -o gain gain.cpp
#define main chain_main
#include "chain.cpp"
#undef main
struct Rest : Mesh {
  using Mesh::Mesh;
  void solve(const vector<char>& bad) {          // Mesh::solve with forbidden points
    put(0); int K = mv.size()-1, s = S*(K+1);
    for (int j = 1; j <= M; j++) {
      if (bad[j]) { V[j] = 1e300; p[j] = p[j-1]; continue; }
      best = 1e300; arg = p[j-1]; leaf(j, p[j-1]); if (!bad[j-1]) leaf(j, j-1);
      for (int b = (j-1)>>s; b >= 0; b--) {
        double L0 = max(1, j-((b+1)<<s)+1)*h;
        if (L0*L0*L0/12 >= best) break;
        visit(j, K, b);
        if (L0 > 8) break;
      }
      V[j] = best; p[j] = arg; put(j);
    }
  }
};
vector<int> knots(const Mesh& D) { vector<int> k; for (int j = D.M; j > 0; j = D.p[j]) k.push_back(j); k.push_back(0); reverse(k.begin(), k.end()); return k; }
int main(int c, char** v) {
  if (c < 7) { fprintf(stderr, "usage\n"); return 1; }
  int r = atoi(v[1]), T = atoi(v[2]), P = atoi(v[3]), seed = atoi(v[4]); double e = atof(v[5]); int N = atoi(v[6]);
  int R = 2*r, M = R*T; double h = 1.0/R, sd = sqrt(h);
  for (int q = 0; q < P; q++) {
    mt19937_64 g(1000003ull*seed+q); normal_distribution<double> Z; uniform_real_distribution<double> U01;
    vector<double> W(M+1, 0), Wr(M+1), Wc(r*T+1);
    for (int i = 1; i <= M; i++) W[i] = W[i-1]+sd*Z(g);
    for (int i = 0; i <= M; i++) Wr[i] = W[M-i];
    for (int i = 0; i <= r*T; i++) Wc[i] = W[2*i];
    auto cost = [&](int i, int j) { double L = (j-i)*h, d = W[j]-W[i]; return L*L*L/12+(d*d+e*h)/L; };
    Mesh F(W, R, e), B(Wr, R, e), C(Wc, r, e/2); F.solve(); B.solve(); C.solve();   // penalty e h in all
    vector<char> bad(M+1, 0); for (int w = 0; w*N < M; w++) if (U01(g) < .5) for (int i = w*N+1; i < min(M, (w+1)*N); i += 2) bad[i] = 1;
    Rest H(W, R, e); H.solve(bad);
    double V0 = F.V[M];
    vector<int> k[2] = {knots(F), knots(C)}, kh = knots(H); for (int& x : k[1]) x *= 2;
    auto tv = [&](const vector<int>& k) { double s = 0, o = 0; for (size_t i = 0; i+1 < k.size(); i++) {
      double t = (W[k[i+1]]-W[k[i]])/((k[i+1]-k[i])*h); if (i) s += fabs(t-o); o = t; } return s/T; };
    // reoptimized loss of single windows
    double G = 0; vector<double> re(k[0].size(), 0);
    for (size_t i = 1; i+1 < k[0].size();) {
      int w = k[0][i]/N, a = w*N, b = min(M, a+N); size_t l = i; bool odd = false;
      vector<int> z = k[0];
      for (; l+1 < z.size() && z[l] < b; l++) odd |= z[l]&1;
      if (!odd) { i = max(l, i+1); continue; }
      double up = V0;                             // a chain for {c}: move the odd knots one after the other
      for (size_t t = i; t < l; t++) if (z[t]&1) {
        int x = z[t-1], y = z[t+1], m = -1; double bc = 1e300;
        for (int u = x+1; u < y; u++) if (!(u&1)) { double f = cost(x, u)+cost(u, y); if (f < bc) bc = f, m = u; }
        if (m < 0) { up = 1e300; break; }
        up += bc-cost(x, z[t])-cost(z[t], y); z[t] = m;
      }
      if (up > 1e200) up = V0+1;
      double lim = up+1e-12; vector<int> A, I, E;   // points left of c, even inside, right of c, that can matter
      for (int j = max(0, a-8*R); j <= min(M, b+8*R); j++) if (F.V[j]+B.V[M-j] < lim) {
        if (j <= a) A.push_back(j); else if (j >= b) E.push_back(j); else if (!(j&1)) I.push_back(j); }
      vector<double> f(I.size(), 1e300); double bst = up;
      for (size_t t = 0; t < I.size(); t++) {
        for (int x : A) f[t] = min(f[t], F.V[x]+cost(x, I[t]));
        for (size_t u = 0; u < t; u++) f[t] = min(f[t], f[u]+cost(I[u], I[t]));
        for (int y : E) bst = min(bst, f[t]+cost(I[t], y)+B.V[M-y]);
      }
      for (int x : A) for (int y : E) if (x < y) bst = min(bst, F.V[x]+cost(x, y)+B.V[M-y]);
      if (c > 7) { vector<char> bb(M+1, 0); for (int u = a+1; u < b; u += 2) bb[u] = 1; Rest X(W, R, e); X.solve(bb);
        fprintf(stderr, "check window %d: %.12f %.12f difference %g\n", w, bst-V0, X.V[M]-V0, bst-X.V[M]); }
      G += bst-V0; size_t o = i; int nb = 1<<30;
      for (size_t t = i; t < l; t++) { int u = min(k[0][t]-k[0][t-1], k[0][t+1]-k[0][t]); if (u < nb) nb = u, o = t; }
      re[o] = bst-V0; i = l;
    }
    printf("P %d %.9f %.9f %.9f %.9f %.6f %.6f %.6f\n", q, V0/T, H.V[M]/T, C.V[r*T]/T, G/T, tv(k[0]), tv(kh), tv(k[1]));
    for (int s = 0; s < 2; s++) {
      double cnt[3][10] = {}, kin[3][10] = {}, los[3][10] = {}, reo[3][10] = {}; auto& z = k[s];
      for (size_t i = 1; i+1 < z.size(); i++) if (z[i] > 3*R && z[i] < M-3*R) {
        int x = z[i-1], p = z[i], y = z[i+1]; double old = cost(x, p)+cost(p, y), bc = cost(x, y);
        for (int u = x+1; u < y; u++) if (s || !(u&1)) bc = min(bc, cost(x, u)+cost(u, y));
        double l = s ? max(0.0, old-bc) : (p&1 ? max(0.0, bc-old) : 0);
        double ka = fabs((W[y]-W[p])/((y-p)*h)-(W[p]-W[x])/((p-x)*h)), n = min(p-x, y-p);
        double val[3] = {n*h/sd, n, n*h*ka/sd};
        for (int u = 0; u < 3; u++) { int m = val[u] < 2 ? 0 : min(9, (int)floor(log2(val[u]))); cnt[u][m]++; kin[u][m] += ka; los[u][m] += l; if (!s) reo[u][m] += re[i]; }
      }
      for (int u = 0; u < 3; u++) for (int m = 0; m < 10; m++)
        printf("K %d %d %d %d %.6f %.7f %.9f %.9f\n", q, s, u, m, cnt[u][m]/(T-6), kin[u][m]/(T-6), los[u][m]/(T-6), reo[u][m]/(T-6));
    }
    fflush(stdout);
  }
}
