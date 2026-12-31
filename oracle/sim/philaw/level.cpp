// Test of 9.10 and of window_sums in notes/phi-law-finite.md: the kinks counted by the levels of
// the windows, 2 sum_c J_c, against beta(S) l, and the sums of the changes G_c against 4 gamma_2 sqrt(delta) sum_c J_c.
//
// Definitions: lean/PhiFinite/LevelDefs.lean and LossDefs.lean, without the tax (a step above 8 is practically never met).
// delta = 1/R. S is empty (T empty, all windows fine) or all odd points (T full).
// For each window c = [a, a+N delta] and one path, the integral over u from s of 1{lev_u < high} is
// (k-s)^+, where k is the kink of the least line at the height high, and 0 if no line is below a_c there.
// The cost of a line is a sum of a function of the left and of the right outer knot. Each is minimized by a
// branch and bound over the table of optimal costs. Both signs of the kinks are taken: high and low point.
// So "J" below is J_c for W plus J_c for -W, with the mean 2 J_c.
// Four versions of the lines (the least one with a positive kink counts):
//   0: exact cost of the chain with its knot at the highest (lowest) point itself, outer bins at least 2 sqrt(delta).
//   1, 2, 3: literal, as in lineCost: knot at the place a, cost linear in the height x, outer bins at least
//      rho/2 = 0.1, 0.2, 0.4. This cost is lower than the exact one by delta x^2 (1/L + 1/L').
// Usage: level R T paths seed e versions [file]     (versions: 4, or 1 for version 0 only)
// stdout: J path S N version class s sum_J    class: shorter bin at least 8r = 8 sqrt(delta), ..., or at least 0.1, 0.2, 0.4
//         K path S N class s all open         sum of (|k|-s)^+ over the knots, and over those not at a multiple of N
//         G path S N sum_G                    sum over c of V(S u c) - V(S \ c)
// Sums are over windows and knots with place in [3,T-3), divided by T-6. For T < 8 all windows are used. Bins are at most 8.
// file (tiny cases): the path, and for each window a_c, G, and J with s = 0 for all versions and both signs.
// Compile: g++ -O3 -march=native -o level level.cpp
#define main chain_main
#include "chain.cpp"
#undef main
vector<int> knots(const Mesh& D) { vector<int> k; for (int j = D.M; j > 0; j = D.p[j]) k.push_back(j); k.push_back(0); reverse(k.begin(), k.end()); return k; }
struct Q {                                        // min over i <= imax of V[i] + bin from i to the place x, height y
  const Mesh& D; double x, y, dH, Lmin; int imax; double best; int arg = -1;
  double bound(double m, double lo, double hi, int a, int z) const {
    double L0 = max((x-z)*D.h, Lmin), L1 = (x-a)*D.h, d = max(0.0, max(y-hi, lo-y));
    return m+L0*L0*L0/12+(d*d+D.pen)/L1-dH/L0; }
  void visit(int k, int b) {
    int S = Mesh::S, s = S*(k+1), a = b<<s, z = min(imax, a+(1<<s)-1); if (a > imax) return;
    if ((x-a)*D.h < Lmin || bound(D.mv[k][b], D.lo[k][b], D.hi[k][b], a, z) >= best) return;
    if (k == 0) { for (int i = z; i >= a; i--) { double L = (x-i)*D.h, d = y-D.W[i]; if (L < Lmin-1e-12) continue;
      double c = D.V[i]+L*L*L/12+(d*d-dH+D.pen)/L; if (c < best) best = c, arg = i; } return; }
    for (int c = z>>(s-S); c >= (a>>(s-S)); c--) visit(k-1, c);
  }
  double run() { int S = Mesh::S, K = D.mv.size()-1, s = S*(K+1);
    for (int b = imax>>s; b >= 0; b--) { double L0 = max((x-min(imax, ((b+1)<<s)-1))*D.h, Lmin);
      if (L0*L0*L0/12-dH/L0 >= best || L0 > 8) break; visit(K, b); }
    return best; }
};
int main(int c, char** v) {
  if (c < 7) { fprintf(stderr, "usage\n"); return 1; }
  int R = atoi(v[1]), T = atoi(v[2]), P = atoi(v[3]), seed = atoi(v[4]); double e = atof(v[5]); int nv = atoi(v[6]);
  int r = R/2, M = R*T; double h = 1.0/R, sd = sqrt(h); FILE* f = c > 7 ? fopen(v[7], "w") : 0;
  const double SS[3] = {0, 0.1, 0.2}; const int NN[3] = {4, 16, 64};
  const char* CN[7] = {"0", "8r", "16r", "32r", "0.1", "0.2", "0.4"}; const double BL[3] = {0.1, 0.2, 0.4};
  auto cls = [&](double n, int u) { return n >= (u < 4 ? (u ? 4*(1<<u)*sd : 0) : BL[u-4]-1e-12); };
  int from = T < 8 ? 0 : 3*R, to = T < 8 ? M : M-3*R; double norm = (to-from)*h;
  for (int q = 0; q < P; q++) {
    mt19937_64 g(1000003ull*seed+q); normal_distribution<double> Z;
    vector<double> W(M+1, 0), Wr(M+1), Wc(M/2+1), Wcr(M/2+1);
    for (int i = 1; i <= M; i++) W[i] = W[i-1]+sd*Z(g);
    for (int i = 0; i <= M; i++) Wr[i] = W[M-i];
    for (int i = 0; i <= M/2; i++) Wc[i] = W[2*i], Wcr[i] = W[M-2*i];
    if (f) { for (double x : W) fprintf(f, "%.17g ", x); fprintf(f, "\n"); }
    Mesh F0(W, R, e), B0_(Wr, R, e), F1(Wc, r, e/2), B1(Wcr, r, e/2); F0.solve(); B0_.solve(); F1.solve(); B1.solve();
    auto cost = [&](int i, int j) { double L = (j-i)*h, d = W[j]-W[i]; return L*L*L/12+(d*d+e*h)/L; };
    for (int S = 0; S < 2; S++) {
      const Mesh &F = S ? F1 : F0, &B = S ? B1 : B0_; int st = S+1, n = M/st; double V = F.V[n];
      vector<int> k = knots(F); for (int& x : k) x *= st;
      auto thr = [&](int i) { return F.V[i/st]+B.V[(M-i)/st]; };     // best chain through i (multiple of st)
      for (int N : NN) {
        double kall[7][3] = {}, kop[7][3] = {}, J[4][7][3] = {}, G = 0;
        for (size_t i = 1; i+1 < k.size(); i++) if (k[i] >= from && k[i] < to) {
          double ka = fabs((W[k[i+1]]-W[k[i]])/((k[i+1]-k[i])*h)-(W[k[i]]-W[k[i-1]])/((k[i]-k[i-1])*h));
          double nb = min(k[i+1]-k[i], k[i]-k[i-1])*h;
          for (int u = 0; u < 7; u++) if (cls(nb, u)) for (int s = 0; s < 3; s++) {
            kall[u][s] += max(0.0, ka-SS[s]); if (k[i]%N) kop[u][s] += max(0.0, ka-SS[s]); } }
        size_t kp = 1;
        for (int a = from/N*N; a+N <= to; a += N) {
          int b = a+N; while (kp < k.size() && k[kp] <= a) kp++;
          bool in = kp < k.size() && k[kp] < b, odd = false; for (size_t t = kp; t < k.size() && k[t] < b; t++) odd |= k[t]&1;
          double ac = V, Gc = 0;
          if (in) {                               // the optimal chain has a knot in the open window
            int x0 = k[kp-1], y0 = *lower_bound(k.begin(), k.end(), b); vector<int> A, I, E;
            double lim = cost(x0, y0);            // chains without a knot in the window: drop the knots, or use a or b
            if (x0 < a) lim = min(lim, cost(x0, a)+cost(a, y0)); if (b < y0) lim = min(lim, cost(x0, b)+cost(b, y0));
            lim += F.V[x0/st]+B.V[(M-y0)/st];
            for (int j = max(0, a-8*R); j <= min(M, b+8*R); j += st) if (thr(j) <= lim) {
              if (j <= a) A.push_back(j); else if (j >= b) E.push_back(j); else if (!(j&1)) I.push_back(j); }
            ac = lim;
            // first a good chain by turns: best right end for the left end, best left end for the right end
            auto val = [&](int x, int y) { return F.V[x/st]+cost(x, y)+B.V[(M-y)/st]; };
            for (int x = x0, y = y0, z = 0; z < 4; z++) {
              for (int w : E) if (val(x, w) < val(x, y)) y = w;
              for (int w : A) if (val(w, y) < val(x, y)) x = w;
              ac = min(ac, val(x, y)); }
            auto cut = [&](vector<int>& X) { X.erase(remove_if(X.begin(), X.end(), [&](int j) { return thr(j) > ac; }), X.end()); };
            cut(A); cut(E);
            for (int x : A) for (int y : E) ac = min(ac, val(x, y));
            cut(A); cut(E); cut(I);
            if (S == 0 && odd) {                  // V({c}): even points of the window are allowed
              double bst = ac; vector<double> z(I.size(), 1e300);
              for (size_t t = 0; t < I.size(); t++) {
                for (int x : A) z[t] = min(z[t], F.V[x]+cost(x, I[t]));
                for (size_t u = 0; u < t; u++) z[t] = min(z[t], z[u]+cost(I[u], I[t]));
                for (int y : E) bst = min(bst, z[t]+cost(I[t], y)+B.V[M-y]); }
              Gc = bst-V; } }
          if (S == 1) {                           // V(all without c): the odd points of c are allowed
            double bst = V; vector<double> z(N, 1e300);
            for (int t = 1; t < N; t++) {
              if (F0.V[a+t]+B0_.V[M-a-t] >= V) continue;    // no chain through this point is below V
              double lim = bst; if (!(t&1)) z[t] = F.V[(a+t)/2];
              for (int u = 1; u < t; u++) if (z[u] < 1e299) lim = min(lim, z[u]+cost(a+u, a+t));
              if (t&1) { Q l{F, (a+t)/2.0, W[a+t], 0, 0, a/2, lim}; z[t] = l.run(); if (z[t] >= bst) z[t] = 1e300; }
              else z[t] = min(z[t], lim);
              if (z[t] < bst) { Q l{B, (M-a-t)/2.0, W[a+t], 0, 0, (M-b)/2, bst-z[t]}; bst = z[t]+l.run(); } }
            Gc = V-bst; }
          G += Gc; double out[8] = {};
          for (int sg = 0; sg < 2; sg++) {
            double H = 0; int pl = 0; for (int t = 1; t < N; t++) { double x = (sg ? -1 : 1)*(W[a+t]-W[a]); if (x > H) H = x, pl = t; }
            double y = W[a]+(sg ? -H : H);
            if (H <= 0) { for (int me = 0; me < 4; me++) out[2*me+sg] = 0; continue; }     // lev < 0 is impossible
            for (int me = 0; me < nv; me++) {
              double Lm = me ? BL[me-1] : 2*sd, dH = me ? H*H : 0; int p = me ? a : a+pl; out[2*me+sg] = 0;
              // version 0: the fine chain through p is a lower bound, in both meshes
              if (!me && F0.V[p]+B0_.V[M-p] >= ac) continue;
              // the right part is at least -dH/Lm, so the left part can be cut at ac + dH/Lm
              Q l{F, p/(double)st, y, dH, Lm, a/st, ac+dH/Lm}; double lv = l.run(); if (l.arg < 0) continue;
              Q w{B, (M-p)/(double)st, y, dH, Lm, (M-b)/st, ac-lv}; double wv = w.run(); if (w.arg < 0) continue;
              int i = l.arg*st, j = M-w.arg*st; double z = me ? W[a] : y, sn = sg ? -1 : 1;
              auto sl = [&](int i) { return sn*(z-W[i])/((p-i)*h); }; auto sr = [&](int j) { return sn*(W[j]-z)/((j-p)*h); };
              if (sr(j) <= sl(i)) {               // the least pair has no positive kink: least pair among those with one
                struct E { double s, c; int k; }; vector<E> A, D; i = j = -1; double bc = ac;
                auto part = [&](const Mesh& X, int k, double L) { double d = y-X.W[k]; return X.V[k]+L*L*L/12+(d*d-dH+X.pen)/L; };
                for (int k = a; k >= 0 && (p-k)*h <= 9; k -= st) if ((p-k)*h >= Lm-1e-12) { double c = part(F, k/st, (p-k)*h); if (c+wv < ac) A.push_back({sl(k), c, k}); }
                for (int k = b; k <= M && (k-p)*h <= 9; k += st) if ((k-p)*h >= Lm-1e-12) { double c = part(B, (M-k)/st, (k-p)*h); if (c+lv < ac) D.push_back({sr(k), c, k}); }
                auto less = [](const E& x, const E& y) { return x.s < y.s; }; sort(A.begin(), A.end(), less); sort(D.begin(), D.end(), less);
                size_t t = 0; double m = 1e300; int mi = -1;
                for (E& x : D) { while (t < A.size() && A[t].s < x.s) { if (A[t].c < m) m = A[t].c, mi = A[t].k; t++; }
                  if (m+x.c < bc) bc = m+x.c, i = mi, j = x.k; }
                if (i < 0) continue; }
              double ka = sr(j)-sl(i), n0 = min(p-i, j-p)*h; out[2*me+sg] = ka;
              for (int u = 0; u < 7; u++) if (cls(n0, u)) for (int s = 0; s < 3; s++) J[me][u][s] += max(0.0, ka-SS[s]);
            } }
          if (f) { fprintf(f, "%d %d %d %.15g %.15g", S, N, a, ac, Gc); for (double x : out) fprintf(f, " %.15g", x); fprintf(f, "\n"); }
        }
        for (int u = 0; u < 7; u++) for (int s = 0; s < 3; s++) {
          for (int me = 0; me < nv; me++) printf("J %d %d %d %d %s %g %.8f\n", q, S, N, me, CN[u], SS[s], J[me][u][s]/norm);
          printf("K %d %d %d %s %g %.8f %.8f\n", q, S, N, CN[u], SS[s], kall[u][s]/norm, kop[u][s]/norm); }
        printf("G %d %d %d %.10f\n", q, S, N, G/norm);
      } }
    fflush(stdout);
  }
  if (f) fclose(f);
}
