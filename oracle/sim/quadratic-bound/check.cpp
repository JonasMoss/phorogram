// Checks for oracle/explore/quadratic-bound.md. Score of a partition: sum over bins of
//   (dW)^2/h + p h^3/12 + 2 q M,   M = h (W_l+W_r)/2 - int_I W,   edges on a mesh (or on given points).
// The term int W is the same for all partitions, so the programs drop it from the score and put it back in M.
//  I m R seed            identities (2), (3) on [0,4]: same bins, and largest error of the score identity
//  F R seed              forced cut (Lemma 4): random paths with (E1) to (E4) on uneven points, share with a cut at 0
//  C m T R seed eta      E[B W(s)], E[M W(s)] for s = T/8, 2T/8, ..., with standard errors
//  L m T R seed eta      share of x whose bin differs between [0,T] and the window [x-r,x+r], r = 1/2,1,...  (x = T/2)
//  X m T R seed eta..    X/(eta^2 T) and (V'(0)-V'(eta))/(eta T), both with standard errors, and EQ(P_0)/T
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>
#include <algorithm>
using namespace std; typedef vector<double> V;
static double HMAX = 8;
// best partition on points a..b; returns the cuts
static vector<int> best(const V &x, const V &w, int a, int b, double p, double q, double *val = 0) {
  int n = b - a + 1; V L(n); vector<int> B(n); L[0] = 0;
  for (int j = 1; j < n; j++) { double m = 1e300; int k = 0;
    for (int l = j - 1; l >= 0; l--) { double h = x[a+j] - x[a+l]; if (h > HMAX) break; double d = w[a+j] - w[a+l];
      double t = L[l] + d*d/h + p*h*h*h/12 + q*h*(w[a+j] + w[a+l]); if (t < m) { m = t; k = l; } }
    L[j] = m; B[j] = k; }
  vector<int> c; for (int j = n - 1; j > 0; j = B[j]) c.push_back(a + j); c.push_back(a); reverse(c.begin(), c.end());
  if (val) *val = L[n-1]; return c; }
struct S { double N, B, M; };
static S parts(const V &x, const V &w, const V &A, const vector<int> &c) { S s{0,0,0};
  for (size_t i = 1; i < c.size(); i++) { int l = c[i-1], r = c[i]; double h = x[r]-x[l], d = w[r]-w[l];
    s.N += d*d/h; s.B += h*h*h/12; s.M += h*(w[l]+w[r])/2 - (A[r]-A[l]); } return s; }
struct Mean { double s=0,q=0; long n=0; void add(double v){s+=v;q+=v*v;n++;} double m(){return s/n;} double e(){return sqrt((q/n-m()*m())/(n-1));} };
int main(int c, char **v) { char Mo = v[1][0]; normal_distribution<double> Z; uniform_real_distribution<double> U(0,1);
  if (Mo == 'F') { int R = atoi(v[2]); mt19937_64 r(atoi(v[3])); HMAX = 1e9; int ok = 0, okb = 0; double off = 0;
    for (int t = 0; t < 2*R; t++) { bool ctl = t >= R;  // control: no wells, the peak alone
      double h = 1e-3, K = 1e4, tau = 3e-4, e = 1e-7, eta0 = 1e-6, ell = 6; V x, w; 
      auto side = [&](double sg) { V a, b; // from 0 outwards
        double u = 0, y = 0; for (int i = 0; i < 25; i++) { u += tau/25; y = -K*u*(1+U(r)*(r()%3)) ; if (i == 24) y = min(y,-2.5); a.push_back(u); b.push_back(y); }
        for (int i = 0; i < 40; i++) { u = tau + (1-2*tau)*(i+U(r))/40; a.push_back(u); b.push_back(-2 - (r()%4)*U(r)); }
        for (int i = 0; i < 30; i++) { u = 1 - tau + tau*(i+U(r))/30; a.push_back(u); b.push_back(i%2 ? h*U(r) : h - pow(10,-4*U(r))*2*(1-i/30.)); }
        for (int i = 0; i < 240; i++) { u = 1 + (ell-1)*(i+ (i?U(r):0))/240; a.push_back(u); b.push_back(h + e*(1+u)*(2*U(r)-1)); }
        if (ctl) for (size_t i = 25; i < b.size(); i++) b[i] = h + e*(2*U(r)-1);
        return make_pair(a,b); };
      auto L = side(-1), Q = side(1); int n = L.first.size();
      for (int i = n-1; i >= 0; i--) { x.push_back(-L.first[i]); w.push_back(L.second[i]); } x.push_back(0); w.push_back(0);
      for (int i = 0; i < n; i++) { x.push_back(Q.first[i]); w.push_back(Q.second[i]); }
      // arbitrary ends: start the window at a random point of the outer part
      int a = r()%200, b = x.size()-1-r()%200; double p = 1 + 3*eta0*(2*U(r)-1), q = eta0*(2*U(r)-1);
      auto cu = best(x,w,a,b,p,q); bool f = find(cu.begin(),cu.end(),n) != cu.end(); (ctl ? okb : ok) += f; }
    printf("F: cut at the peak in %d of %d paths; without the wells in %d of %d\n", ok, R, okb, R); return 0; }
  int m = atoi(v[2]); int k0 = 3; double T = 4; if (Mo != 'I') T = atof(v[k0++]); int R = atoi(v[k0++]); mt19937_64 r(atoi(v[k0++]));
  int n = lround(T*m); V x(n+1), w(n+1), A(n+1); for (int i = 0; i <= n; i++) x[i] = (double)i/m;
  auto draw = [&]{ w[0]=A[0]=0; for (int i = 1; i <= n; i++) { w[i] = w[i-1]+Z(r)/sqrt(m); A[i] = A[i-1]+(w[i]+w[i-1])/2/m+Z(r)/sqrt(12.)/pow(m,1.5); } };
  if (Mo == 'I') { int same = 0; double er = 0;
    for (int t = 0; t < R; t++) { draw(); double p = .5+U(r), q = (U(r)-.5)/2, be = (U(r)-.5)/2, g = Z(r); V w2 = w, A2 = A;
      for (int i = 0; i <= n; i++) { w2[i] += be*x[i]*x[i]/2 + g*x[i]; A2[i] += be*pow(x[i],3)/6 + g*x[i]*x[i]/2; }
      auto a = best(x,w2,0,n,p,q), b = best(x,w,0,n,p-be*be+2*q*be,q-be); same += a == b;
      // score identity on random partitions
      double K = 0; for (int y = 0; y < 5; y++) { vector<int> cu{0}; while (cu.back() < n) cu.push_back(min(n,cu.back()+1+(int)(r()%m))); S s = parts(x,w2,A2,cu), z = parts(x,w,A,cu);
        double d = s.N+p*s.B+2*q*s.M - (z.N+(p-be*be+2*q*be)*z.B+2*(q-be)*z.M); if (!y) K = d; else er = max(er,fabs(d-K)); } }
    printf("I: same bins %d of %d, largest error of the score identity %.1e\n", same, R, er); return 0; }
  if (Mo == 'C') { double e = atof(v[k0]); vector<Mean> b(9), M(9);
    for (int t = 0; t < R; t++) { draw(); S s = parts(x,w,A,best(x,w,0,n,1+2*e,e)); for (int i = 1; i <= 8; i++) { b[i].add(s.B*w[i*n/8]); M[i].add(s.M*w[i*n/8]); } }
    printf("C T=%g eta=%g\n  E[B W(s)]:", T, e); for (int i = 1; i <= 8; i++) printf(" %.3f(%.3f)", b[i].m(), b[i].e()); printf("\n  E[M W(s)]:"); for (int i = 1; i <= 8; i++) printf(" %.3f(%.3f)", M[i].m(), M[i].e()); puts(""); return 0; }
  if (Mo == 'L') { double e = atof(v[k0]); vector<Mean> D; vector<double> rs; for (double q = .5; q < T/2; q *= 1.5) rs.push_back(q); D.resize(rs.size());
    for (int t = 0; t < R; t++) { draw(); auto bin = [&](const vector<int>&c){ int i = upper_bound(c.begin(),c.end(),n/2)-c.begin(); return make_pair(c[i-1],c[i]); };
      auto a = bin(best(x,w,0,n,1+2*e,e)); for (size_t i = 0; i < rs.size(); i++) { int k = lround(rs[i]*m); D[i].add(bin(best(x,w,n/2-k,n/2+k,1+2*e,e)) != a); } }
    printf("L T=%g eta=%g:", T, e); for (size_t i = 0; i < rs.size(); i++) printf(" r=%.2f %.4f(%.4f)", rs[i], D[i].m(), D[i].e()); puts(""); return 0; }
  if (Mo == 'X') { vector<double> e; for (int i = k0; i < c; i++) e.push_back(atof(v[i])); vector<Mean> X(e.size()), D(e.size()); Mean Q0;
    for (int t = 0; t < R; t++) { draw(); S o = parts(x,w,A,best(x,w,0,n,1,0)); Q0.add((o.B+o.M)/T);
      for (size_t i = 0; i < e.size(); i++) { S s = parts(x,w,A,best(x,w,0,n,1+2*e[i],e[i])); X[i].add((s.N+s.B-o.N-o.B)/e[i]/e[i]/T); D[i].add(2*(o.B+o.M-s.B-s.M)/e[i]/T); } }
    printf("X T=%g m=%d EQ/T=%.4f(%.4f)", T, m, Q0.m(), Q0.e()); for (size_t i = 0; i < e.size(); i++) printf(" | eta=%g X %.2f(%.2f) dV' %.2f(%.2f)", e[i], X[i].m(), X[i].e(), D[i].m(), D[i].e()); puts(""); } }
