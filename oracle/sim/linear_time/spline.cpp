// One scatter for all resolutions. On each finest cell store the two-by-two
// empirical Gram matrix of the local hats. The off-diagonal is stored once.
#include <algorithm>
#include <cmath>
#include <limits>
#include <vector>

namespace {
struct Cell {
    double a = 0, b = 0, c = 0;
};

Cell merge(const Cell& l, const Cell& r) {
    // Restrict the two parent hats to each of its children.
    const double mid = (l.c + r.a) / 4;
    return {l.a + l.b + mid, (l.b + r.b) / 2 + mid, mid + r.b + r.c};
}

double fit(const std::vector<Cell>& z, int n, int j, std::vector<double>& q) {
    const int m = int(z.size());
    std::vector<double> rhs(m+1), a(m+1), d(m+1);
    for (int i=0; i<m; ++i) {
        rhs[i]   += z[i].a + z[i].b;
        rhs[i+1] += z[i].b + z[i].c;
    }
    // Gram = tridiag(1, [2,4,...,4,2], 1)/(6j).
    // a[i] is the inverse pivot. d[i] is the diagonal of the inverse
    // of the unscaled tridiagonal. Its (i,i+1) entry is -a[i]*d[i+1].
    q.resize(m+1);
    a[0] = .5;
    q[0] = .5*rhs[0];
    for (int i=1; i<=m; ++i) {
        a[i] = 1. / ((i==m ? 2. : 4.) - a[i-1]);
        q[i] = a[i]*(rhs[i] - q[i-1]);
    }
    d[m] = a[m];
    double trace = 0;
    for (int i=m-1; i>=0; --i) {
        q[i] -= a[i]*q[i+1];
        d[i] = a[i]*(1 + a[i]*d[i+1]);
        trace += d[i]*z[i].a + d[i+1]*(z[i].c - 2*a[i]*z[i].b);
    }
    double total = 0;
    for (int i=0; i<=m; ++i) {
        total += q[i]*rhs[i];
        q[i] *= 6.*j/n;
    }
    const double scale = 6.*j/n;
    return scale*(total/n - 2*(total-trace)/(n-1));
}
}

// l and width are integers. Observations outside [l,l+width) contribute
// zero to the score sums but remain in both sample denominators.
// Save both the original menu and an extended menu in a single traversal.
extern "C" void spline_menu(double *x, int *size, int *l, int *width, int *top,
                            int *extra, double *scores, int *winner, double *nodes) {
    const int n=*size, k=*top + *extra, finest=1<<k, m=*width * finest;
    std::vector<Cell> z(m);
    for (int s=0; s<n; ++s) {
        if (x[s] < *l || x[s] >= *l + *width) continue;
        // Scale first, then subtract an integer, to avoid rounding across
        // a cell boundary when x is close to zero and the core is wide.
        const double v = x[s]*finest;
        const int b = int(std::floor(v));
        const double u = v-b;
        Cell& t = z[b - *l * finest];
        t.a += (1-u)*(1-u);
        t.b += u*(1-u);
        t.c += u*u;
    }
    std::vector<double> q;
    double best[2] = {std::numeric_limits<double>::infinity(),
                      std::numeric_limits<double>::infinity()};
    for (int e=k; e>=0; --e) {
        scores[e] = fit(z,n,1<<e,q);
        for (int b=0; b<2; ++b) {
            if ((b==1 || e<=*top) && scores[e]<=best[b]) {
                best[b] = scores[e];
                winner[b] = e;
                std::copy(q.begin(),q.end(),nodes+b*(m+1));
            }
        }
        if (e==0) break;
        for (size_t i=0; i<z.size()/2; ++i) z[i]=merge(z[2*i],z[2*i+1]);
        z.resize(z.size()/2);
    }
}
