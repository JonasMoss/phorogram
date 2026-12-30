// Sensitivity of the two-sided location average to the laws supplied.
// These are synthetic transitions, not enclosures for a CART history.
#include "short_images.h"
#include <array>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <random>
#include <vector>
#include <string>

namespace {
using namespace std;
constexpr int B = 11, E = 4, N = B*E+1, freeEnd = N-1;
constexpr double slopes[B] = {-1.5,-1.125,-.875,-.625,-.375,-.125,.125,.375,.625,1.,1.5};
constexpr double reach[E] = {.25,.375,.5,.625};
constexpr int M = 256, D = 6, last = 48*D;
constexpr int full = 0, both = 1, direct = 2, adverse = 3;
using Price = array<double, 4>;
Price table[last+1][N][N];
int levels, reps, seed, extra;
double curvature, shift;

double slope(int j) { return j == freeEnd ? INFINITY : slopes[j%B]; }
double extent(int j) { return j == freeEnd ? 0 : reach[j/B]; }

int label(double h, double end) {
    if (h > 2 || end < .25) return freeEnd;
    int i = lower_bound(slopes, slopes+B, h)-slopes;
    if (i > 0 && (i == B || h-slopes[i-1] < slopes[i]-h)) i--;
    int j = upper_bound(reach, reach+levels, end+1e-9)-reach-1;
    return j*B+i;
}

Price value(int i, int a, int b) {
    if (i < 9) {
        const double l = double(i)/D;
        Price vec;
        vec.fill(l*l*l/12*(1-.063*pow(l/1.5, 10)));
        return vec;
    }
    return table[i][max(a,b)][min(a,b)];
}

Price interpolate(double index, int a, int b) {
    int i = int(index);
    auto x = value(i, a, b), y = value(i+1, a, b);
    for (size_t k = 0; k < x.size(); k++) x[k] += (index-i)*(y[k]-x[k]);
    return x;
}

struct Arm {
    double edge, loose[E], tight[E+1];
    void read(const array<double,M+1>& path, double end, double A, bool right) {
        double hi = -INFINITY, lo = -INFINITY;
        int i = 0;
        for (int j = 0; j <= M; j++) {
            const double f = .25+.5*j/M, t = 4*f;
            const double y = 2*(path[right ? M-j : j]-(right ? 1-f : f)*end);
            if (!j) edge = y;
            hi = max(hi, y/t-A*t/8);
            lo = max(lo, y/t-A*t*curvature/4);
            if (i < E && f >= reach[i]) {
                loose[i] = hi;
                tight[i++] = lo;
            }
        }
        tight[E] = lo;
    }
};

struct Pin {
    double p, z, m, g, d, v;
    Arm left, right;
    int newEnd(double x, double l, double A) const {
        if (x < 1./3) return freeEnd;
        double top = -INFINITY;
        const double stop = min(reach[levels-1], 1-.25/x);
        for (int f = 0; f <= 8; f++) {
            const double t = double(f)/8*stop;
            const double h = .5*m/(sqrt(1-x+t/(1-t))+sqrt(1-x))-A*pow(x,1.5)*(1-.5*t);
            top = max(top, h);
        }
        return label(2*top/sqrt(x*l), stop);
    }
};

struct Child {
    Price price;
    double hi, lo, miss;
    void set(int i, int j, const Arm& arm, const Pin& pin, double p, int contact) {
        const double l = double(i)/D, A = l*sqrt(l)/4;
        const double h = max(-1., slope(j)*sqrt(l)/2+A/8);
        const int old = label(slope(j)-pin.z*sqrt((1-p)/(l*p)), extent(j)/p);
        price = interpolate(p*i, old, contact);
        hi = lo = 1.;
        if (j != freeEnd) {
            const double u = max(-1., (slope(j)-shift)*sqrt(l)/2+curvature*A/4);
            hi = arm.loose[j/B]+A/8 > h ? 0. : max(h-arm.edge, 0.);
            lo = arm.tight[min(j/B+extra,E)]+curvature*A/4 > u ? 0. : max(u-arm.edge, 0.);
        }
        const double y = max(pin.m, A/sqrt(12.));
        miss = l < 5 && hi ? wedge::arm(p, A, pin.m, pin.z, y, h, 2) : 1.;
    }
};

struct Accumulator {
    Price sum{};
    double hi = 0, lo = 0;
    void add(const Child& L, const Child& R, const Pin& pin, double paid) {
        const double w = L.hi*R.hi, u = L.lo*R.lo;
        if (!w) return;
        const double image = pin.g-(pin.g-pin.d)*L.miss*R.miss;
        auto price = [&](int k) { return (k == full ? paid : image)+L.price[k]+R.price[k]; };
        sum[full] += w*price(full);
        sum[direct] += w*price(direct);
        const double diff = price(both)-sum[both];
        // One observed height at a time. An adverse increment uses the loose law.
        const double ratio = !hi || diff <= 0 ? w/(hi+w) : u ? u/(lo+u) : 0.;
        sum[both] += ratio*diff;
        sum[adverse] += hi ? min(w*price(adverse), w*sum[adverse]/hi) : w*price(adverse);
        lo += u;
        hi += w;
    }
};

void step(int i) {
    const double l = double(i)/D, A = l*sqrt(l)/4, b = 4*A*A/3;
    mt19937_64 gen(seed+i);
    normal_distribution<double> normal;
    vector<Pin> pins(reps);
    array<double,M+1> path{};
    for (auto& pin : pins) {
        path[0] = normal(gen)/2;
        for (int j = 1; j <= M; j++) path[j] = path[j-1]+normal(gen)/sqrt(2*M);
        const double end = path[M]+normal(gen)/2;
        pin.m = pin.v = -INFINITY;
        for (int j = 0; j <= M; j++) {
            const double t = .25+.5*j/M, h = sqrt(t*(1-t));
            const double z = (path[j]-t*end)/h, d = z+2*A*h;
            if (pin.m < d) {
                pin.p = t;
                pin.m = d;
                pin.z = z;
            }
            pin.v = max(pin.v, -d);
        }
        const double pq = pin.p*(1-pin.p);
        const double correction = .5826/sqrt(2*M*pq);
        pin.m += correction;
        pin.z += correction;
        pin.v += correction;
        pin.g = 4*A*A*pq;
        pin.d = min({pin.g, pin.z*pin.z, pin.g-max(0., b-pow(sqrt(.75)*A+abs(pin.m),2))});
        pin.left.read(path, end, A, false);
        pin.right.read(path, end, A, true);
    }
    sort(pins.begin(), pins.end(), [](const Pin& a, const Pin& b) { return a.m < b.m; });
    Accumulator states[N][N]{};
    vector<int> labels;
    for (int j = 0; j < levels*B; j++) labels.push_back(j);
    labels.push_back(freeEnd);
    for (const auto& pin : pins) {
        const double p = pin.p, q = 1-p;
        const int lc = pin.newEnd(p,l,A), rc = pin.newEnd(q,l,A);
        Child left[N], right[N];
        for (int j : labels) {
            left[j].set(i, j, pin.left, pin, p, lc);
            right[j].set(i, j, pin.right, pin, q, rc);
        }
        const double paid = pin.v > max(pin.m, A/sqrt(12.)) ? pin.g : pin.d;
        for (int j : labels) if (left[j].hi)
            for (int k : labels)
                states[max(j,k)][min(j,k)].add(left[j], right[k], pin, paid);
    }
    for (int j : labels) for (int k : labels) if (k <= j) {
        const auto& s = states[j][k];
        if (s.hi)
            for (int a = 0; a < 4; a++) table[i][j][k][a] = a == both ? s.sum[a] : s.sum[a]/s.hi;
    }
}

// Compare the assumed gaps with those on signed trees at a fixed mesh.
struct Curves {
    double upper = INFINITY, lower = INFINITY, active = 0, longest = 0;

    Curves oldEnd(double s, double w) const {
        return {upper-w/s, lower-w/s, min(s,active), min(s,longest)};
    }
    Curves newEnd(double l, double m, double w, double p) const {
        const double s = p*l, r = l-s, stop = s-l/4, A = l*sqrt(l)/4;
        auto reduced = [&](double y) {
            const double h = 2*sqrt(y*(1-y));
            return (1-2*y)*(l/2-m/(sqrt(l)*h))+w/s-curvature*l*(p-y);
        };
        double d = min(reduced(.25), reduced(p));
        if (m >= 0 && m < 2*A*(1-curvature)) {
            const double y = .5+.5*sqrt(1-pow(m/(2*A*(1-curvature)),2./3));
            if (y <= p) d = min(d, reduced(y));
        }
        // Sample the reduced secant for the upper constraint.
        double h = -INFINITY;
        for (int j = 0; j <= 128; j++) {
            const double t = j*stop/(128*s), q = 1-p;
            h = max(h, m/(sqrt(s)*(sqrt(q+t/(1-t))+sqrt(q)))-s*(.5-.25*t));
        }
        if (longest >= r) d = min(d, lower+curvature*r+w/s);
        return {h,d,stop,max(stop,longest-r)};
    }
};

constexpr double edges[] = {1.5,2,2.5,3,4,5,6,8,16};
array<double,6> bins[size(edges)]{};
int mesh;
vector<double> motion;
void visit(int a, int n, Curves left, Curves right) {
    const double l = double(n)/mesh;
    if (l < 1.5) return;
    auto& v = bins[upper_bound(begin(edges),end(edges),l)-begin(edges)-1];
    for (auto side : {left,right}) if (side.active > 0) {
        const double gap = side.upper-side.lower;
        v[0]++;
        v[1] += gap;
        v[2] += gap > .08;
        v[3] += gap > .15;
        v[4] += side.longest > side.active+l*.125+1e-9;
        v[5] += side.longest >= l-1e-9 && side.lower+curvature*l/2 <= 0;
    }
    double m = -INFINITY, w = 0;
    int j = 0;
    for (int i = (n+3)/4; i <= n-(n+3)/4; i++) {
        const double p = double(i)/n, h = sqrt(l*p*(1-p));
        const double x = motion[a+i]-motion[a]-p*(motion[a+n]-motion[a]);
        const double score = h*l/2+x/h;
        if (score > m) {
            m = score;
            w = x;
            j = i;
        }
    }
    const double p = double(j)/n, q = 1-p;
    visit(a,j,left.oldEnd(p*l,w),right.newEnd(l,m,w,p));
    visit(a+j,n-j,left.newEnd(l,m,w,q),right.oldEnd(q*l,w));
}

int profile(int root, int sites, int count, double k) {
    if (sites < 16 || root < 1 || root > 100000000/sites || count < 1 || k < 0 || k > .5) return 1;
    curvature = k;
    mesh = sites;
    motion.resize(root*mesh+1);
    mt19937_64 gen(388949);
    normal_distribution<double> normal(0,1/sqrt(mesh));
    for (int i = 0; i < count; i++) {
        for (size_t j = 1; j < motion.size(); j++) motion[j] = motion[j-1]+normal(gen);
        visit(0,root*mesh,{},{});
    }
    cout << fixed << setprecision(5);
    for (size_t i = 0; i < size(edges); i++) if (bins[i][0]) {
        cout << edges[i] << " " << int(bins[i][0]);
        for (size_t j = 1; j < bins[i].size(); j++) cout << " " << bins[i][j]/bins[i][0];
        cout << "\n";
    }
    return 0;
}
} // namespace

int main(int argc, char** argv) {
    if (argc == 6 && string(argv[1]) == "--profile")
        return profile(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]), atof(argv[5]));
    if (argc != 7) return 1;
    reps = atoi(argv[1]);
    seed = atoi(argv[2]);
    levels = atoi(argv[3]);
    curvature = atof(argv[4]);
    shift = atof(argv[5]);
    extra = atoi(argv[6]);
    if (reps < 1 || levels < 1 || levels > E || curvature < 0 || curvature > .5 ||
        shift < 0 || extra < 0 || extra > E) return 1;
    for (int i = 9; i <= last;) {
        // The interpolation at the longest child reads at most index i-1.
        const int end = min((i-1)*4/3, last);
        #pragma omp parallel for schedule(dynamic)
        for (int j = i; j <= end; j++) step(j);
        i = end+1;
    }
    cout << fixed << setprecision(5);
    for (int i = 9; i <= last; i += 3) {
        const double l = double(i)/D;
        cout << l;
        for (auto x : table[i][freeEnd][freeEnd]) cout << " " << (x+1)*cbrt(48.)/l;
        cout << "\n";
    }
}
