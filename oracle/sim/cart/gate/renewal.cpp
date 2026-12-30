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
    if (i == last) return value(last,a,b);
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
    void readEnds(const array<double,M+1>& path, double end, double A, double) {
        left.read(path, end, A, false);
        right.read(path, end, A, true);
    }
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

template<class T>
vector<T> simulate(int i, int count, int baseSeed) {
    const double l = double(i)/D, A = l*sqrt(l)/4, b = 4*A*A/3;
    mt19937_64 gen(baseSeed+i);
    normal_distribution<double> normal;
    vector<T> pins(count);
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
        pin.readEnds(path,end,A,l);
    }
    sort(pins.begin(), pins.end(), [](const Pin& x, const Pin& y) { return x.m < y.m; });
    return pins;
}

void step(int i) {
    const double l = double(i)/D, A = l*sqrt(l)/4;
    const auto pins = simulate<Pin>(i,reps,seed);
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
struct Observation {
    double l, p, w, m;
    Curves left, right;
};
bool collecting = false;
vector<Observation> reached[last+1];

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
    if (collecting) reached[int(round(l*D))].push_back({l,p,w,m,left,right});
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
    if (collecting) return 0;
    cout << fixed << setprecision(5);
    for (size_t i = 0; i < size(edges); i++) if (bins[i][0]) {
        cout << edges[i] << " " << int(bins[i][0]);
        for (size_t j = 1; j < bins[i].size(); j++) cout << " " << bins[i][j]/bins[i][0];
        cout << "\n";
    }
    return 0;
}

// One-step test at states reached on a mesh. The trial prices are held
// fixed for all comparisons, including the average with no favorable mass.
constexpr int cells = 32;
struct Proposal : Pin {
    double maxUpper[2][cells+1], maxLower[2][cells+1];
    int fresh[2];

    void readEnds(const array<double,M+1>& path, double end, double A, double l) {
        left.edge = 2*(path[0]-.25*end);
        right.edge = 2*(path[M]-.75*end);
        for (int i = 0; i < 2; i++) {
            const double fraction = i ? 1-p : p;
            const auto curve = Curves{}.newEnd(l,m,z*sqrt(l*p*(1-p)),fraction);
            fresh[i] = label(curve.upper,curve.active/(fraction*l));
            double u = -INFINITY, low = -INFINITY;
            for (int j = 0; j <= M; j++) {
                const double f = .25+.5*j/M, x = 4*f;
                const double y = 2*(path[i ? M-j : j]-(i ? 1-f : f)*end);
                u = max(u, y/x-A*x/8);
                low = max(low, y/x-A*x*curvature/4);
                if (j%(M/cells) == 0) {
                    maxUpper[i][j/(M/cells)] = u;
                    maxLower[i][j/(M/cells)] = low;
                }
            }
        }
    }
};

double normalLoss(double x) {
    if (x > 8) return x;
    return exp(-x*x/2)/sqrt(2*acos(-1.))+x*.5*erfc(-x/sqrt(2.));
}

// Passage on two line segments, conditional on the ordinate y at 1.
double passage(double a, double b, double y) {
    const double c = a-y, d = b-y;
    if (d <= 0) return 0;
    const double x = 2*d-c;
    double tail;
    if (x <= 10) {
        tail = exp(2*d*(d-c))*normalLoss(-x);
    } else {
        // After exponential tilting the two Gaussian factors cancel.
        const double r = 1/(x*x);
        tail = exp(-c*c/2)/sqrt(2*acos(-1.))*r*(1-r*(3-r*(15-r*(105-r*945))));
    }
    return max(0., normalLoss(c)-tail);
}

double trialPrice(double l, int j, int k) {
    if (l < 1.5) return l*l*l/12*(1-.063*pow(l/1.5,10));
    return interpolate(l*D,j,k)[direct];
}

struct Comparison {
    double a, b, lowA, lowB, line, fraction, coef, sigma, slack, original;
    int hiIndex, loIndex, state;

    Comparison(Curves side, Curves other, double l, double actual) {
        const double A = l*sqrt(l)/4, K = curvature*A/4;
        fraction = side.active/actual;
        coef = side.upper*sqrt(l)/2;
        hiIndex = clamp(int(round((fraction-.25)*2*cells)),0,cells);
        loIndex = clamp(int(round((side.longest/actual-.25)*2*cells)),0,cells);
        state = label(side.upper,fraction);
        original = side.upper;
        a = coef+A/16;
        b = coef+A/8;
        line = fraction >= .25 ? b : INFINITY;
        sigma = fraction > 0 && fraction < .25 ? sqrt(1/(4*fraction)-1) : 0.;
        const double opposite = other.longest >= .75*actual ? other.lower*sqrt(l)/2 : INFINITY;
        slack = max(0., -4*opposite-16*K);
        lowA = min(side.lower*sqrt(l)/2,3*opposite+8*K);
        lowB = lowA+K;
    }
    double upper(const Proposal& s, int side, double y) const {
        if (fraction == 0) return 1.;
        if (fraction < .25) return sigma*normalLoss((coef+(b-coef)*fraction*4-y)/sigma);
        if (s.maxUpper[side][hiIndex] > coef) return 0.;
        return passage(a,b,y);
    }
    double lower(const Proposal& s, int side, double y) const {
        if (isinf(lowA)) return 1.;
        if (s.maxLower[side][loIndex] > lowA) return 0.;
        return exp(-slack*y)*passage(lowA,lowB,y);
    }
    double child(int i, const Proposal& s, int side) const {
        const double p = side ? 1-s.p : s.p, l = double(i)/D;
        const int remote = label(original-s.z*sqrt((1-p)/(l*p)),fraction/p);
        return trialPrice(l*p,remote,s.fresh[side]);
    }
};

double imagePrice(double l, double p, double m, double z, double gain, double base,
                  double left, double right) {
    if (l >= 5 || base >= gain) return base;
    const double A = l*sqrt(l)/4, y = max(m,A/sqrt(12.));
    return gain-(gain-base)*wedge::arm(p,A,m,z,y,left,2)*wedge::arm(1-p,A,m,z,y,right,2);
}

using Report = array<double,10>;
Report evaluate(const Observation& obs, int i, const vector<Proposal>& sample) {
    const double l = double(i)/D;
    const Comparison L(obs.left,obs.right,l,obs.l), R(obs.right,obs.left,l,obs.l);
    double hi = 0, lo = 0, lo2 = 0, down = 0, two = 0, guard = 0, upper = 0;
    for (const auto& s : sample) {
        const double u = L.upper(s,0,s.left.edge)*R.upper(s,1,s.right.edge);
        if (!u) continue;
        const double d = L.lower(s,0,s.left.edge)*R.lower(s,1,s.right.edge);
        const double reward = imagePrice(l,s.p,s.m,s.z,s.g,s.d,L.line,R.line);
        const double val = reward+L.child(i,s,0)+R.child(i,s,1);
        const double pr = u/(hi+u), pt = d > 0 ? d/(lo+d) : 0.;
        upper += pr*(val-upper);
        down += !hi ? val : pr*min(0.,val-down);
        two += (val < two || !hi ? pr : pt)*(val-two);
        const bool enough = lo > 0 && lo*lo >= 10*lo2;
        guard += (val < guard || !hi ? pr : enough ? pt : 0.)*(val-guard);
        hi += u;
        lo += d;
        lo2 += d*d;
    }
    const double trial = value(i,L.state,R.state)[direct];
    const double p = obs.p, q = 1-p, z = obs.w/sqrt(obs.l*p*q), A = obs.l*sqrt(obs.l)/4;
    const double g = 4*A*A*p*q, d = min({g,z*z,g-max(0.,4*A*A/3-pow(sqrt(.75)*A+abs(obs.m),2))});
    auto line = [&](Curves side) {
        return side.active >= obs.l/4 ? side.upper*sqrt(obs.l)/2+A/8 : double(INFINITY);
    };
    auto next = [&](double f, Curves remote, Curves opposite) {
        const double x = f*obs.l;
        const auto a = remote.oldEnd(x,obs.w), b = opposite.newEnd(obs.l,obs.m,obs.w,f);
        return trialPrice(x,label(a.upper,a.active/x),label(b.upper,b.active/x));
    };
    const double paid = imagePrice(obs.l,p,obs.m,z,g,d,line(obs.left),line(obs.right));
    const double seen = paid+next(p,obs.left,obs.right)+next(q,obs.right,obs.left)
                         -interpolate(obs.l*D,L.state,R.state)[direct];
    return {1.,seen,upper-trial,two-trial,guard-trial,down-trial,
            double(!hi),double(!lo),double(lo*lo < 20*lo2 || !lo),double(max(L.slack,R.slack)>0)};
}

int residual(int root, int count, int draws, double k) {
    if (root < 2 || root > 48 || draws < 1) return 1;
    collecting = true;
    if (profile(root,1024,count,k)) return 1;
    Report groups[size(edges)]{}, total{};
    const double factor = cbrt(48.)/(root*count);
    #pragma omp parallel for schedule(dynamic)
    for (int i = 9; i <= last; i++) if (!reached[i].empty()) {
        const auto sample = simulate<Proposal>(i,draws,22548);
        const int j = upper_bound(begin(edges),end(edges),double(i)/D)-begin(edges)-1;
        Report sum{};
        for (const auto& obs : reached[i]) {
            const auto row = evaluate(obs,i,sample);
            for (size_t n = 0; n < row.size(); n++) sum[n] += row[n];
        }
        #pragma omp critical
        for (size_t n = 0; n < sum.size(); n++) groups[j][n] += sum[n]*factor;
    }
    cout << fixed << setprecision(5);
    for (size_t j = 0; j < size(edges); j++) {
        cout << edges[j];
        for (size_t n = 0; n < total.size(); n++) {
            total[n] += groups[j][n];
            cout << " " << groups[j][n];
        }
        cout << "\n";
    }
    const double initial = (1+table[root*D][freeEnd][freeEnd][direct])*cbrt(48.)/root;
    cout << "scores " << initial;
    for (int i = 1; i <= 5; i++) cout << " " << initial+total[i];
    cout << "\nfractions";
    for (size_t i = 6; i < total.size(); i++) cout << " " << total[i]/total[0];
    cout << "\n";
    return 0;
}
} // namespace

int main(int argc, char** argv) {
    if (argc == 6 && string(argv[1]) == "--profile")
        return profile(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]), atof(argv[5]));
    const bool test = argc == 6 && string(argv[1]) == "--residual";
    if (test) {
        reps = 1600;
        seed = 483;
        levels = 4;
        curvature = .4;
        shift = .08;
        extra = 1;
    } else {
        if (argc != 7) return 1;
        reps = atoi(argv[1]);
        seed = atoi(argv[2]);
        levels = atoi(argv[3]);
        curvature = atof(argv[4]);
        shift = atof(argv[5]);
        extra = atoi(argv[6]);
    }
    if (reps < 1 || levels < 1 || levels > E || curvature < 0 || curvature > .5 ||
        shift < 0 || extra < 0 || extra > E) return 1;
    for (int i = 9; i <= last;) {
        // The interpolation at the longest child reads at most index i-1.
        const int end = min((i-1)*4/3, last);
        #pragma omp parallel for schedule(dynamic)
        for (int j = i; j <= end; j++) step(j);
        i = end+1;
    }
    if (test) return residual(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]), atof(argv[5]));
    cout << fixed << setprecision(5);
    for (int i = 9; i <= last; i += 3) {
        const double l = double(i)/D;
        cout << l;
        for (auto x : table[i][freeEnd][freeEnd]) cout << " " << (x+1)*cbrt(48.)/l;
        cout << "\n";
    }
}
