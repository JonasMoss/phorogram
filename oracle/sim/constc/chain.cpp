// Positive cell bounds for (27)-(28). See §3m for rounding and truncations.
// Input via chain.py only. The sums omit the normalization and reflection.
#include <algorithm>
#include <array>
#include <cfenv>
#include <cfloat>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <limits>
#include <vector>

#ifdef __FAST_MATH__
#error "The error budget requires strict floating point arithmetic."
#endif

using std::array;
using std::vector;
static_assert(FLT_EVAL_METHOD == 0, "The error budget requires true binary64 arithmetic.");
static_assert(std::numeric_limits<double>::is_iec559 && std::numeric_limits<double>::digits == 53);

constexpr double h3 = 343.0 / 64;
constexpr double guard = 0x1p-22;
double sq(double x) { return x*x; }
double cube(double x) { return x*x*x; }

struct Moment {
    double mean, mp, mpp, A, B, G, variance, trace, entropy, sd_lower;
};
Moment table[1025];

struct Length {
    double lo, hi, mass, mean_lo, mean_hi, geo, variance, p2, p3, p4, p5, p8;
    // Within-piece RMS factors in the ordinary and kernel terms.
    double excess1, arc1, random1, excess2, arc2, random2, coordinate;
    double tilted[4];
};

void read(double& x) {
    long long n;
    if (std::scanf("%lld", &n) != 1 || n < 0 || n >= (1LL << 53)) std::abort();
    x = n * 0x1p-46;
}

vector<Length> lengths(int count) {
    vector<Length> mesh(count);
    double end = 0;
    for (auto& s : mesh) {
        for (auto p : {&s.lo, &s.hi, &s.mass, &s.mean_lo, &s.mean_hi, &s.geo,
                       &s.variance, &s.p2, &s.p3, &s.p4, &s.p5, &s.p8,
                       &s.excess1, &s.arc1, &s.random1, &s.excess2, &s.arc2,
                       &s.random2, &s.coordinate}) read(*p);
        for (double& x : s.tilted) read(x);
        if (s.lo != end || !(s.lo < s.hi && s.hi <= 4 && s.mass > 0)) std::abort();
        end = s.hi;
    }
    return mesh;
}

struct Noise {
    double mean, variance;
};

// Lower the two frequencies before maximizing over the four corners.
const Moment& comparison(double d) {
    int i = std::min(1024, int(90.5*d)); // 90.5^2 < 2*64^2
    if (i*i > 8192*d*d) std::abort();
    return table[i];
}

Noise compare(double a, double b, double A, double B) {
    const auto& x = comparison(a);
    const auto& y = comparison(b);
    Noise v = {};
    for (double r : {a, A}) for (double s : {b, B}) if (r+s > 0) {
        v.mean = std::max(v.mean, (r*std::sqrt(r)*x.mean+s*std::sqrt(s)*y.mean)/(r+s));
        v.variance = std::max(v.variance, (cube(r)*x.variance+cube(s)*y.variance)/sq(r+s));
    }
    return v;
}

// Cumulative heights are ordered within each bin. Store increments between
// consecutive means, RMS heights, upper endpoints and lower endpoints.
template<int J>
struct Integral {
    using Vec = array<double, J+1>;
    using Cells = array<Length, J+1>;
    struct Height {
        Vec delta, rms, upper, lower;
        double mass, last;
    };
    vector<Height> heights;
    int bins;
    vector<Length> terminal, detached;
    int left[J], right[J], side[J];

    void generate(Height row, int used, int start, double prev, double prev_rms, double prev_hi) {
        if (used == J) {
            row.last = prev;
            heights.push_back(row);
            return;
        }
        double step = 2.0/bins;
        for (int k = start; k < bins; ++k) {
            double lo = k*step;
            double volume = row.mass;
            for (int r = 1; r <= J-used; ++r) {
                row.mass *= step/r;
                double z = prev, rms = prev_rms, upper = prev_hi;
                for (int i = 1; i <= r; ++i) {
                    double mean = lo+step*i/(r+1);
                    double a = std::sqrt(sq(lo)+2*lo*step*i/(r+1)
                              +sq(step)*i*(i+1)/((r+1)*(r+2)));
                    row.lower[used+i-1] = std::max(0., lo-(used+i == 1 ? 0 : prev_hi-step)-0x1p-42);
                    if (i > 1) row.lower[used+i-1] = 0;
                    row.delta[used+i-1] = mean-z+0x1p-42;
                    row.rms[used+i-1] = a-rms+0x1p-42;
                    row.upper[used+i-1] = lo+step-upper+0x1p-42;
                    z = mean;
                    rms = a;
                    upper = lo+step;
                }
                generate(row, used+r, k+1, z, rms, upper);
            }
            row.mass = volume;
        }
    }

    void directions(int bits) {
        int l = 0, r = J;
        for (int i = 0; i < J; ++i) {
            left[i] = l;
            right[i] = r;
            if (i+1 != J) {
                if ((bits >> i) & 1) side[i] = l++;
                else side[i] = r--;
            }
        }
    }

    struct Piece { double H, K, Z; };
    struct Shape { Piece piece[J+1]; };

    // Add each incremental parabola on its own interval.
    Shape shape(const Vec& d, const Vec& excess, const Vec& z) const {
        Shape s = {};
        for (int i = 0; i < J; ++i) {
            double a = 0, b = 0;
            for (int k = left[i]; k <= right[i]; ++k) b += d[k];
            for (int k = left[i]; k <= right[i]; ++k) {
                Piece& p = s.piece[k];
                p.Z += z[i];
                // Only the length of the piece itself uses the larger factor.
                p.H += z[i]*a*(b+excess[k])/2;
                a += d[k];
                b = 0;
                for (int m = k+1; m <= right[i]; ++m) b += d[m];
                p.K += z[i]*(a+excess[k])*b/2;
            }
        }
        return s;
    }

    // Coefficients of z_i + integral(T P) in curvature increments.
    Vec coefficients(int i, const Vec& d) const {
        double a = 0, b = 0, A = 0, B = 0;
        for (int k = left[i]; k <= right[i]; ++k) {
            bool before = (i+1 == J ? k == left[i] :
                          (side[i] == left[i] ? k == side[i] : k != side[i]));
            if (before) a += d[k];
            else b += d[k];
        }
        Vec out = {};
        for (int j = i; j >= 0; --j) {
            if (j != i) {
                if (side[j] == left[j]) A += d[side[j]];
                else B += d[side[j]];
            }
            out[j] = 1+(sq(a)+3*a*b+sq(b))/12
                       +(A*B+A*(a+2*b)/3+B*(2*a+b)/3)/2;
        }
        return out;
    }

    // Constant and linear parts of the retained forcing on one leg.
    struct Response {
        Vec force;
        double uniform, scale, sd, limit, fraction;

        double reduction(const Vec& z) const {
            double x = uniform;
            for (int i = 0; i < J; ++i) x += force[i]*z[i];
            double r = sd*x*scale;
            return fraction*std::min(limit, sd*r/(1+r));
        }
    };

    struct Box {
        Response leg[2];
        Vec mean, d2, d4, excess1, excess2, arc1, arc2, random1, random2;
        Vec coordinate, tilt, energy, base;
        Noise noise[J];
        Vec coeff[J];
        double mass, inverse, t, cost_variance, noise_variance;
    };

    Box geometry(const Cells& cells) const {
        Box g = {};
        Vec high, tilted;
        double var = 0, mean_hi = 0, t5 = 0, t8 = 0;
        g.mass = 1;
        for (int k = 0; k <= J; ++k) {
            const auto& s = cells[k];
            g.mean[k] = s.mean_lo;
            g.base[k] = s.mean_hi;
            high[k] = s.hi;
            g.d2[k] = s.p2;
            g.d4[k] = s.p4;
            g.excess1[k] = s.excess1;
            g.excess2[k] = s.excess2;
            g.arc1[k] = s.arc1;
            g.arc2[k] = s.arc2;
            g.random1[k] = s.random1;
            g.random2[k] = s.random2;
            g.coordinate[k] = s.coordinate;
            g.tilt[k] = std::sqrt(s.mean_hi)*s.p2;
            t5 += s.p5;
            t8 += s.p8;
            g.mass *= s.mass;
            var += s.variance;
            g.t += s.mean_lo;
            mean_hi += s.mean_hi;
        }
        g.inverse = (1+var/(4*(4+g.t)))/(4+g.t);
        g.mass /= std::sqrt(1+mean_hi/4);
        for (int k = 0; k <= J; ++k) {
            double l = 0, r = 0;
            for (int m = 0; m < k; ++m) l += high[m];
            for (int m = k+1; m <= J; ++m) r += high[m];
            double y = sq(l+r+high[k])/4;
            double slope = J+high[k]*(1+l*r*(y+.63*std::sqrt(l))*(y+.63*std::sqrt(r))/4);
            tilted[k] = high[k];
            for (int m = 0; m < 4; ++m) if (slope+guard < (4 << m)) {
                tilted[k] = cells[k].tilted[m];
                break;
            }
        }
        for (int i = 0; i < J; ++i) {
            double a = 0, A = 0, b = 0, B = 0, v = 0;
            double first = 0, second = 0, third = 0;
            for (int k = left[i]; k <= right[i]; ++k) {
                // Exact third moment of d_i for independent lengths.
                const auto& c = cells[k];
                third += cube(c.p3)+3*(first*sq(c.p2)+second*c.mean_hi);
                second += sq(c.p2)+2*first*c.mean_hi;
                first += c.mean_hi;
                v += c.geo;
                if (k == (i+1 == J ? left[i] : side[i])) {
                    a += cells[k].lo;
                    A += cells[k].hi;
                } else {
                    b += cells[k].lo;
                    B += cells[k].hi;
                }
            }
            g.energy[i] = third/24;
            if (i > 0) g.mass *= v;
            if (i+1 == J) g.mass *= v;
            g.noise[i] = compare(a,b,A,B);
            g.coeff[i] = coefficients(i, i+1 == J ? tilted : high);
        }
        // Variance of each ordered curvature is at most step^2 / 12.
        double v = 1./(3*bins*bins);
        g.cost_variance = v*(cube(t5)*sq(t5)/120+sq(cube(t8))*(4+t8)/1152);
        g.noise_variance = v*sq(g.coeff[J-1][0]);

        // Lower bound on each reduction throughout the cell.
        int last = left[J-1];
        double a = cells[last].lo, b = cells[last+1].lo;
        double t = 0;
        for (double v : high) t += v;
        double common = (3./64)*(a*std::sqrt(a)+b*std::sqrt(b));
        for (int k = 0; k < 2; ++k) {
            auto& u = g.leg[k];
            double d = cells[last+k].lo;
            const auto& m = comparison(d);
            u.sd = m.sd_lower;
            u.limit = std::max(0., m.mean-.375);
            u.scale = d*std::sqrt(d);
            u.fraction = u.scale/(high[last]+high[last+1]);
            u.uniform = common;
            for (int i = 0; i < J; ++i) {
                double x = 0, y = 0;
                for (int l = left[i]; l < last; ++l) x += cells[l].lo;
                for (int l = last+2; l <= right[i]; ++l) y += cells[l].lo;
                double peak = (x+a)*(y+b)/2;
                double end = (k ? (x+a+b)*y : x*(y+a+b))/2;
                u.force[i] = 1+cube(x+a+b+y)/(3*(4+t))+peak+std::min(peak,end);
            }
        }
        return g;
    }

    static double gain(const Box& g, int i, const Vec& z) {
        double u = g.noise[i].mean;
        for (int k = 0; k <= i; ++k) u += g.coeff[i][k]*z[k];
        return h3-(sq(u)+g.noise[i].variance)*(1+guard);
    }

    // For Jensen the frequency is a free choice. The heuristic uses
    // approximate mean area over the whole path to set each local tilt.
    static double estimate(const Box& g, const Shape& s) {
        double area = 0;
        for (int k = 0; k <= J; ++k) {
            double d = g.mean[k];
            auto [H,K,Z] = s.piece[k];
            area += d*((H+K)/2+Z*d*d/12+std::sqrt(d)*table[std::min(1024,int(160*d))].mean);
        }
        return area*(1+g.t/10);
    }

    static const Moment& trial(double d, Piece p, double area) {
        double force = p.Z+p.H+p.K+p.Z*sq(d)/6+area;
        double f = std::sqrt(2+.73*force*(1.7/std::sqrt(d)+.46));
        return table[std::min(1024,int(64*f*d+.5))];
    }

    double evaluate(const Box& g, const Height& row) const {
        double correction = g.leg[0].reduction(row.lower)+g.leg[1].reduction(row.lower);
        double u = g.noise[J-1].mean-correction+guard;
        for (int k = 0; k < J; ++k) u += g.coeff[J-1][k]*row.delta[k];
        double saving = h3-(sq(u)+g.noise[J-1].variance+g.noise_variance)*(1+guard);
        if (saving <= guard) return 0;
        for (int i = J-2; i >= 0; --i)
            if (gain(g, i, row.upper) <= guard) return 0;

        double cost = g.cost_variance, cur = 0;
        for (int i = 0; i < J; ++i) {
            cost += row.rms[i]*(2*cur+row.rms[i])*g.energy[i];
            cur += row.rms[i];
        }
        auto plain = shape(g.d2, g.excess1, row.delta);
        auto weighted = shape(g.d4, g.excess2, row.delta);
        double area = estimate(g, plain);
        double kernel = 0, prefix = 0, X = 2;
        for (int k = 0; k <= J; ++k) {
            const auto& m = trial(g.mean[k], plain.piece[k], area);
            auto [H,K,Z] = plain.piece[k];
            double P = (H+K)/2, B = Z*g.arc1[k]/2;
            cost += m.entropy+sq(g.d2[k])*m.trace+Z*g.tilt[k]*m.mean;
            cost += g.base[k]*((H*H+K*K+H*K)/3+P*B/3+B*B/30
                              +2*g.random1[k]*(P*m.mean+B*m.mp));

            // Separate RMS factors for each monomial of D times the path.
            H = weighted.piece[k].H;
            K = weighted.piece[k].K;
            P = (H+K)/2;
            B = Z*g.arc2[k]/2;
            double f = g.random2[k], u = f*m.mean, D = g.coordinate[k];
            double Y = 2;
            for (int i = k+1; i <= J; ++i) Y += g.d4[i];
            double I = P+B/6, L = (H+2*K)/6+B/12, R = (K+2*H)/6+B/12;
            double F = (16*(H*H+K*K)+28*H*K)/720+P*B/30+17*B*B/5040
                       +f*(P*m.mp+B*(m.mp+m.mpp)/6);
            kernel += sq(g.d2[k])*(X*Y*(I*I+2*I*u+sq(f)*m.A)
                        +D*(Y*(L*L+L*u)+X*(R*R+R*u)+(X+Y)*(F+sq(f)*m.B/2))
                        +D*D*(F+sq(f)*m.G));
            kernel += 2*prefix*g.d2[k]*(Y*(I+u)+D*(R+u/2));
            prefix += g.d2[k]*(X*(I+u)+D*(L+u/2));
            X += g.d4[k];
        }
        cost += kernel*g.inverse/2;
        if (cost > 48) return 0;
        double base = 1+(g.t-cost-guard)*0x1p-26;
        for (int i = 0; i < 26; ++i) base *= base;
        return base*(saving-guard)*row.mass;
    }

    template<int I>
    double integrate(Cells& cells, double total) const {
        double s = 0;
        if constexpr (I == J-1) {
            Box g = geometry(cells);
            for (const auto& row : heights) {
                if (row.last*g.coeff[J-1][J-1]+g.noise[J-1].mean > 2.405) break;
                s += evaluate(g, row);
            }
            return g.mass*s;
        } else {
            for (const auto& c : detached) {
                if (total+c.lo >= 4.5) break;
                cells[side[I]] = c;
                s += integrate<I+1>(cells, total+c.lo);
            }
            return s;
        }
    }

    void run(int n, int m, int q) {
        terminal = lengths(n);
        detached = lengths(m);
        bins = q;
        Height initial = {};
        initial.mass = 1;
        generate(initial, 0, 0, 0, 0, 0);
        if (heights.size() > 100000) std::abort();
        std::sort(heights.begin(), heights.end(), [](auto& a, auto& b) { return a.last < b.last; });

        double total = 0;
        // For J >= 2 reflect the first split. All later directions remain.
        for (int bits = 0; bits < (1 << std::max(0,J-2)); ++bits) {
            directions(bits*2);
            vector<double> part(n);
            #pragma omp parallel for schedule(dynamic)
            for (int i = 0; i < n; ++i) {
                Cells cells;
                cells[left[J-1]] = terminal[i];
                double sum = 0;
                for (const auto& c : terminal) {
                    if (terminal[i].lo+c.lo >= 4.5) break;
                    cells[right[J-1]] = c;
                    sum += integrate<0>(cells, c.lo+terminal[i].lo);
                }
                part[i] = sum;
            }
            for (double s : part) total += s;
        }
        if (!(total > 0 && total < 32768)) std::abort();
        auto credits = static_cast<long long>(total*(1-guard)*0x1p38);
        std::printf("%lld\n", credits);
        std::fflush(stdout);
    }
};

int main() {
    if (std::fegetround() != FE_TONEAREST) std::abort();
    for (auto& x : table) {
        for (auto p : {&x.mean, &x.mp, &x.mpp, &x.A, &x.B, &x.G, &x.variance,
                       &x.trace, &x.entropy, &x.sd_lower}) read(*p);
    }
    int j, n, m, q;
    while (std::scanf("%d%d%d%d", &j, &n, &m, &q) == 4) {
        if (n < 1 || n > 4096 || m < 1 || m > 256 || q < 1 || q > 1024) std::abort();
        switch (j) {
            case 1: Integral<1>().run(n,m,q); break;
            case 2: Integral<2>().run(n,m,q); break;
            case 3: Integral<3>().run(n,m,q); break;
            case 4: Integral<4>().run(n,m,q); break;
            case 5: Integral<5>().run(n,m,q); break;
            default: std::abort();
        }
    }
}
