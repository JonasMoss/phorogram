// Overlapping triples in narrow strips, knot-noise.md.
// Compile with assertions and -fsanitize=undefined -fno-sanitize-recover=all.
#ifdef NDEBUG
#error "assertions required"
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <limits>
#include <vector>
using namespace std;

using Z = int64_t;
using Big = __int128_t;
constexpr Z S = 1000000000, H = S*S;
constexpr int rate = 50, n = 12*rate;
constexpr Z dx = S/rate;
static_assert(dx*rate == S && dx%2 == 0);

// Use wide integers for large products. Only the initial guesses for square
// roots use floating point. Check both directions in integers.
Z up(Big a, Big b = S) {
    assert(a >= 0 && b > 0);
    Big q = a/b + (a%b != 0);
    assert(q <= numeric_limits<Z>::max());
    return Z(q);
}
Z third(Z a) { return a/3 + (a%3>0); }
Z mul(Z a, Z b) { return up(Big(a)*b); }
Big sq(Z a) { return Big(a)*a; }
Z root(Big a) {
    assert(a >= 0 && a < sq(numeric_limits<Z>::max()/2));
    Z k = Z(sqrt(double(a)));
    while (sq(k) < a) ++k;
    while (k && sq(k-1) >= a) --k;
    return k;
}

// Lower and upper bounds on exp(-x), returned in units of 1/S.
Z exp_negative(Z x, bool upper) {
    constexpr Z N = 1<<24;
    assert(x >= 0);
    if (x >= 24*S) return upper ? 1 : 0;
    Z y = upper ? up(Big(H)*N*S, N*S+x) : H-up(Big(x)*S,N);
    for (int j=0; j<24; ++j)
        y = upper ? up(sq(y),H) : Z(sq(y)/H);
    return upper ? up(y,S) : y/S;
}

// Upper normal mass of a cell by midpoint quadrature on 32 panels.
Z mass(int i) {
    constexpr Z panels = 32;
    static_assert(dx%(2*panels) == 0);
    Z step = dx/panels, sum = 0;
    for (int j=0; j<panels; ++j) {
        Z x = -6*S+i*dx+j*step+step/2;
        sum += mul(398942281,exp_negative(Z(sq(x)/(2*S)),true));
    }
    return mul(dx,up(sum,panels)+up(sq(step),48*S));
}

// Check R(v) >= c-e*v on v >= 0 by its tangent at t=q/4.
// Integrate the Taylor bounds of degree 15 and 16 for exp(-t*u)
// against exp(-u^2/2) on the positive half-line.
struct Line { Z q, c, e; };
constexpr Line lines[] = {{2,1157000000,562000000},{3,1079000000,436000000},
                          {4,1000000000,345000000},{6,850000000,228000000}};
void check_lines() {
    for (auto [q,c,e] : lines) {
        Z lo[17] = {1253314100,q*S/4}, hi[17] = {1253314200,q*S/4};
        for (int i=2; i<=16; ++i) {
            lo[i] = lo[i-2]*q*q/(16*i);
            hi[i] = up(hi[i-2]*q*q,16*i);
        }
        Z lower = 0, upper = hi[16];
        for (int i=0; i<16; i+=2) {
            lower += lo[i]-hi[i+1];
            upper += hi[i]-lo[i+1];
        }
        assert(16*c <= 4*q*S+(16-q*q)*(q>4 ? upper : lower));
        assert(4*e >= 4*S-q*lower);
    }
}

struct Moments { Z p8, p12; };
struct Triple {
    Z s, r, slope, delta, curve, D;
    Z noise[3];  // Bounds on |X_i - Xbar|.
    Z barrier[2] = {}, mean[2], variance[2];

    // The two outer cell indices relative to the middle one. The
    // common displacement cancels from all contrasts.
    Triple(Z h, int left, int right, int scale) {
        s = up(Big(h)*S,S-h);
        r = root(Big(s)*S);
        // slope encloses T sqrt(g) from above, with error at most one.
        slope = root(Big(6859)*(S-h)*(S/1000));
        delta = up(Big(slope)*h,2*S);
        Z a = left*dx-slope, b = right*dx+slope;
        // D is a positive trial value divisible by three.
        D = 3*max(S/3+1,root(sq(a)+sq(b)-Big(a)*b)*scale/300);
        noise[0] = up(abs(2*left-right)*dx+2*dx,3);
        noise[1] = up(abs(left+right)*dx+2*dx,3);
        noise[2] = up(abs(2*right-left)*dx+2*dx,3);
        curve = Z(Big(slope-1)*(S-h)/S)-D/3;

        // A convex endpoint bound attains its maximum at a vertex.
        // Include the slope error by enlarging both outer intervals.
        for (Z x : {a-dx/2-1,a+dx/2+1})
        for (Z y : {-dx/2,dx/2})
        for (Z z : {b-dx/2-1,b+dx/2+1}) {
            Z K = up(sq(x-y)+sq(y-z)+sq(z-x),6*D)+D/3;
            barrier[0] = max(barrier[0], K+third(2*x-y-z));
            barrier[1] = max(barrier[1], K+third(x+y-2*z));
        }
        for (int t : {0,1}) {
            // Pay for negative curvature and the allowed gain of 0.01.
            barrier[t] += up(max(Z(0),-curve),8)+up(H/100,2*D);
            // Bounds on |z_i-f| with errors in both the increments
            // and the slope. Differences z_i-z_j need only one dx.
            Z L = -(2-t)*(D/3), R = (1+t)*(D/3);
            auto diff = [&](Z v, Z f) { return up(abs(v-3*f)+2*dx,3)+1; };
            Z l = diff(2*a-b,L), m = diff(-a-b,L);
            Z k = diff(-a-b,R), u = diff(2*b-a,R);
            mean[t] = up(Big(mul(798000000,r))*(l+abs(a)+abs(b)+2*dx+2+u),D);
            Z lip = up((sq(l)+sq(u)+sq(max(l,m))+sq(max(k,u)))*S,sq(D));
            variance[t] = mul(s,lip);
        }
    }
    Moments endpoints(int t, Z M) const {
        Z L = -(2-t)*(D/3), R = (1+t)*(D/3);
        Big drift = 0;
        // Convex in the common noise mean, bounded by M in absolute value.
        for (Z w : {-M,M}) {
            Big sum = 0;
            for (int j=0; j<4; ++j) {
                Z f = j<2 ? L : R;
                Z gap = up(abs(2*(f+w)-(2*j-3)*slope)+3,2);
                sum += sq(gap+delta);
            }
            drift = max(drift,sum);
        }
        Z cost = up(drift*s,Big(2)*D*S);

        auto norm = [&](int p, Z kappa) {
            Big sum = 0;
            for (Z v : noise)
                sum += sq(mul(kappa,r)+mul(s,max(2*(M+v),slope)+2*delta));
            Z gain = up(sum,2*D);
            return cost+gain+root(sq(barrier[t]+mean[t])+Big(p-1)*variance[t]*S);
        };
        return {norm(8,383*S/100),norm(12,452*S/100)};
    }
    Z survival(Z M) const {
        auto A = endpoints(0,M), B = endpoints(1,M);
        Z ab = mul(A.p8,B.p8);
        Z cubic = mul(mul(A.p12,B.p12),A.p12+B.p12);
        Z W = 2*ab;
        // Lower tangents c-e*v for the Mills ratio. Coefficients of
        // both monomials in the exponent must remain nonnegative.
        for (auto [q,c,e] : lines) {
            Big saving = Big(c)*ab-Big(e)*cubic;
            if (saving<=0 || curve<=0) continue;
            Z beta = min({curve,2*H/c,up(12*saving)});
            assert(Big(c)*beta <= 2*H);
            W = min(W,up((2*H-Big(c)*beta)*ab+Big(e)*beta*cubic,H)
                      +up(sq(beta),24*S));
        }
        return S-exp_negative(W,false);
    }
};

using Row = array<Z,n>;
using Matrix = vector<Row>;
using Weights = array<Z,4>;
using Runs = array<Z,11>;

// The three middle bins have zero noise increments. A zero may use
// either closed cell meeting it, so use the smaller upper bound.
void pinned(const Row &p, const vector<vector<Weights>> &table) {
    // For h=0 the drift and gain terms vanish. All mean buckets
    // therefore give the same bound, including bucket zero.
    auto w = [&](int i, int j, int k) { return table[n+i-j][n+k-j][0]; };
    constexpr int l=n/2-1, r=n/2;
    Z core=S;
    // From the pinned centre outwards, the three triples on one
    // side have increments (0,0,i), (0,i,j) and (i,j,k).
    Row one;
    Matrix two(n);
    for (int i : {l,r}) for (int j : {l,r}) for (int k : {l,r})
        core = min(core,w(i,j,k));
    for (int i=0; i<n; ++i) {
        one[i] = min({w(l,l,i),w(l,r,i),w(r,l,i),w(r,r,i)});
        for (int j=0; j<n; ++j)
            two[i][j] = min(w(l,i,j),w(r,i,j));
    }
    Big sum = 0, first = 0, pair_sum = 0;
    for (int i=0; i<n; ++i) {
        first += Big(p[i])*one[i];
        Big second = 0, pair_tail = 0;
        for (int j=0; j<n; ++j) {
            pair_tail += Big(p[j])*two[i][j];
            Big third_sum = 0;
            auto row = &table[n+i-j][n-j];
            for (int k=0; k<n; ++k)
                third_sum += Big(p[k])*row[k][0];
            second += Big(p[j])*two[i][j]*up(third_sum);
        }
        pair_sum += Big(p[i])*one[i]*up(pair_tail);
        sum += Big(p[i])*one[i]*up(second,H);
    }
    // Three unpinned tails on one side cost less than 7/S.
    // The same allowance covers stopping after one or two triples.
    Z f1 = up(first)+7, f2 = up(pair_sum,H)+7, f3 = up(sum,H)+7;
    cout << "pinned middle " << core << "/S, side prefixes /S "
         << f1 << ' ' << f2 << ' ' << f3 << endl;
    assert(core < 224661000 && f1 < 224568000 && f2 < 43832000 && f3 < 8320000);
    // Include the middle triple. The mark is on one edge of its
    // middle bin, leaving different numbers of tests on the sides.
    array<Z,4> total = {core*f1, up(Big(core)*f1*f2,S),
                         up(Big(core)*f2*f3,S), up(Big(core)*f3*f3,S)};
    constexpr array<Z,4> limit = {50452000000000000LL, 2211400000000000LL,
                                  81923000000000LL, 15600000000000LL};
    cout << "overlapping triples, upper probabilities times H at depths 1 to 4";
    for (int j=0; j<4; ++j) {
        assert(total[j] < limit[j]);
        cout << ' ' << total[j];
    }
    cout << endl;
}

// Transfer sums in units of 1/H. Table indices are the two
// differences and a bound on the absolute mean of the three increments.
Runs compute(Z h) {
    Row p;
    for (int i=0; i<n; ++i) p[i] = mass(i);
    constexpr Z limits[] = {S/2,S,3*S/2,6*S};
    array<int,3*n> bucket;
    for (int i=0; i<=3*(n-1); ++i) {
        Z bound = max(abs(i*dx-18*S),abs((i+3)*dx-18*S));
        bucket[i] = int(min(Z(3),(2*bound-1)/(3*S)));
        assert(bound <= 3*limits[bucket[i]]);
    }
    vector<vector<Weights>> table(2*n,vector<Weights>(2*n));
    for (int l=1-n; l<n; ++l)
    for (int r=1-n; r<n; ++r) {
        if (abs(l-r)>=n) continue;
        auto &weights = table[n+l][n+r];
        weights.fill(S);
        for (int scale : {96,100}) {
            Triple triple(h,l,r,scale);
            for (int m=0; m<4; ++m)
                weights[m] = min(weights[m],triple.survival(limits[m]));
        }
    }
    if (h==0) pinned(p,table);
    Matrix dp(n);
    for (int i=0; i<n; ++i)
    for (int j=0; j<n; ++j) dp[i][j] = p[i]*p[j];
    Runs totals{};
    for (int size=3; size<=10; ++size) {
        Matrix next(n);
        Z total = 0;
        for (int j=0; j<n; ++j) {
            array<Big,n> sum{};
            for (int i=0; i<n; ++i) {
                auto row = &table[n+i-j][n-j];
                for (int k=0; k<n; ++k)
                    sum[k] += Big(dp[i][j])*row[k][bucket[i+j+k]];
            }
            for (int k=0; k<n; ++k) {
                next[j][k] = up(sum[k]*p[k],H);
                total += next[j][k];
            }
        }
        dp.swap(next);
        // Two normal tails beyond 6 are smaller than 2.1e-9.
        totals[size] = total+size*2100000000LL;
    }
    cout << "h " << h << "/S, upper probabilities times H for 3 to 10 bins";
    for (int size=3; size<=10; ++size) cout << ' ' << totals[size];
    cout << endl;
    return totals;
}

int main(int argc, char **) {
    if (argc!=1) {
        cerr << "usage: check-local-strips\n";
        return 2;
    }
    cout << "S " << S << ", H " << H << endl;
    check_lines();
    for (Z h : {Z(0),45*S/100000,2*S/1000}) {
        Runs p = compute(h);
        if (h==0) {
            assert(4*p[10] < 10400000000000LL);
            continue;
        }
        if (h==2*S/1000) assert(4*p[10] < 600000000000000LL);
        auto cover = [&](Z spare, Z limit) {
            assert(h >= 2*spare);
            Z count = up(S+spare,h-spare);
            Z bound = p[8]+count*p[9];
            cout << "spare " << spare << "/S, count " << count
                 << ", union bound " << bound << "/H" << endl;
            assert(bound < limit*(H/1000));
        };
        if (h==45*S/100000) {
            cover(0,138);
            cover(S/10000,177);
        } else {
            cover(S/2000,299);
            cover(S/1000,448);
        }
    }
}
