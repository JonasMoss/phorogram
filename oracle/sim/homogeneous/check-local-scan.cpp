// Deterministic certificate for the 95-cell common-cut test in knot-noise.md.
// Compile with g++ -std=c++17 -O3 check-local-scan.cpp.
// Add -DRELAXED for the terminal-label contraction estimate.
#ifdef NDEBUG
#error "assertions required"
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
using namespace std;

using I = int64_t;
using Big = __int128_t;
using Entry = uint32_t;
#ifndef MESH
#ifdef RELAXED
#define MESH 32
#else
#define MESH 64
#endif
#endif
constexpr int F = MESH; // reciprocal height spacing
constexpr int left_end = -4*F, right_end = 7*F;
constexpr int N = right_end - left_end;
constexpr int R = 5*F/2; // discard a Gaussian at and beyond this distance
constexpr I Q = 1LL<<32, S = 1LL<<52;
constexpr I B = 16*153600;
static_assert(F == 32 || F == 64);
#ifdef RELAXED
static_assert(F == 32);
constexpr I SUB = 10*B*F;
#else
constexpr I SUB = 0;
#endif
using Row = array<I,N>;

// B F times the unscaled cubic.
I cubic(I r) { return 16*F*361*r*r*r; }
int down(I a, I b) { assert(b > 0); return int(a/b - (a%b < 0)); }
int up(I a, I b) { return -down(-a,b); }

struct Gate { int l, u; };
struct Test {
    array<Gate,48> gate{};
    bool build(int a, int e) {
        for (Gate& g : gate) g = {left_end, right_end};
        // m is chosen to give v_15 = e/F before rounding.
        I m15 = 32*B*e + SUB - cubic(31) + cubic(16) + 15*cubic(16)/16;
        for (int i=1; i<16; ++i) {
            I c = cubic(31) - cubic(31-i) - i*cubic(16)/16 - SUB;
            gate[i].l = max(1, up(15*c + i*m15, 15*B*(47-i)));
        }
        gate[16] = {a - F/8, a};
        for (int r=17; r<=31; ++r)
            gate[r].l = max(left_end,up(-I(F)*361*r*(2*r+1),153600));
        for (int i=1; i<16; ++i) {
            for (int r=i+16; r<=i+32; ++r) {
                I cost = SUB + cubic(r-i) + i*cubic(16)/16 + (r+16-i)*B*gate[i].l;
                Gate& g = gate[r];
                if (r<32) g.u = min(g.u,down(cost-cubic(r),B*i));
                else g.l = max(g.l,up(cubic(16)+cubic(r-16)+r*B*a-cost,B*(16-i)));
            }
        }
        for (const Gate& g : gate) if (g.l>=g.u) return false;
        return true;
    }
};

// Scale the exponential by T. Bound exp(-z) between
// (1-z/2^24)^(2^24) and (1+z/2^24)^(-2^24), with directed rounding.
constexpr I T = 100000000000000000LL;
I lower[R+1], upper[R+1];
void init_exponentials() {
    for (I i=0; i<=R; ++i) {
        I a = 80*i*i, b = (1LL<<24)*19*F*F;
        I l = Big(T)*(b-a)/b, u = (Big(T)*b+b+a-1)/(b+a);
        for (int j=0; j<24; ++j) {
            l = Big(l)*l/T;
            u = (Big(u)*u+T-1)/T;
        }
        lower[i] = l;
        upper[i] = u;
    }
    lower[R] = 0;
}
Entry root(Entry a, Entry b) {
    // Floating point only proposes a root. Correct on integers.
    I n = I(a)*b;
    I r = I(sqrt(double(n)));
    while ((r+1)*(r+1)<=n) ++r;
    while (r*r>n) --r;
    assert(r*r<=n && (r+1)*(r+1)>n);
    return Entry(r);
}
Entry corners(Entry a, Entry b, Entry c, Entry d) {
    // Keep the kernel symmetric under interchange of the two coordinates.
    return min(root(root(a,b),root(c,d)),root(root(a,c),root(b,d)));
}
// Lower bound on (1/F) [phi_h(i/F)-phi_h(j/F)] in units of 1/Q.
// (2*pi*h)^(-1/2) > 1.15745 by pi < 22/7.
Entry density(int i, int j) {
    assert(i>=0 && j>=i);
    I diff = max<I>(0, lower[min(i,R)]-upper[min(j,R)]);
    return Entry(Big(diff)*115745*Q/(Big(100000)*T*F));
}

// For a cell minimum in [l,u], use the killed kernel at l if either
// endpoint is below u. Otherwise take the difference of two reflections.
// Square grid cells never straddle u. Shift by the relevant barrier.
Entry killed[N+1][2*R+1], reflected[R+1][R+1];
Entry central[R+1];
Entry center_point(int s) {
    if (s>=R) return 0;
    return Entry(Big(lower[s])*115745*Q*320*s/(Big(100000)*T*19*F*F*F));
}
void init_tables() {
    init_exponentials();
    for (int i=0; i<=N; ++i) {
        for (int d=-R; d<=R; ++d) {
            int j=i+d;
            if (j<0) continue;
            killed[i][d+R] = corners(
                density(abs(d),i+j),density(abs(d-1),i+j+1),
                density(abs(d+1),i+j+1),density(abs(d),i+j+2));
        }
    }
    for (int s=0; s<=R; ++s) {
        for (int gap=0; gap<=R; ++gap) {
            int r=s+2*gap;
            reflected[gap][s] = corners(
                density(s,r),density(s+1,r+1),
                density(s+1,r+1),density(s+2,r+2));
        }
        central[s] = corners(center_point(s),center_point(s+1),
                             center_point(s+1),center_point(s+2));
    }
}

template<bool ceiling>
Row apply_gate(Gate g, const Row& v) {
    Row out{};
    int l=g.l-left_end, u=g.u-left_end;
    if (u<=l) return out;
    assert(0<=l && l<u && u<=N);
    for (int i=l; i<min(N,u+R); ++i) {
        Big val=0;
        int end=min(i+R,i<u ? N : u);
        for (int j=max(l,i-R+1); j<end; ++j)
            val+=Big(killed[i-l][j-i+R])*v[j];
        if (i>=u) {
            int z=min(N,2*u+R-i), k=min(R,u-l);
            for (int j=u; j<z; ++j)
                val+=Big(reflected[k][i+j-2*u])*v[j];
        }
        assert(val<=Big(S+10000000)*Q);
        out[i]=I((val+(ceiling ? Q-1 : 0))/Q);
    }
    return out;
}
void add(Row& a,const Row& b) {
    for (int i=0;i<N;++i) {
        a[i]+=b[i];
        assert(a[i]<=S+10000000);
    }
}
Gate extra(Gate old,Gate g) {
    assert(g.l<=old.l && g.u==old.u);
    return {g.l,old.l};
}
// For a fixed a, select the highest e passing the near tests. The
// associated classes are already disjoint after visiting site 16.
template<bool forward, bool ceiling>
Row ray(Row start, array<I,48>& prefix) {
    Row all{};
    for (int a=F/8; a<=4*F; a+=F/8) {
        Test prev;
        bool first=true;
        for (int e=a+5*F/4; e>=a-F/4; e-=F/16) {
            Test test;
            if (!test.build(a,e)) continue;
            Row full=start, fresh{};
            if (!forward) {
                for (int i=47;i>=16;--i)
                    full=apply_gate<ceiling>(test.gate[i],full);
            }
            // Split on the first cell in the wider near test
            // but outside the previous near test.
            for (int k=1;k<=15;++k) {
                int i=forward ? k : 16-k;
                Gate g=test.gate[i], old=prev.gate[i];
                if (!first) {
                    fresh=apply_gate<ceiling>(forward ? g : old,fresh);
                    add(fresh,apply_gate<ceiling>(extra(old,g),full));
                }
                if (forward && !first) g=old;
                full=apply_gate<ceiling>(g,full);
            }
            if (first) fresh=full;
            if (forward) {
                for (int i=16;i<=47;++i) {
                    fresh=apply_gate<ceiling>(test.gate[i],fresh);
                    for (I x : fresh) prefix[i]+=x;
                }
            }
            add(all,fresh);
            prev=test;
            first=false;
        }
    }
    return all;
}

Row centered(const Row& f,bool ceiling) {
    Row h{};
    for (int i=0;i<R;++i) {
        Big val=0;
        for (int j=0;j<R-i;++j) val+=Big(central[i+j])*f[j-left_end];
        h[i-left_end]=I((val+(ceiling ? Q-1 : 0))/Q);
    }
    return h;
}
I dot(const Row& f,const Row& g,bool ceiling) {
    Big val=0;
    for (int i=0;i<N;++i) val+=Big(f[i])*g[i];
    return I((val+(ceiling ? S-1 : 0))/S);
}

int main() {
    init_tables();
    Row ones;
    ones.fill(S);
    array<I,48> prefix{};
    Row f_lo=ray<false,false>(ones,prefix), f_hi=ray<false,true>(ones,prefix);
    Row w_lo=centered(f_lo,false), w_hi=centered(f_hi,true);
    I p_lo=dot(w_lo,f_lo,false), p_hi=dot(w_hi,f_hi,true);
    I half_hi=dot(w_hi,ones,true);
    ray<true,true>(w_hi,prefix);
    // The forward and backward products must enclose the same total.
    assert(prefix[47]>=p_lo);
    // 94/(100000) < 1/1001, so Bernoulli gives (1-10^-5)^(-94)<1.001.
    assert(94*1001<100000);
    cout << "scale " << S << "\ncenter " << p_lo << ' ' << p_hi
         << "\nnominal outward " << half_hi << "\nprefix";
    for (int i=16;i<=47;++i) cout << ' ' << prefix[i];
    cout << '\n';
    Big sum=0;
#ifdef RELAXED
    for (int k=18;k<=94;k+=2)
#else
    for (int k=17;k<=94;++k)
#endif
        sum+=Big(prefix[min(k-1,47)])*half_hi;
    I pairs=I((sum*121+100*S-1)/(100*S));
#ifdef RELAXED
    assert(Big(p_hi)*100000<Big(S)*19/10);
    assert(pairs>=0 && pairs<100000000000LL);
    // (1-2*10^-5)^(-47) < 1.001 by the same Bernoulli inequality.
    I beta=p_lo-(pairs*1001+999)/1000;
    assert(p_lo>=82183103062LL && p_hi<=82183103083LL);
    assert(pairs<=39941313129LL);
    assert(Big(beta)*10000000>=Big(S)*93);
#else
    assert(Big(p_hi)*1000000<S);
    assert(pairs>=0 && pairs<10000000000LL);
    I beta=p_lo-(pairs*1001+999)/1000;
    if (F==64) {
        assert(p_lo>=1901271672 && p_hi<=1901271675 && pairs<=761007344);
        assert(Big(beta)*1000000000 >= Big(S)*253);
    } else {
        assert(Big(beta)*10000000000 >= Big(S)*1798);
    }
#endif
    cout << "pairs " << pairs << "\nbeta " << beta
         << " or at least " << I(Big(beta)*1000000000000LL/S) << " * 10^-12\n";
}
