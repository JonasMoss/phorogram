// Certified common-cut indicators. See knot-noise.md.
#include <algorithm>
#include <array>
#include <bitset>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using namespace std;
using Int = int64_t;
using Big = __int128_t;
constexpr Int prime = (Int(1)<<31)-1, scale = Int(1)<<52;
constexpr Int unit = Int(1)<<28, mesh = 512, small = unit/mesh;
constexpr int sites = 416, points = 7*mesh+1, degree = 39, size_batch = 4096;
constexpr Int neg = -(Int(1)<<60);
struct Bound { Int lo, hi; };
void require(bool ok) { if (!ok) throw runtime_error("common-cut check failed"); }

struct Distribution {
    array<Int,points> lo, hi, density;
    int mode;
    explicit Distribution(int m) : mode(m) {
        for (int i=0; i<points; ++i) {
            cin >> lo[i] >> hi[i] >> density[i];
            require(cin && 0<=lo[i] && lo[i]<=hi[i] && hi[i]<=scale);
            require(0<=density[i] && density[i]<=scale);
            if (i) require(lo[i]>hi[i-1]);
        }
        require(hi[0]==0);
    }
    // Enclose every quantile for U in [a/prime,b/prime].
    bool quantile(Int a, Int b, Bound &x) const {
        require(0<=a && a<=b && b<=prime);
        Int left = Big(a)*scale/prime, right=(Big(b)*scale+prime-1)/prime;
        int i = int(upper_bound(hi.begin(),hi.end(),left)-hi.begin())-1;
        int j = int(lower_bound(lo.begin(),lo.end(),right)-lo.begin());
        if (j==points) return false;
        require(0<=i && i<j);
        Int slope=density[clamp(mode,i,j)];
        require(slope>0);
        x.lo=i*small+Int(Big(left-hi[i])*unit/slope);
        x.hi=j*small-Int(Big(lo[j]-right)*unit/slope);
        require(i*small<=x.lo && x.lo<=x.hi && x.hi<=j*small);
        return true;
    }
};

struct Model {
    Distribution normal{0}, rayleigh{mesh};
    array<Int,33> cost{};
    Model() {
        for(int i=16; i<=32; ++i) {
            cin >> cost[i];
            require(cin && cost[i]>0 && cost[i]<300*unit);
        }
    }
};

struct Bits {
    ifstream input;
    explicit Bits(const char *file) : input(file,ios::binary) { require(bool(input)); }
    Int word() {
        for (;;) {
            uint32_t x=0;
            for (int i=0; i<4; ++i) {
                int v=input.get();
                if (v<0) throw runtime_error("file exhausted, no test");
                x=(x<<8)|uint32_t(v);
            }
            x &= uint32_t(prime);
            if (x<prime) return x;
        }
    }
};

using Polynomial = array<Int,degree+1>;
Int evaluate(const Polynomial &a, Int t) {
    Int x=a.back();
    for (int i=degree-1; i>=0; --i) {
        Int y=x*t+a[i];
        x=(y&prime)+(y>>31);
        if (x>=prime) x-=prime;
    }
    return x;
}

Int root_floor(Int x, Int y) {
    Int n=x*x+y*y;
    Int r=Int(sqrt(double(n)));
    while ((r+1)*(r+1)<=n) ++r;
    while (r*r>n) --r;
    return r;
}

struct Cell {
    Bound z,d,y;
    void build(Bound v) {
        // Drop decreases with z and rise increases. Both increase with v.
        d.lo=(root_floor(z.hi,v.lo)-z.hi)/2;
        d.hi=(root_floor(z.lo,v.hi)-z.lo+2)/2;
        y.lo=(root_floor(z.lo,v.lo)+z.lo)/2;
        y.hi=(root_floor(z.hi,v.hi)+z.hi+2)/2;
    }
};

using Cells = array<Cell,sites>;
using Edges = array<array<Bound,33>,sites>;
using Set = bitset<sites>;
using Polys = array<Polynomial,2*sites>;

bool generate(const Model &m, const Polys &polys, int trial, Cells &x) {
    for (int i=0; i<sites; ++i) {
        Int a=evaluate(polys[2*i],trial), b=evaluate(polys[2*i+1],trial);
        Int t=2*a+1-prime;
        Bound z,v;
        if (!m.normal.quantile(max(Int(0),abs(t)-1),abs(t)+1,z) ||
            !m.rayleigh.quantile(b,b+1,v)) return false;
        x[i].z = {t<=0 ? -z.hi : z.lo, t>=0 ? z.hi : -z.lo};
        x[i].build(v);
    }
    return true;
}

void edges(const Model &m, const Cells &x, Edges &w) {
    for (int j=16; j<sites; ++j) {
        for (int p=16; p<=min(32,j); ++p) {
            int i=j-p;
            Int l=p*(x[i].y.lo+x[j].d.lo)-m.cost[p]-1;
            Int r=p*(x[i].y.hi+x[j].d.hi)-m.cost[p];
            for (int k=1; k<p; ++k) {
                auto z=x[i+k].z;
                int f=p-2*k;
                l+=f*(f>0?z.lo:z.hi);
                r+=f*(f>0?z.hi:z.lo);
            }
            w[j][p]={l,r};
        }
    }
}

// Enclose both optimum scores. Retain every predecessor not excluded
// by a strict comparison with the lower bound at that same endpoint.
Set required(const Edges &w, int start, bool audit) {
    array<Int,sites> best, top;
    array<uint32_t,sites> mask{};
    array<Set,sites> direct;
    Set check;
    check.set();
    best[start]=top[start]=0;
    if (audit) direct[start].set(start);
    for (int j=start+1; j<sites; ++j) {
        Int l=neg,r=neg;
        int n=min(32,j-start);
        for (int p=16; p<=n; ++p) {
            if (best[j-p]==neg) continue;
            l=max(l,best[j-p]+w[j][p].lo);
            r=max(r,top[j-p]+w[j][p].hi);
        }
        best[j]=l;
        top[j]=r;
        if (l==neg) continue;
        uint32_t bits=0;
        for (int p=16; p<=n; ++p)
            if (top[j-p]!=neg && top[j-p]+w[j][p].hi>=l)
                bits|=uint32_t(1)<<(p-1);
        require(bits!=0);
        mask[j]=bits;
        if (audit) {
            Set all;
            all.set();
            for (int p=16; p<=n; ++p)
                if ((bits>>(p-1))&1) all &= direct[j-p];
            direct[j]=all.set(j);
            if (j>=sites-32) check &= direct[j];
        }
    }
    // For all remaining paths to all 32 ends, collect their last
    // vertex <=j. Bit k represents j-k. A singleton at j forces j.
    uint32_t active=~uint32_t(0);
    Set common;
    for (int j=sites-1; j>=start; --j) {
        if (active==1) common.set(j);
        active=(active>>1)|((active&1) ? mask[j] : 0);
    }
    require(active==0 && common[start]);
    if (audit) require(common==check);
    return common;
}

bool passed(const Edges &w, bool audit) {
    Set common;
    common.set();
    for (int i=0; i<32; ++i) {
        common &= required(w,i,audit);
        if (common.none()) return false;
    }
    return true;
}

int main(int argc, char **argv) try {
    require(argc==2);
    Model m;
    int batches, count, audit;
    cin >> batches >> count >> audit;
    require(cin && 1<=batches && batches<=6 && 1<=count && count<=size_batch);
    Bits source(argv[1]);
    int total=0;
    for (int b=0; b<batches; ++b) {
        Polys polys;
        for (auto &a:polys) for (auto &v:a) v=source.word();
        if (audit) {
            for (const auto &a:polys) {
                for (Int t:{0,1,13,4095}) {
                    Int v=0,u=1;
                    for (Int c:a) {
                        v=(v+u*c)%prime;
                        u=u*t%prime;
                    }
                    require(v==evaluate(a,t));
                }
            }
        }
        Cells x;
        Edges w;
        int failed=0, tail=0;
        for (int j=0; j<count; ++j) {
            if (!generate(m,polys,j,x)) { ++tail; ++failed; continue; }
            edges(m,x,w);
            if (!passed(w,audit!=0)) ++failed;
        }
        cout << "batch " << b+1 << " failures " << failed << " tails " << tail << endl;
        total+=failed;
    }
    cout << "Uncertified blocks " << total << endl;
    return 0;
} catch (const exception &e) {
    cerr << e.what() << '\n';
    return 1;
}
