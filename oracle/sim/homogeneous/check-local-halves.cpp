// Lower sums for "Two increments at a common cut" in knot-noise.md.
// With no arguments, run the central, pair and dual bounds. Use
// "dense" and "locations" separately for the slower lower bounds.
// Use "integral" to add intermediate thresholds for the mean.
// Use "ceiling" for the upper bounds with only three-to-three tests.
// Select "central", "pair" or "locations", optionally followed by
// first and last row numbers (inclusive).
// Build with assertions. Requires __int128.
#ifdef NDEBUG
#error "assertions required"
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cmath>
#include <charconv>
#include <iostream>
#include <map>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using Z=int64_t;
using Big=__int128_t;
constexpr int grid=48, clock_rate=64, panels=4, step=clock_rate/(2*panels);
constexpr int bottom=-2*grid, top=6*grid, count_h=top-bottom;
constexpr Z S=1000000000;
static_assert(2*step*panels==clock_rate);

Z up(Big x, Big y) {
    assert(x>=0 && y>0 && x/y<=S*S);
    return Z(x/y)+(x%y!=0);
}
Z root(Big x) {
    // The floating point estimate affects only the number of iterations.
    assert(x>=0 && x<=Big(S)*S);
    Z n=Z(sqrt(double(x)));
    while(Big(n)*n<x) ++n;
    while(n && Big(n-1)*(n-1)>=x) --n;
    return n;
}

// Thresholds in units 1/grid, time in units 1/clock_rate.
struct Limits {
    // hs and single apply if both endpoints are at least 1/2 from zero.
    int k,H,single,hs;
    int lift[2*clock_rate]{};
    int far[panels][3*clock_rate]{},end[panels];
    Limits(int x,bool pair) {
        // v/A = x/6859. w = b/(2*panels).
        assert(x>0 && x%2==0);
        constexpr Z d=2*panels;
        auto width=[&](Z b) {
            return int(min(Z(2*clock_rate),root(up(Big(clock_rate)*clock_rate*
                  (6859*b+x*d),6859*b))));
        };
        auto height=[&](Z b,Z l) {
            // Maximise (1+1/w+e/w^2)(v-Ae) for e >= w*((l/rate)^2-1).
            // Complete the square. diff charges for passing the vertex.
            Z a=x*d*d, c=6859*b*(b+d);
            constexpr Z f=clock_rate*clock_rate;
            Z charge=2*6859*b*d*(l*l-f);
            Z diff=max(Z(0),charge-(a-c)*f);
            auto sq=[](Big t) {return t*t;};
            Big num=max(Big(0),sq((a+c)*f)-sq(diff));
            Big den=Big(4)*12000*6859*b*b*d*d*f*f;
            return int(root(up(num*grid*grid,den)));
        };
        H=width(d);
        auto height_cap=[](Z v,Z A) {
            Z diff=max(Z(0),v-A);
            return int(root(up(Big(grid)*grid*(4*A*v+diff*diff),Big(4)*12000*A)));
        };
        k=height_cap(x,6859);
        single=pair ? height_cap(x/2,6859) : k;
        hs=pair ? int(min(Z(2*clock_rate),root(up(Big(clock_rate)*clock_rate*
                  (2*6859+x),2*6859)))) : H;
        // Lower bound on the drop from k to the cap at width n/64.
        // Use k-1 even at an exact square to round the difference down.
        for(int t=clock_rate;t<H;++t) {
            Z n=(t/4)*4, q=clock_rate*clock_rate, z=n*n-q;
            if(2*6859*z>(x-6859)*q) {
                lift[t]=max(0,k-1-int(root(up(Big(grid)*grid*n*n*(x*q-6859*z),Big(12000)*q*q))));
            }
        }
        for(int i=0;i<panels;++i) {
            Z b=pair ? d : d-i-1;
            end[i]=width(b)+(i+1)*step;
            // Round the least possible width down to a multiple of 1/8.
            for(int t=clock_rate+i*step;t<end[i];++t) {
                int len=max(clock_rate,(t/step-i-1)*step);
                far[i][t]=max(k,height(b,len));
            }
        }
    }
};

// Cell width times the Gaussian density at a midpoint difference of
// i half steps. Enclose the exponential by repeated squaring.
struct Bounds {Z lo,hi;};
Bounds density(int time, int i, int divisions) {
    constexpr Z pi_lo=3141592653589, pi_hi=pi_lo+1;
    constexpr Z unit=S*S, N=Z(1)<<28;
    Big den=Big(time)*8*divisions*divisions*N;
    Big num=Big(i)*i*clock_rate;
    Big pref=Big(unit)*clock_rate*1000000000000LL;
    Z a=root(pref/(Big(2)*pi_hi*time*divisions*divisions))-1;
    Z b=root(pref/(Big(2)*pi_lo*time*divisions*divisions))+1;
    Z lo=unit-up(unit*num,den), hi=up(unit*den,den+num);
    assert(lo>=0);
    for(int j=0;j<28;++j) {
        lo=Z(Big(lo)*lo/unit);
        hi=up(Big(hi)*hi,unit);
    }
    return {Z(Big(a)*lo/unit),up(Big(b)*hi,unit)};
}

enum Kind { Stay, Cross, Band, Free };
using Vec=array<uint32_t,count_h>;
struct Matrix {
    int n;
    vector<uint32_t> w;
    vector<int> first,last;
    Matrix(int size):n(size),w(size*size),first(size,size),last(size) {}
};
// Refine the observation heights without moving the test barriers.
template<int scale>
struct Transitions {
    static constexpr int grid=scale*::grid, bottom=scale*::bottom;
    static constexpr int top=scale*::top, count_h=scale*::count_h;
    using Vec=array<uint32_t,count_h>;
    map<int,vector<Bounds>> phi;
    map<array<int,5>,Matrix> cache;

    // Penalty for log of a positive distance in a uniform cell.
    Z penalty(int x) {
        assert(x>0);
        if(x==1) return 735000000;
        return S-up(S,6*(x*x-1));
    }
    // Apply lower weights for the geometric mean on each box.
    // The first height is a point for the initial step only.
    const Matrix &kernel(int time, Kind kind, int bar, bool initial, int band=1) {
        assert(time>0 && band>0 && (!initial || kind!=Free));
        // Store a single translation-invariant kernel for noninitial
        // steps above a lower barrier, shifting the active submatrix.
        int dim=count_h;
        auto key=array<int,5>{time,int(kind),initial,kind==Cross ? bar : 0,band};
        auto [it,fresh]=cache.try_emplace(key,dim);
        Matrix &m=it->second;
        if(fresh) {
            auto &g=phi[time];
            if(g.empty()) for(int i=0;i<=4*count_h;++i) g.push_back(density(time,i,grid));
            for(int i=0;i<dim;++i) {
                Z row_sum=0;
                for(int j=0;j<dim;++j) {
                    int off=kind==Cross ? 2*(bottom-bar) : 0;
                    // Signed distances to the barrier in half cells.
                    int x=2*i+off+int(!initial), y=2*j+off+1;
                    Z mass=0;
                    if(kind==Free) mass=g[abs(x-y)].lo;
                    else if(kind==Cross) {
                        mass=g[x>0 && y>0 ? x+y : abs(x-y)].lo;
                    } else if(x>0 && y>0) {
                        if(kind==Band && x>2*band && y>2*band) {
                            mass=max(Z(0),g[x+y-4*band].lo-g[x+y].hi);
                            int d=x+y-2*band;
                            mass=mass*(S-up(S,3*(d*d-4)))/S;
                        } else {
                            mass=max(Z(0),g[abs(x-y)].lo-g[x+y].hi);
                            if(!initial) mass=mass*penalty(x)/S;
                            mass=mass*penalty(y)/S;
                        }
                    }
                    mass=mass*(S-up(clock_rate*S,12*time*grid*grid))/S;
                    if(mass>0) {
                        m.first[i]=min(m.first[i],j);
                        m.last[i]=j+1;
                        m.w[i*dim+j]=uint32_t(mass);
                    }
                    row_sum+=mass;
                }
                assert(row_sum<=S);
            }
        }
        return m;
    }
    Vec apply(const Vec &p,int time,Kind kind,int bar,bool initial=false) {
        int base=(kind==Cross || kind==Free) ? bottom : bar;
        if(base>=top) return Vec{};
        assert(base>=bottom);
        const auto &m=kernel(time,kind,bar,initial);
        int size=top-base;
        assert(size<=m.n && size>=0);
        // Each row sums to at most S, hence the dot product fits in S^2.
        Vec ans{};
        int low=0,high=size;
        const auto *data=p.data()+(base-bottom);
        while(low<high && !data[low]) ++low;
        if(low==high) return ans;
        while(!data[high-1]) --high;
        for(int i=0;i<size;++i) {
            auto row=&m.w[i*m.n];
            uint64_t z=0;
            int end=min(high,m.last[i]);
            for(int j=max(low,m.first[i]);j<end;++j) z+=uint64_t(row[j])*data[j];
            ans[base-bottom+i]=uint32_t(z/S);
        }
        return ans;
    }
};

using Kernels=Transitions<1>;
template<size_t n>
void add(array<uint32_t,n> &a,const array<uint32_t,n> &b) {
    for(size_t i=0;i<n;++i) {
        a[i]+=b[i];
        assert(a[i]<=S);
    }
}

constexpr int masks=1<<panels;
constexpr int split=3*clock_rate/4, radius=grid/4, early=split-clock_rate/2;
static_assert(early==16 && split==48 && 4*radius==grid);
constexpr int levels=3, floor_c=-grid/2;
using Prefix=array<Vec,masks>;

// A set bit means that the near test failed, requiring the far barrier.
// Only the first two panels can use the opposite late minimum.
Vec near(const Limits &l,Prefix prefix,int other,Kernels &bank) {
    for(int i=panels-1;i>=0;--i) {
        int k=l.k-(i<2 ? other : 0);
        for(int mask=0;mask<(1<<i);++mask) {
            prefix[mask]=bank.apply(prefix[mask],step,Stay,k,i==0);
            add(prefix[mask],bank.apply(prefix[mask+(1<<i)],step,Cross,k,i==0));
        }
    }
    return prefix[0];
}

struct Interval {int x,y,bar,bonus;};
struct Late {
    Vec all,hit;
};
using Table=vector<array<Late,masks>>;

// For each shifted late minimum u, store the mass for at least u (all)
// and for [u,u+1) (hit). The same rows serve many early minima.
Table late(const Limits &l,int lower,int other,Kernels &bank) {
    Table table(top-lower+1);
    for(int mask=0;mask<masks;++mask) {
        vector<Interval> spans;
        for(int t=split;t<3*clock_rate;++t) {
            int z=bottom;
            for(int i=0;i<panels;++i)
                if((mask>>i&1) && clock_rate+i*step<=t && t<l.end[i])
                    z=max(z,l.far[i][t]-(i<2 ? other : 0));
            int d=t<l.H ? l.lift[t] : -1;
            if(t==split || z!=spans.back().bar || d!=spans.back().bonus)
                spans.push_back({t,t+1,z,d});
            else spans.back().y=t+1;
        }
        if(spans.back().bar==bottom) spans.pop_back();
        // Past H only the far tests apply, independently of u.
        Vec suffix;
        suffix.fill(S);
        while(spans.back().bonus<0) {
            auto [x,y,bar,d]=spans.back();
            suffix=bank.apply(suffix,y-x,bar==bottom ? Free : Stay,bar);
            spans.pop_back();
        }
        reverse(spans.begin(),spans.end());
        for(int u=lower;u<top;++u) {
            Vec all=suffix,hit{};
            for(auto [x,y,bar,d]:spans) {
                int c=u-d,t=y-x;
                assert(c>=bottom);
                // A dip below c+1 in this step suffices with any allowed
                // continuation. A higher far barrier prevents the dip.
                if(bar>c) {
                    all=bank.apply(all,t,Stay,bar);
                    hit=bank.apply(hit,t,Stay,bar);
                } else {
                    hit=bank.apply(hit,t,Stay,c+1);
                    add(hit,bank.apply(all,t,Band,c));
                    all=bank.apply(all,t,Stay,c);
                }
            }
            table[u-lower][mask]={all,hit};
        }
    }
    return table;
}

Big dot(const Vec &x,const Vec &y,int c) {
    Big result=0;
    for(int a=bottom;a<top;++a)
        if(c-a>=bottom && c-a<top) result+=Big(x[a-bottom])*y[c-a-bottom];
    return result;
}

Z prob(int x,bool pair) {
    Limits l(x,pair);
    Kernels bank;
    bool both_early=l.hs<=split+clock_rate/2;
    int lower=l.hs<=2*split ? floor_c : l.single;
    vector<Table> tables;
    for(int y=0;y<levels;++y)
        tables.push_back(late(l,lower,y*radius,bank));
    Big total=0;
    for(int c=lower;c<top-1;++c) {
        // side[a][y] specifies our late offset a and uses offset y for
        // the other path. above requires an early minimum >= single.
        Vec side[levels][levels]{};
        Vec above[levels]{};
        for(int y=0;y<levels;++y) {
            auto &table=tables[y];
            if(c<l.single) {
                Prefix prefix;
                for(int m=0;m<masks;++m)
                    prefix[m]=bank.apply(table[c-lower][m].hit,early,Stay,l.single);
                above[y]=near(l,prefix,y*radius,bank);
                if(!both_early || y>0) continue;
            }
            for(int a=0;a<levels;++a) {
                int lo=c+max(1,a*radius),hi=a==levels-1 ? top : min(top,c+(a+1)*radius);
                if(lo>=top) continue;
                // Either early is in cell c and late is higher, or late
                // is in c and early can be anywhere at or above c.
                Prefix prefix;
                for(int m=0;m<masks;++m) {
                    Vec band{};
                    if(hi==top) band=table[lo-lower][m].all;
                    else for(int u=lo;u<hi;++u) add(band,table[u-lower][m].hit);
                    prefix[m]=bank.apply(band,early,Band,c);
                    if(a==0) add(prefix[m],bank.apply(table[c-lower][m].hit,early,Stay,c));
                }
                side[a][y]=near(l,prefix,y*radius,bank);
            }
        }
        if(c>=l.single) {
            for(int a=0;a<levels;++a)
                for(int y=0;y<levels;++y)
                    total+=dot(side[a][y],side[y][a],c);
        } else if(!both_early) total+=dot(above[0],above[0],c);
        else {
            // One shifted early minimum at least single, the
            // other unconstrained. Avoid double counting by requiring
            // an early dip on the unconstrained side for the second term.
            total+=dot(above[0],side[0][0],c);
            Prefix low;
            for(int m=0;m<masks;++m) {
                Vec band{};
                int hi=min(top,c+radius);
                for(int u=c;u<hi;++u) add(band,tables[0][u-lower][m].hit);
                low[m]=bank.apply(band,early,Band,c);
            }
            total+=dot(above[0],near(l,low,0,bank),c);
            for(int a=1;a<levels;++a) total+=2*dot(above[a],side[a][0],c);
        }
    }
    return Z(2*total/S);
}
// Concave height allowance, with time in 1/64 and heights in 1/grid.
constexpr int ds = 4, divs = clock_rate / ds, used = divs - 3;
static_assert(used == 13);
struct Dual {
    int k, fine_k, H, f[used][3 * clock_rate]{}, end[used], late[2 * clock_rate]{};
    explicit Dual(int x) {
        constexpr Z D = divs, rate = clock_rate, R = rate * rate, scale = 10000000;
        static_assert(4 * 6859 * 662LL * 662 >= 12000000000LL);
        assert(1 <= x && x <= 28000);
        // k(v)^2 for v=x/12000, in the two regimes v<=A and v>A.
        Z t = x + 6859;
        Z num = x <= 6859 ? x : t * t;
        Z den = x <= 6859 ? 12000 : 4LL * 6859 * 12000;
        k = int(root(up(Big(grid) * grid * num, den)));
        fine_k = int(root(up(Big(25) * grid * grid * num, den)));
        Z lower = root(up(Big(scale) * scale * num, den)) - 1;
        auto height = [=](Big a, Big b) {
            // Round grid*(a/b-k(v)) up, including signed numerators.
            a = grid * (a * scale - b * lower);
            b *= scale;
            return max(bottom, int(a <= 0 ? a / b : up(a, b)));
        };
        auto horizon = [=](int b) {
            return int(min(2 * rate, root(up(Big(R) * (6859 * b + x * D), 6859 * b))));
        };
        H = horizon(D);
        for (int i = 0; i < used; i++) {
            end[i] = horizon(D - i - 1) + (i + 1) * ds;
            fill(f[i], f[i] + 3 * clock_rate, top + 1);
        }
        // Every mu=m/1000 gives an upper bound. Minimise separately
        // at every time, using the appropriate end of the width range.
        for (Z m = 662; m <= 40000; m += (m < 2000 ? 4 : m / 100)) {
            Z p = m * m * x + 3000000000LL;
            for (int t = clock_rate; t < H; t++) {
                Z h = t / 2 * 2;
                Big a = Big(p) * R - Big(6859 * m * m - 3000000000LL) * (h * h - R);
                late[t] = min(late[t], height(a, 12000000 * m * R));
            }
            for (int i = 0; i < used; i++) {
                Z b = D - i - 1;
                bool increasing = 6859 * m * m * b * b < 3000000000LL * D * D;
                for (int t = clock_rate + i * ds; t < end[i]; t++) {
                    Z h = increasing ? min(2 * rate, Z((t / 2 + 1) * 2) - i * ds)
                                     : max(rate, Z(t / 2 * 2) - (i + 1) * ds);
                    Big n = Big(p) * b * D * R + Big(3000000000LL) * h * h * D * D -
                            Big(6859) * m * m * b * b * (h * h - R);
                    int a = height(n, Big(12000000) * m * b * D * R);
                    f[i][t] = min(f[i][t], a);
                }
            }
        }
        for (int i = 0; i < used; i++)
            for (int t = clock_rate + i * ds; t < end[i]; t++)
                assert(f[i][t] <= top);
    }
};

template<int scale>
auto survival(const Dual &l, Transitions<scale> &bank) {
    using Vec = typename Transitions<scale>::Vec;
    vector<Vec> vec(1 << used);
    // Between two marked starts require the late barrier and the
    // maximum of all far barriers through the last mark (even unmarked
    // earlier panels). Thus only the two indices determine the spans.
    map<pair<int, int>, vector<pair<int, int>>> memo;
    auto apply = [&](Vec &p, int first, int stop) {
        auto [it, fresh] = memo.try_emplace({first, stop});
        auto &spans = it->second;
        if (fresh) {
            int st = clock_rate + max(0, first) * ds;
            int end = stop < used ? clock_rate + stop * ds : 3 * clock_rate;
            for (int t = st; t < end; t++) {
                int z = t < l.H ? max(bottom, l.late[t]) : bottom - 1;
                for (int i = 0; i <= first; i++)
                    if (t < l.end[i])
                        z = max(z, l.f[i][t]);
                if (t == st || spans.back().first != z)
                    spans.push_back({z, 1});
                else
                    spans.back().second++;
            }
            if (stop == used && !spans.empty() && spans.back().first < bottom)
                spans.pop_back();
        }
        for (auto i = spans.rbegin(); i != spans.rend(); ++i) {
            auto [z, t] = *i;
            p = bank.apply(p, t, z < bottom ? Free : Stay, scale*z);
        }
    };
    // Strip the first mark. Store a suffix probability, indexed by
    // height at the start of that far panel, for each remaining mask.
    vec[0].fill(S);
    for (int mask = 1; mask < 1 << used; mask++) {
        int other = mask & (mask - 1);
        vec[mask] = vec[other];
        apply(vec[mask], __builtin_ctz(mask), other ? __builtin_ctz(other) : used);
    }
    for (int mask = 0; mask < 1 << used; mask++) {
        apply(vec[mask], -1, mask ? __builtin_ctz(mask) : used);
        vec[mask] = bank.apply(vec[mask], clock_rate - used * ds, Stay, 0);
    }
    // Near panels are disjointly marked by actual barrier crossings.
    for (int i = used - 1; i >= 0; i--)
        for (int mask = 0; mask < 1 << i; mask++) {
            vec[mask] = bank.apply(vec[mask], ds, Stay, 0, i == 0);
            add(vec[mask], bank.apply(vec[mask + (1 << i)], ds, Cross, 0, i == 0));
        }
    return vec[0];
}
template<size_t size>
Z convolution(array<uint32_t, size> v, int k) {
    constexpr int scale = size / count_h;
    static_assert(size == scale * count_h);
    Z result = 0;
    // A larger initial height corresponds to a lower threshold.
    // Take the running maximum before coupling to a discrete law.
    for (int i = 1; i < int(size); ++i)
        v[i] = max(v[i], v[i-1]);
    auto at = [&](int h) -> Z {
        return h >= -scale*bottom ? 0 : v[min(int(size)-1, -h-scale*bottom)];
    };
    for (int h = 1-scale*top; h < -scale*bottom; ++h)
        result += (at(h)-at(h+1))*at(k-h);
    assert(result >= 0 && result <= S*S / 2);
    return 2 * result / S;
}
template<int scale>
Z dual(int x, Transitions<scale> &bank) {
    Dual l(x);
    static_assert(scale == 1 || scale == 5);
    return convolution(survival(l, bank), scale == 1 ? l.k : l.fine_k);
}

// Check both mesh spacings against a direct sum over pairs of atoms.
// The upper endpoint at height 2 is carried to the first retained atom.
template<int scale>
void check_convolution() {
    array<uint32_t, scale * count_h> v{};
    vector<pair<int, Z>> law;
    Z total = 0;
    for (int i = 0; i < int(v.size()); i += 7) {
        Z amount = 100003 + 17*i;
        total += amount;
        v[i] = uint32_t(total);
        law.emplace_back(-scale*bottom - max(1, i), amount);
    }
    for (int k : {24*scale, 34*scale, 2*(-scale*bottom-1)}) {
        Z direct = 0;
        for (auto [x, a] : law)
            for (auto [y, b] : law)
                if (x+y >= k) direct += a*b;
        assert(convolution(v, k) == 2*direct/S);
    }
}

void check_dual() {
    check_convolution<1>();
    check_convolution<5>();
    constexpr Z lower[] = {125789720, 59212021, 29587671};
    Kernels bank;
    for (int j = 1; j <= 3; ++j) {
        Z prob = dual(3000 * j, bank);
        assert(prob >= lower[j - 1]);
        cout << "dual " << j << " in billionths " << prob << endl;
    }
}

void check_integral() {
    // Include integer levels and one budget near each change of k.
    // The validity of the sum only needs the actual positive budgets.
    Kernels bank;
    vector<int> points;
    for (int k = 1; k <= 90; k++) {
        int x = 6859 * 48 * 48LL >= 12000 * k * k ?
                (12000 * k * k) / (48 * 48) :
                int(root(Big(4) * 6859 * 12000 * k * k / (48 * 48))) - 1 - 6859;
        points.push_back(x);
    }
    for (int j = 1; j <= 9; j++) points.push_back(3000 * j);
    sort(points.begin(), points.end());
    points.erase(unique(points.begin(), points.end()), points.end());
    for (int x : points)
        cout << "integral " << x << " in billionths " << dual(x, bank) << endl;
}

void check_dense() {
    Transitions<5> bank;
    for (int j = 1; j <= 9; ++j) {
        Z prob = dual(3000 * j, bank);
        cout << "dense " << j << " in billionths " << prob << endl;
    }
}

#include "check-local-locations.hpp"

// Two fixed phases. Upper-bound each loss on the same boxes. The
// two independent blocks contribute to BOTH costs on each path.
void check_ceiling() {
    constexpr int mesh = 96, extent = 5 * mesh, units = 64;
    constexpr int cap = 32 * units + 1, n = cap + 2;
    constexpr Z den = 10000000;
    constexpr Big total = Big(den) * den * den * den * den;
    vector<Z> mass(2 * extent);
    for (int i = -extent; i < extent; ++i) {
        auto f = density(clock_rate, abs(2 * i + 1), mesh);
        // Jensen on the normal density. Round down in 1/den.
        mass[i + extent] = f.lo * (24 * mesh * mesh - 1) / (24 * mesh * mesh) / (S / den);
    }
    auto norm = [&](int i) { return mass[i + extent]; };
    auto square = [](int i) { return max(i * i, (i + 1) * (i + 1)); };
    // (x + sqrt(k)*y)^2, with x spanning 'width' cells.
    auto cost = [](int x, int width, int y, Z q) {
        constexpr Z scale = 10000, d = scale * mesh * scale * mesh;
        Z lo = x * scale + y * (q + (y < 0));
        Z hi = (x + width) * scale + (y + 1) * (q + (y >= 0));
        Z a = max(-lo, hi);
        return int(min<Z>(cap, (a * a * units + d - 1) / d));
    };
    static_assert(14142LL * 14142 < 200000000 && 14143LL * 14143 > 200000000);
    static_assert(17320LL * 17320 < 300000000 && 17321LL * 17321 > 300000000);
    auto other = [=](int x) { return min(cap, (x * units + mesh * mesh - 1) / (mesh * mesh)); };
    vector<Big> a(n * n);
    vector<Z> b(n * n);
    // Reversing all signs in a block preserves both upper costs.
    // Tables are transposed relative to one another for locality.
    for (int i = 0; i < extent; ++i)
        for (int j = -extent; j < extent; ++j) {
            Z w = 2 * norm(i) * norm(j);
            b[cost(i, 1, j, 17320) * n + other(2 * square(i))] += w;
            int h = other(2 * square(i) + 4 * square(j));
            for (int k = -extent; k < extent; ++k)
                a[h * n + cost(i + k, 2, j, 14142)] += Big(w) * norm(k);
        }
    Big total_a = 0;
    for (auto p : a)
        total_a += p;
    Z retained = 0;
    for (auto p : mass)
        retained += p;
    assert(retained <= den && Big(retained) * retained * retained == total_a);
    // Suffix sums on block B. Subtract only boxes certified to FAIL.
    for (int i = cap; i >= 0; --i)
        for (int j = cap; j >= 0; --j)
            b[i * n + j] += b[i * n + j + 1] + b[(i + 1) * n + j] - b[(i + 1) * n + j + 1];
    assert(b[0] == retained * retained);
    Big tail = 0;
    for (int j = 32; j >= 5; --j) {
        Big miss = 0;
        for (int x = 0; x <= cap; x++)
            for (int y = 0; y <= cap; y++) {
                int u = max(0, j * units + 1 - x), v = max(0, j * units + 1 - y);
                miss += a[y * n + x] * (b[0] - b[u * n + v]);
            }
        assert(0 <= miss && miss <= total);
        tail += total - miss;
        if (j <= 7) {
            constexpr Z bounds[] = {6186185, 6805273, 7492734};
            Z upper = (j - 1) * 1000000 + up(tail, total / 1000000);
            assert(upper <= bounds[j - 5]);
            cout << "ceiling after " << j - 1 << " in millionths " << upper << endl;
        }
    }
}

// Right endpoints in units of 1/80 for the integrated pair bound.
int endpoint(int i) {
    if(i<=40) return i;
    if(i<=62) return 40+4*(i-40);
    return 128+8*(i-62);
}

void check(bool pair,int first,int last) {
    int rows=pair ? 74 : 18;
    assert(1<=first && first<=last && last<=rows);
    constexpr Z central[]={
        91009062,44736549,24808273,13542972,7257109,3742537,1879293,899485,
        419695,183137,74708,29408,10503,3349,953,219,42,7
    };
    Z sum=0;
    for(int i=first;i<=last;++i) {
        Z p=prob(pair ? 150*endpoint(i) : 3000*i,pair);
        assert(p<=S && (pair || p>=central[i-1]));
        sum+=p*(pair ? endpoint(i)-endpoint(i-1) : 1);
        cout<<(pair ? "pair " : "central ")<<i<<" in billionths "<<p<<endl;
    }
    if(first==1 && last==rows)
        assert(sum>=(pair ? 7087379159LL : 188597301LL));
    cout<<"lower sum "<<sum<<" / "<<(pair ? 80*S : S)<<endl;
}

int main(int argc,char **argv) {
    if(argc==1) {
        check_dual();
        check(false,1,18);
        check(true,1,74);
        return 0;
    }
    string mode=argv[1];
    if(argc==2 && mode=="dual") {
        check_weights();
        check_dual();
        return 0;
    }
    if(argc==2 && mode=="integral") {
        check_integral();
        return 0;
    }
    if(argc==2 && mode=="dense") {
        check_dense();
        return 0;
    }
    if(argc==2 && mode=="ceiling") {
        check_ceiling();
        return 0;
    }
    bool pair=mode=="pair", locations=mode=="locations";
    int rows=locations ? 9 : pair ? 74 : 18, first=1, last=rows;
    auto parse=[](const string& text,int& value) {
        auto end=text.data()+text.size();
        auto result=from_chars(text.data(),end,value);
        return result.ec==errc{} && result.ptr==end;
    };
    if((!locations && !pair && mode!="central") || (argc!=2 && argc!=4) ||
       (argc==4 && (!parse(argv[2],first) || !parse(argv[3],last))) ||
       first<1 || first>last || last>rows) {
        cerr<<"usage: check-local-halves [dual|dense|integral|ceiling|central|pair|locations [FIRST LAST]]\n";
        return 2;
    }
    if(locations) {
        check_weights();
        for(int j=first;j<=last;j++) check_locations(j);
    } else check(pair,first,last);
    return 0;
}
