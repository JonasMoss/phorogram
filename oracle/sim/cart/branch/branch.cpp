// Adaptive lower-score experiment for a branch in a single Brownian root.
// Default floating-point pilot. Compile with -DANCHOR for the separate
// fixed-length test with rounding allowances. See README for assumptions.
// Usage: ./branch log2_root reps seed [depth [midpoint_budget]]
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <limits>
#include <random>
#include <stdexcept>
#include <vector>

#ifdef ANCHOR
#include "coins.h"
constexpr bool guard=true;
#else
constexpr bool guard=false;
#endif
namespace {
using Tick = int64_t;
constexpr Tick endTick = Tick(1)<<61;
constexpr double band = 3.6;
const double L=guard ? 3.63424118 : 2*std::cbrt(6.);
const double Lhi=guard ? 3.63424119 : L;
double up(double x) { return guard ? x+(std::abs(x)*0x1p-49+1e-60) : x; }
double down(double x) { return -up(-x); }
constexpr double pathError=guard ? 1e-9 : 0;
double sq(double x) { return x*x; }
struct Bounds {
    double lo, hi;
    double mid() const { return (lo+hi)*.5; }
    double mag() const { return std::max(std::abs(lo),std::abs(hi)); }
    double near() const { return std::max({0.,lo,-hi}); }
};
Bounds pad(double a,double b) { return {down(a),up(b)}; }
Bounds observed(double w) { return pad(w-pathError,w+pathError); }
Bounds operator+(Bounds x, Bounds y) { return pad(x.lo+y.lo,x.hi+y.hi); }
Bounds operator-(Bounds x, Bounds y) { return pad(x.lo-y.hi,x.hi-y.lo); }
Bounds operator*(Bounds x, Bounds y) {
    double a=x.lo*y.lo, b=x.lo*y.hi, c=x.hi*y.lo, d=x.hi*y.hi;
    return pad(std::min({a,b,c,d}),std::max({a,b,c,d}));
}
Bounds inv(Bounds x) { return pad(1/x.hi,1/x.lo); } // strictly positive
Bounds operator/(Bounds x, Bounds y) { return x*inv(y); }
Bounds point(double x) { return {x,x}; }
struct End {
    Tick lo,hi;
    Bounds w;
};
struct Node { End a,b; };
struct Cell {
    Tick t;
    double a,b;
    int child=-1;
};
struct Cut {
    bool found=false;
    End at{};
    double noiseLo=0, noiseHi=0, gainLo=0;
    double saving() const { return found ? std::max(0.,down(gainLo-noiseHi)) : 0.; }
};
struct Result {
    double base=0, score=0;
    int cuts=0, unresolved=0, charged=0;
    bool exhausted=false;
};

struct Search {
    double tick;
    int depth,budget;
#ifdef ANCHOR
    Words rng;
    NormalCoins normal;
#else
    std::mt19937_64 rng;
    std::normal_distribution<double> normal;
#endif
    std::vector<Cell> tree;
    std::vector<int> now,next;
    Result result;
    std::array<double,62> sd;

    Search(double r, int d, int b, uint64_t seed)
        : tick(r/endTick), depth(d), budget(b) {
#ifdef ANCHOR
        if (seed || r!=1048576 || d!=61 || b!=250000) throw std::logic_error("anchor setup");
#else
        rng.seed(seed);
#endif
        for (int i=0;i<=61;++i) sd[i]=std::sqrt(std::ldexp(r,-i));
        tree.reserve(std::min(2*b+1,200001));
    }
    Bounds length(const Node& n) const {
        return pad((n.b.lo-n.a.hi)*tick,(n.b.hi-n.a.lo)*tick);
    }
    Bounds offset(const Node& n,Tick x,Tick y) const {
        return pad(((x-n.a.hi)+(x-n.b.hi))*(.5*tick),
                ((y-n.a.lo)+(y-n.b.lo))*(.5*tick));
    }
    static Bounds geom(Bounds frac) {
        return pad(std::sqrt(1-4*sq(std::min(.25,frac.mag()))),
                std::sqrt(1-4*sq(std::min(.25,frac.near()))));
    }
    Cut miss() { ++result.unresolved; return {}; }

    // A point in every possible search interval. The offset -l²/8
    // keeps the comparison of observed positive peaks well scaled.
    struct Witness {
        bool valid=false;
        double value=0, w=0;
        Tick t=0;
        Bounds v{}, d{}, k{}, signedHeight{};
    };
    Cut locate(const Node& n) {
        ++result.cuts;
        Bounds len=length(n);
        if (result.exhausted || len.lo<=0 || len.hi>1.02*len.lo) return miss();
        Bounds slope=(n.b.w-n.a.w)/len;
        Bounds centreW=(n.a.w+n.b.w)*point(.5);
        Bounds ell2=len*len;
        // Outer and inner integer roundings of the possible and common domains.
        Tick lo=n.a.lo+(n.b.lo-n.a.lo)/4, hi=n.b.hi-(n.b.hi-n.a.hi)/4;
        Tick il=n.a.hi+(n.b.hi-n.a.hi+3)/4, ir=n.b.lo-(n.b.lo-n.a.lo+3)/4;
        if (il>ir) return miss();
        Witness z;
        auto offer=[&](Tick t, double w) {
            if (t<il || t>ir) return;
            Bounds d=offset(n,t,t);
            double x=d.mid(), v=std::sqrt(1-4*sq(x/len.mid()));
            double value=(w-centreW.mid()-x*slope.mid())/v - sq(x)/(2*(1+v));
            value=std::max(value,-sq(len.mid())*.25-value);
            if (z.valid && value<=z.value) return;
            z.valid=true;
            z.value=value; z.w=w; z.t=t; z.d=d;
            z.v=geom(d/len);
            Bounds noise=(observed(w)-centreW-d*slope)/z.v;
            z.signedHeight=ell2*z.v*point(.125)+noise;
            z.k=z.v*point(.5)+point(4)*noise/ell2;
        };
        now.clear();
        now.push_back(0);
        End out{endTick,0,{INFINITY,-INFINITY}};
        for (int level=0;level<=depth;++level) {
            Tick width=endTick>>level;
            for (int i: now) {
                const auto& c=tree[i];
                offer(c.t,c.a);
                offer(c.t+width,c.b);
            }
            next.clear();
            for (int i: now) {
                Cell c=tree[i];
                Tick u=c.t, v=u+width;
                if (v<lo || hi<u) continue;
                if (z.valid) {
                    // H = S(z). Enclose v(x)*(S(x)-H) using the common chord.
                    Bounds d=offset(n,std::max(u,lo),std::min(v,hi));
                    Bounds vx=geom(d/len);
                    Bounds f=(d+z.d)*(z.k/(vx+z.v)-point(.5))-slope;
                    double pa=(u-z.t)*tick, pb=(v-z.t)*tick;
                    Bounds a=point(c.a-z.w)+pad(pa,pa)*f;
                    Bounds b=point(c.b-z.w)+pad(pb,pb)*f;
                    // Both signs must beat |S(z)|. For the opposite sign,
                    // allow the most favorable height and geometric factor.
                    double margin=up(band*sd[level]+3*pathError);
                    if (up(std::max(a.hi,b.hi)+margin) < down(2*vx.lo*std::max(0.,-z.signedHeight.hi))
                       && up(std::max(-a.lo,-b.lo)+margin) < down(2*vx.lo*std::max(0.,z.signedHeight.lo)))
                        continue;
                }
                if (level==depth) {
                    out.lo=std::min(out.lo,std::max(u,lo));
                    out.hi=std::max(out.hi,std::min(v,hi));
                    out.w.lo=std::min(out.w.lo,down(std::min(c.a,c.b)-up(band*sd[level]+pathError)));
                    out.w.hi=std::max(out.w.hi,up(std::max(c.a,c.b)+up(band*sd[level]+pathError)));
                    continue;
                }
                if (c.child<0) {
                    if (int(tree.size())>=2*budget+1) { result.exhausted=true; return miss(); }
                    // Conditional midpoint on this previously untouched bridge.
                    double m=(c.a+c.b)*.5+.5*sd[level]*normal(rng);
                    c.child=int(tree.size());
                    tree[i].child=c.child;
                    tree.push_back({u,c.a,m});
                    tree.push_back({u+width/2,m,c.b});
                }
                next.push_back(c.child);
                next.push_back(c.child+1);
            }
            now.swap(next);
            if (level<depth && now.empty()) return miss();
        }
        if (out.lo>out.hi || (out.hi-out.lo)*tick>0.001*len.lo) return miss();
        // Noise z² = residual² / (left*right/length).
        Bounds left=length({n.a,out}), right=length({out,n.b});
        Bounds res=out.w-centreW-offset(n,out.lo,out.hi)*slope;
        if (left.lo<=0 || right.lo<=0) return miss();
        Bounds var=left*right/len;
        return {true,out,std::max(0.,down(sq(res.near())/var.hi)),up(sq(res.mag())/var.lo),
                down(len.lo*left.lo*right.lo/4)};
    }

    Result run() {
        result={};
        tree.clear();
        double w=sd[0]*normal(rng);
        tree.push_back({0,0,w});
        Node n{{0,0,{0,0}},{endTick,endTick,observed(w)}};
        Tick pos=Tick(rng()>>3); // point somewhere in [pos,pos+1] ticks
        Cut cur=locate(n);
        while (cur.found) {
            Bounds len=length(n);
            if (len.hi<L/16) break;
            bool left=pos+1<=cur.at.lo, right=pos>=cur.at.hi;
            Node a{n.a,cur.at}, b{cur.at,n.b};
            Cut l,r;
            bool charge=len.lo>=Lhi/16 && len.hi<=16*L;
            if (charge || left) l=locate(a);
            if (charge || right) r=locate(b);
            if (charge) {
                ++result.charged;
                result.base=down(result.base+L/len.hi*std::min(cur.noiseLo,cur.gainLo));
                result.score=down(result.score+L/len.hi*std::min(cur.noiseLo,cur.gainLo+l.saving()+r.saving()));
            }
            if (!left && !right) break;
            n=left?a:b;
            cur=left?l:r;
        }
        result.base=std::clamp(result.base,0.,8.);
        result.score=std::clamp(result.score,0.,8.);
        return result;
    }
};
} // namespace

#ifdef ANCHOR
int main(int argc,char** argv) {
    static_assert(std::numeric_limits<double>::is_iec559);
    if (argc!=2) return 1;
    int count=std::stoi(argv[1]);
    Search s(1048576,61,250000,0);
    for (int i=0;i<count;++i) {
        try {
            Result t=s.run();
            if (!(t.score>=0 && t.score<=8)) throw std::logic_error("score");
            // Truncate down to increments of 1/10000.
            std::cout << std::max(0,int(down(t.score*10000))) << ',' << s.tree.size()/2
                      << ',' << t.unresolved << ',' << t.exhausted << ",0\n";
        } catch (Ambiguous&) {
            std::cout << "0," << s.tree.size()/2 << ",0,0,1\n";
        }
    }
}
#else
int main(int argc,char** argv) {
    if (argc<4 || argc>6) return 1;
    double h=std::stod(argv[1]);
    int count=std::stoi(argv[2]);
    uint64_t seed=std::stoull(argv[3]);
    int depth=argc>4?std::stoi(argv[4]):61, budget=argc>5?std::stoi(argv[5]):250000;
    if (!(h>=0 && h<=32) || count<2 || depth<4 || depth>61 || budget<1 || budget>10000000) return 1;
    Search s(std::exp2(h),depth,budget,seed);
    double base=0,sum=0,sqr=0;
    int64_t mid=0,cuts=0,miss=0,exhausted=0,charged=0,zero=0;
    for (int i=0;i<count;++i) {
        auto t=s.run();
        if (!(t.base>=0 && t.base<=t.score && t.score<=8)) throw std::logic_error("score");
        sum+=t.score; sqr+=sq(t.score); base+=t.base; mid+=s.tree.size()/2;
        cuts+=t.cuts; miss+=t.unresolved; exhausted+=t.exhausted;
        zero+=t.score==0; charged+=t.charged;
    }
    double mean=sum/count;
    std::cout << std::setprecision(9) << h << ',' << count << ',' << seed << ',' << depth
              << ',' << budget << ',' << base/count << ',' << mean << ','
              << std::sqrt(std::max(0.,sqr/count-sq(mean))/(count-1))
              << ',' << double(mid)/count << ',' << double(charged)/count
              << ',' << cuts << ',' << miss << ',' << exhausted << ',' << zero << '\n';
}
#endif
