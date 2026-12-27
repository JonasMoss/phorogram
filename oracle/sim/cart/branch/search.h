#pragma once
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

    // A point in every possible search interval. The offset -lambda*l²/8
    // keeps the comparison of observed positive peaks well scaled.
    struct Witness {
        bool valid=false;
        double value=0, w=0;
        Tick t=0;
        Bounds v{}, d{}, k{}, signedHeight{};
    };
    // A sweep can retry the current frontier with a smaller scale interval.
    struct Frontier {
        int level;
        Witness z;
        std::vector<int> cells;
    };
    Cut locate(const Node& n, Bounds lambda={1,1}, Frontier* fork=nullptr,
               const Frontier* start=nullptr) {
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
        Witness z=start ? start->z : Witness{};
        z.valid=false; // re-rank any inherited witness at the new parameter
        auto offer=[&](Tick t, double w) {
            if (t<il || t>ir) return;
            Bounds d=offset(n,t,t);
            double x=d.mid(), v=std::sqrt(1-4*sq(x/len.mid()));
            double value=(w-centreW.mid()-x*slope.mid())/v - lambda.mid()*sq(x)/(2*(1+v));
            value=std::max(value,-lambda.mid()*sq(len.mid())*.25-value);
            if (z.valid && value<=z.value) return;
            z.valid=true;
            z.value=value; z.w=w; z.t=t; z.d=d;
            z.v=geom(d/len);
            Bounds noise=(observed(w)-centreW-d*slope)/z.v;
            // Preserve the original arithmetic for the one-length experiment.
            // In sweep mode k stores only the noise part of 4*H/l².
            if (lambda.lo==1 && lambda.hi==1) {
                z.signedHeight=ell2*z.v*point(.125)+noise;
                z.k=z.v*point(.5)+point(4)*noise/ell2;
            } else {
                z.signedHeight=lambda*ell2*z.v*point(.125)+noise;
                z.k=point(4)*noise/ell2;
            }
        };
        now.clear();
        if (start) {
            now=start->cells;
            if (start->z.valid) offer(start->z.t,start->z.w);
        } else now.push_back(0);
        End out{endTick,0,{INFINITY,-INFINITY}};
        for (int level=start ? start->level : 0;level<=depth;++level) {
            Tick width=endTick>>level;
            for (int i: now) {
                const auto& c=tree[i];
                offer(c.t,c.a);
                offer(c.t+width,c.b);
            }
            next.clear();
            // Giving up on a costly frontier is always conservative.
            if ((lambda.lo!=1 || lambda.hi!=1) && now.size()>1024) return miss();
            for (int i: now) {
                Cell c=tree[i];
                Tick u=c.t, v=u+width;
                if (v<lo || hi<u) continue;
                if (z.valid) {
                    // H = S(z). Enclose v(x)*(S(x)-H) using the common chord.
                    Bounds d=offset(n,std::max(u,lo),std::min(v,hi));
                    Bounds vx=geom(d/len);
                    Bounds f=(lambda.lo==1 && lambda.hi==1)
                        ? (d+z.d)*(z.k/(vx+z.v)-point(.5))-slope
                        : (d+z.d)*((z.k-lambda*vx*point(.5))/(vx+z.v))-slope;
                    double pa=(u-z.t)*tick, pb=(v-z.t)*tick;
                    Bounds a=point(c.a-z.w)+pad(pa,pa)*f;
                    Bounds b=point(c.b-z.w)+pad(pb,pb)*f;
                    // Both signs must beat |S(z)|. For the opposite sign,
                    // allow the most favorable height and geometric factor.
                    double margin=up(band*sd[level]+3*pathError);
                    bool pos=up(std::max(a.hi,b.hi)+margin) >= down(2*vx.lo*std::max(0.,-z.signedHeight.hi));
                    bool neg=up(std::max(-a.lo,-b.lo)+margin) >= down(2*vx.lo*std::max(0.,z.signedHeight.lo));
                    if (!pos && !neg) continue;
                    if (fork) {
                        // Heuristic only. A change of parameter can move a
                        // competing peak by more than the current band.
                        double leverage=std::max(std::abs(pa),std::abs(pb))*
                            (std::abs(d.mid()+z.d.mid())+.5*(d.hi-d.lo))*.3;
                        if ((neg && z.signedHeight.hi>0) || (pos && z.signedHeight.lo<0))
                            leverage+=ell2.hi*.25;
                        if (std::max(std::abs(pa),std::abs(pb))>6*width*tick &&
                            leverage*(lambda.hi-lambda.lo)>2*margin) {
                            *fork={level,z,now};
                            return {};
                        }
                    }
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

};
} // namespace
