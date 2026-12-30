// Diagnostic only. Approximate the law under polygonal upper walls by
// quadrature at their knots, then sample the bridges between knots.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <random>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {
using Vec = std::vector<double>;
const double L = 2 * std::cbrt(6.);
constexpr double inf = std::numeric_limits<double>::infinity();

struct Wall {
    double length, d, z, beta, limit=16;

    double value(double t) const {
        if (length == 0 || t > limit-d) return inf;
        const double r = std::sqrt(length/4 - (d+t)*(d+t)/length);
        const double r0 = std::sqrt(length/4 - d*d/length);
        return beta*t + t*(t+2*d)*(r/2-z/length)/(r+r0);
    }
};

struct State {
    int s;
    Wall left, right;
    bool flat_control=false;
    Wall third{};
};

// First wall is at the cut of the last parent. The other can be absent.
// The unconditioned control has no walls, including at the last parent.
State scenario(int s, int id) {
    if (id == 0) return {s, {}, {}};
    if (id >= 9) {
        // Two consecutive ancestors. The other endpoint is the cut of
        // the grandparent and the last parent was itself the child.
        const double d=id==10 ? 0 : id==11 ? -2 : std::max(2,49-s);
        const double q=id==11 ? -2 : 2;
        const double l=2*(s+d), old=2*(l+q);
        if (l<=96 || d>16) throw std::invalid_argument("short last parent");
        const double z=id==12 ? -1 : 1;
        const double beta=z*std::sqrt(l/4-d*d/l)/s;
        const double other=z*std::sqrt(old/4-q*q/old)/l-beta;
        return {s, {l,d,z,beta}, {old,q,z,other}};
    }
    if (id == 1) return {s, {2.*(s+16),16,0,0}, {4.*s,2,1,-.1}};
    const double d = id == 2 ? 0 : id == 3 ? 2 : id == 4 ? -2 :
                     id == 5 ? -5 : id == 6 ? -8 : id == 7 ? -1 : 4;
    if (2*(s+d) < 96) throw std::invalid_argument("short last parent");
    const double beta = id == 7 ? .5 : -.1;
    const Wall first{2*(s+d),d,1,beta};
    const Wall other{4.*s,id == 8 ? -2 : d,1,beta};
    return {s, first, id == 2 ? Wall{} : other};
}

struct Edge {
    double h, lo, hi;  // duration and ceiling at both ends
    bool free() const { return lo == inf; }
    double factor(double x, double y, bool start, bool end) const {
        if (free()) return 1;
        // Divide by the starting (ending) gap before taking its limit.
        if (start) return 2*std::max(0.,hi-y)/h;
        if (end) return 2*std::max(0.,lo-x)/h;
        if (x >= lo || y >= hi) return 0;
        const double v = 2*(lo-x)*(hi-y)/h;
        return v > 36 ? 1 : -std::expm1(-v);
    }
};

struct Row {
    int first = 0, last = 0;
    Vec f{1.};
    double weight(int i) const { return f[i-first]; }
};

struct Bridge {
    const int s, rate, n;
    const double dx;
    std::vector<Row> rows;
    std::vector<Edge> edges;
    Vec kernel, weights;
    std::mt19937_64 rng;
    std::normal_distribution<double> normal;
    double unit() { return std::generate_canonical<double,53>(rng); }
    double time(int i) const {
        return double(i)/rate;
    }

    Bridge(State st, int knots, int space, uint64_t seed)
        : s(st.s), rate(knots), n(s*rate), dx(1./space), rows(n+1), edges(n),
          kernel(int(std::ceil(12/std::sqrt(rate)/dx))+1), weights(2*kernel.size()+1),
          rng(seed) {
        for (int j=0; j<int(kernel.size()); ++j)
            kernel[j] = std::exp(-.5*rate*(dx*j)*(dx*j));
        double floor = 0;
        for (int k=0; k<n; ++k) {
            const double a=time(k), b=time(k+1);
            // A wall ending at a knot constrains the incoming segment only
            // when moving inwards. All wall ends are on the knot grid.
            const bool left = std::isfinite(st.left.value((a+b)/2));
            const bool right = std::isfinite(st.right.value(s-(a+b)/2));
            const bool third = std::isfinite(st.third.value(12-(a+b)/2));
            auto bound = [&](double t) {
                if (st.flat_control) return 0.;
                return std::min({left ? st.left.value(t) : inf,
                                 right ? st.right.value(s-t) : inf,
                                 third ? st.third.value(12-t)-t*st.right.beta : inf});
            };
            edges[k] = {b-a, bound(a), bound(b)};
            floor = std::min({floor,edges[k].lo,edges[k].hi});
        }
        const int high = int(std::ceil(5*std::sqrt(s)/dx));
        for (int k=1; k<n; ++k) {
            Row& r=rows[k];
            r.first = int(std::floor(floor/dx))-high;
            const double top = std::min(edges[k-1].hi,edges[k].lo);
            r.last = std::isfinite(top) ? std::min(high,int(std::floor(top/dx))) : high;
            r.f.resize(r.last-r.first+1);
            double mass=0;
            for (int i=r.first; i<=r.last; ++i) {
                double& f=r.f[i-r.first];
                f = incoming(k, i, false).second;
                mass += f;
            }
            if (!(mass>0)) throw std::runtime_error("zero forward mass");
            for (double& f:r.f) f /= mass;
        }
    }

    // Unnormalized quadrature weights for the previous knot given this one.
    std::pair<int,double> incoming(int k, int i, bool save) {
        const Row& r=rows[k-1];
        const Edge& e=edges[k-1];
        const double y=i*dx;
        const int radius=int(kernel.size())-1;
        const int a=std::max(r.first,i-radius), b=std::min(r.last,i+radius);
        double mass=0;
        for (int j=a; j<=b; ++j) {
            const double x=j*dx;
            mass += r.weight(j)*kernel[std::abs(i-j)]*e.factor(x,y,k==1,k==n);
            if (save) weights[j-a]=mass;
        }
        return {a,mass};
    }

    // Bridge under a line: the gap has the law of a 3D Bessel bridge.
    // Draw the terminal direction conditional on its radius, then take
    // the norm of three pinned Gaussian coordinates.
    void fill(int k, double x, double y, int mesh, Vec& path) {
        const Edge& e=edges[k];
        const int m=mesh/rate;
        const bool radial=!e.free() && 2*(e.lo-x)*(e.hi-y)/e.h < 60;
        std::array<double,3> p{x,0,0}, q{y,0,0};
        if (radial) {
            const double a=e.lo-x, b=e.hi-y, c=a*b/e.h;
            if (a<0 || b<0) throw std::logic_error("knot beyond wall");
            // At a contact the other endpoint direction can be fixed.
            const double cosine=c==0 ? 1 : 1+std::log1p(unit()*std::expm1(-2*c))/c;
            p[0]=a;
            q={b*cosine,b*std::sqrt(std::max(0.,1-cosine*cosine)),0};
        }
        double prev=time(k);
        if (k) path[k*m]=x;
        for (int j=1; j<m; ++j) {
            const double t=double(k*m+j)/mesh;
            const double frac=(t-prev)/(time(k+1)-prev);
            const double sd=std::sqrt((t-prev)*(1-frac));
            for (int h=0; h<(radial ? 3 : 1); ++h)
                p[h] += frac*(q[h]-p[h])+sd*normal(rng);
            const double line = radial ? e.lo+(e.hi-e.lo)*(t-time(k))/e.h : 0;
            path[k*m+j] = radial ? line-std::sqrt(p[0]*p[0]+p[1]*p[1]+p[2]*p[2]) : p[0];
            prev=t;
        }
    }

    void draw(int mesh, Vec& path) {
        int i=0;
        path.front()=path.back()=0;
        for (int k=n; k>0; --k) {
            const auto [start,mass]=incoming(k,i,true);
            if (!(mass>0)) throw std::runtime_error("zero backward mass");
            const double target=unit()*mass;
            int j=0;
            while (weights.at(j)<=target && weights[j]<mass) ++j;
            const int next=start+j;
            fill(k-1,next*dx,i*dx,mesh,path);
            i=next;
        }
    }
};

double bias(double l) { return l*l*l/12; }

struct Cost {
    double price, optimum, prefix;
};

// Table printed by signed.py --trace. Rows increase in remaining depth.
struct Credits {
    int rate, firstLarge, shortCell;
    double large;
    std::vector<Vec> caps, means;
    explicit Credits(const char* file) {
        std::ifstream f(file);
        double unit, bonus;
        if (!(f >> rate >> firstLarge >> unit >> bonus) || rate!=192 ||
            firstLarge!=6*rate || unit<=0) throw std::logic_error("bad credit header");
        shortCell=67*rate/100;
        large=bonus/unit;
        caps.resize(9,Vec(firstLarge));
        means=caps;
        for (int d=1; d<=8; ++d) for (int i=shortCell+1; i<firstLarge; ++i) {
            int index;
            double cap, mean;
            if (!(f >> index >> cap >> mean) || index!=i || mean<0 || cap<mean)
                throw std::logic_error("bad credit row");
            caps[d][i]=cap/unit;
            means[d][i]=mean/unit;
        }
    }
};

using Comparison = std::array<double,7>;
struct Tree {
    const int mesh;
    const Vec& w;
    // Same auxiliary tree in all seven columns. Compare the unmodified
    // charge, its capped version and two replacements by uniform means.
    Comparison compare(int a, int b, int d, const Credits& table) const {
        const int n=b-a, i=n*table.rate/mesh;
        const double len=double(n)/mesh, stop=bias(len);
        if (i==table.shortCell) return {};  // omit the cell straddling the cutoff
        if (i<table.shortCell) return {stop,stop,stop,stop,stop,stop,stop};
        if (!d) return {};
        double best=-inf, negative=-inf, biggest=-1, noise=0, signedNoise=0;
        int at=0, winner=0;
        for (int j=(n+3)/4; j<=n-(n+3)/4; ++j) {
            const double p=double(j)/n, h=std::sqrt(len*p*(1-p));
            const double z=(w[a+j]-w[a]-p*(w[b]-w[a]))/h;
            const double score=len*h/2+z;
            negative=std::max(negative,-score);
            if (score>best) {
                best=score;
                at=a+j;
                signedNoise=z*z;
            }
            if (std::abs(score)>biggest) {
                biggest=std::abs(score);
                winner=a+j;
                noise=z*z;
            }
        }
        const double gain=stop-bias(double(at-a)/mesh)-bias(double(b-at)/mesh);
        const bool same=winner==at;
        const bool tie=negative==best;
        const bool big=i>=table.firstLarge;
        const double cap=big ? gain : table.caps[d][i];
        const double mean=big ? table.large : table.means[d][i];
        auto pay = [&](double c) {
            const double q=same ? std::min(c,signedNoise) :
                std::max(0.,c-std::max(0.,stop-noise));
            return q+std::min(0.,gain-c);
        };
        const double baseline=mean+std::min(0.,gain-cap);
        const double distance=std::sqrt(3*len*len*len/64)+std::abs(best);
        const double oneSide=tie ? 0 : std::min({gain,signedNoise,gain+distance*distance-stop});
        const double distanceAbs=std::sqrt(3*len*len*len/64)+biggest;
        const double height=tie ? 0 : negative<best ? std::min(gain,signedNoise) :
            gain-std::max(0.,stop-distanceAbs*distanceAbs);
        const double twoTests=tie ? 0 : negative<best ? std::min(gain,signedNoise) :
            (distanceAbs*distanceAbs>stop ? gain : 0.);
        Comparison out{pay(gain),oneSide,height,twoTests,pay(cap),
                       big ? pay(cap) : baseline,baseline};
        const auto left=compare(a,at,d-1,table), right=compare(at,b,d-1,table);
        for (int k=0; k<7; ++k) out[k]+=left[k]+right[k];
        return out;
    }

    Cost visit(int a, int b, double t, int depth) const {
        const int n=b-a;
        const double len=double(n)/mesh, stop=bias(len), budget=std::min(t,stop);
        if (len<=.67) return {budget,stop,depth<=8 ? budget : 0};
        if (depth>=18) throw std::logic_error("horizon");
        double best=-1, noise=0;
        int at=0;
        for (int j=(n+3)/4; j<=n-(n+3)/4; ++j) {
            const double p=double(j)/n, h=std::sqrt(len*p*(1-p));
            const double z=(w[a+j]-w[a]-p*(w[b]-w[a]))/h;
            const double score=std::abs(len*h/2+z);
            if (score>best) {
                best=score;
                at=a+j;
                noise=z*z;
            }
        }
        const double left=bias(double(at-a)/mesh), right=bias(double(b-at)/mesh);
        const double charge=std::min(budget,noise), rem=budget-charge;
        const auto l=visit(a,at,rem*(left/(left+right)),depth+1);
        const auto r=visit(at,b,rem*(right/(left+right)),depth+1);
        const Cost out{charge+l.price+r.price,std::min(stop,noise+l.optimum+r.optimum),
                       (depth<8 ? charge : 0)+l.prefix+r.prefix};
        if (!(0<=out.prefix && out.prefix<=out.price && out.price<=out.optimum+1e-9
              && out.price<=t+1e-9)) throw std::logic_error("budget bound");
        return out;
    }
};

// A signed ancestor ceiling in the original terminal coordinates. For the
// initial state use its two input walls, which are already in those coordinates.
struct Ceiling {
    int a, b;
    double height;
    const Wall *initial=nullptr;
    double value(int x, const Vec& w, int mesh) const {
        if (initial) return initial->value(double(std::abs(x-a))/mesh);
        const int n=b-a;
        if (!n || 4*(x-a)<n || 4*(b-x)<n) return inf;
        const double p=double(x-a)/n, r=std::sqrt(p*(1-p)*n/mesh);
        return w[a]+p*(w[b]-w[a])-double(x-a)*(b-x)/(2.*mesh*mesh)+height*r;
    }
};

// Paired pilot on the same three-wall histories. Keep the signed winner
// and both children unchanged. Compare peak tests and a shorter horizon.
struct Witness {
    double exact=0, floor=0, crossing=0, grid128=0, grid512=0, two=0;
    double separate128=0, separate512=0, extra25=0;

    void tip(double stop, bool keep) {
        exact+=stop;
        floor+=stop;
        crossing+=stop;
        grid128+=stop;
        grid512+=stop;
        if (keep) {
            two+=stop;
            separate128+=stop;
            separate512+=stop;
        }
    }

    void node(const Vec& w, int a, int n, double len, double m, double v, double tau,
              double ideal, double pay_floor, double pay, bool keep) {
        // On an exact positive tie the pilot uses zero.
        const double base=m<=0 ? 9*ideal/16 : (m>tau && m!=v ? pay_floor : 0.);
        const double crossed=v>std::max(m,tau) ? ideal : 0.;
        const double threshold=m<=tau ? tau : std::ceil(40*m)/40;
        bool coarse=false, fine=false;
        if (len<6 && v>threshold) {
            for (int i=128;i<=384;++i) {
                const int j=(i*n+256)/512;
                if (4*j<n || 4*(n-j)<n) continue;
                const double p=double(j)/n, r=std::sqrt(len*p*(1-p));
                const double z=(w[a+j]-w[a]-p*(w[a+n]-w[a]))/r;
                if (-(len*r/2+z)>threshold) {
                    fine=true;
                    if (i%4==0) {coarse=true; break;}
                }
            }
        }

        // Bound the location-dependent bonus using a price independent of
        // location. It may overprice the bonus, giving a negative payment
        // without a crossing. Preserve that sign for the separated test.
        double price=0;
        if (len<6) {
            const double s2=len*len*len/16*(1-.25*std::clamp(2*m-1.5,0.,1.));
            price=m<=0 ? ideal-base : (m<=tau ? s2 : std::max(0.,2*m*std::sqrt(s2)-m*m));
        }
        const double miss=std::min(base,ideal-price);
        const double low=miss+(coarse ? price : 0.), high=miss+(fine ? price : 0.);
        const double q128=coarse ? ideal : base, q512=fine ? ideal : base;
        if (!(0<=base && base<=q128 && q128<=q512 && q512<=pay && crossed<=pay
              && low<=q128+1e-10 && low<=high && high<=q512+1e-10))
            throw std::logic_error("witness order");
        if (2<=len && len<5) extra25+=pay-base;
        exact+=pay;
        floor+=base;
        crossing+=crossed;
        grid128+=q128;
        grid512+=q512;
        if (keep) {
            two+=pay;
            separate128+=low;
            separate512+=high;
        }
    }
};

struct Memory {
    int mesh;
    const Vec& w;
    bool mid_states=false;
    // Export only descendants clear of both input walls in state 9 at
    // length 33. The left wall has reach zero and the right starts at 19.
    void export_state(int a, int b, int depth, int draw, Ceiling left,
                      Ceiling right, Ceiling extra) const {
        if (b>19*mesh) return;
        auto residual = [&](int j) {
            return w[j]-w[a]-double(j-a)/(b-a)*(w[b]-w[a]);
        };
        std::cout << 'd' << depth << "_p" << draw << "_i" << a << '_' << b
                  << ',' << double(b-a)/mesh;
        for (const auto& wall : {left,right,extra}) {
            if (wall.initial || wall.a==wall.b) {
                std::cout << ",,,,,";
                continue;
            }
            std::cout << ',' << double(wall.a-a)/mesh << ',' << double(wall.b-a)/mesh
                      << ',' << wall.height << ',' << residual(wall.a)
                      << ',' << residual(wall.b);
        }
        std::cout << '\n';
    }

    // Two-test score with early stopping, two endpoint walls, and one extra wall.
    using Triple=std::array<double,3>;
    Triple visit(int a, int b, int depth, Ceiling left, Ceiling right,
                 Ceiling extra={}, Ceiling departing={}, int draw=0,
                 Witness *witness=nullptr, int remaining=2) const {
        const int n=b-a;
        const double len=double(n)/mesh, stop=bias(len);
        if (len<=.67) {
            if (witness) witness->tip(stop,remaining>=0);
            return {stop,stop,stop};
        }
        if (!depth) return {};

        // Check domination on every interior mesh site. Only the incoming
        // split data enter the decision. Never inspect the child's path here.
        bool needOld=false, needExtra=false;
        for (int x=a+1; x<b; ++x) {
            const double old=departing.value(x,w,mesh), other=extra.value(x,w,mesh);
            if (std::min(old,other)==inf) continue;
            const double keep=std::min(left.value(x,w,mesh),right.value(x,w,mesh));
            if (old<keep && old<=other) needOld=true;
            if (other<keep && other<old) needExtra=true;
            if (needOld && needExtra) break;
        }
        const Ceiling pass=needOld ? departing : (needExtra ? extra : Ceiling{});
        // Do not export the discarded child or any descendants of it.
        if (needOld && needExtra) {
            draw=0;
            witness=nullptr;
        }
        if (draw && (mid_states ? 2<=len && len<5 : depth<=2))
            export_state(a,b,depth,draw,left,right,pass);
        double m=-inf, v=-inf, noise=0;
        int at=0;
        for (int j=(n+3)/4; j<=n-(n+3)/4; ++j) {
            const double p=double(j)/n, r=std::sqrt(len*p*(1-p));
            const double z=(w[a+j]-w[a]-p*(w[b]-w[a]))/r, d=len*r/2+z;
            if (d>m) {m=d; at=a+j; noise=z*z;}
            v=std::max(v,-d);
        }
        const double gain=stop-bias(double(at-a)/mesh)-bias(double(b-at)/mesh);
        const double small=std::sqrt(stop)-std::sqrt(3*len*len*len/64);
        // All contrasts nonpositive. Charge the whole bias on a crossing
        // and the squared minimum signal otherwise. No descendants are used.
        if (m<=0) {
            const double pay=v>small ? stop : 9*stop/16;
            if (witness) witness->node(w,a,n,len,m,v,small,stop,0,pay,remaining>0);
            return {pay,(needOld||needExtra) ? 0 : pay,(needOld&&needExtra) ? 0 : pay};
        }
        const double q=v<m ? std::min(gain,noise) : (v>std::max(m,small) ? gain : 0.);
        if (witness) {
            witness->node(w,a,n,len,m,v,small,gain,std::min(gain,noise),q,remaining>0);
            if (len<=2.25) --remaining;
        }
        const Ceiling current{a,b,m};
        const auto l=visit(a,at,depth-1,left,current,pass,right,draw,witness,remaining);
        const auto r=visit(at,b,depth-1,current,right,pass,left,draw,witness,remaining);
        return {q+l[0]+r[0], (needOld||needExtra) ? 0 : q+l[1]+r[1],
                (needOld&&needExtra) ? 0 : q+l[2]+r[2]};
    }
};

// Compute the means and standard errors of path-level scores and differences.
template<size_t N, class Sample>
void paired_trial(const State& state, Bridge& bridge, Vec& path, int mesh, int reps, Sample sample) {
    std::array<double,N> sum{},sq{};
    for (int i=0;i<reps;++i) {
        bridge.draw(mesh,path);
        const std::array<double,N> row=sample();
        for (size_t j=0;j<N;++j) {
            const double value=row[j]*L/state.s;
            sum[j]+=value;
            sq[j]+=value*value;
        }
    }
    for (size_t j=0;j<N;++j) {
        const double se=std::sqrt(std::max(0.,sq[j]-sum[j]*sum[j]/reps)/(reps*(reps-1.)));
        std::cout<<','<<sum[j]/reps<<','<<se;
    }
    std::cout<<'\n';
}

void witness_trial(const State& state, Bridge& bridge, Vec& path, int mesh, int reps) {
    const int end=state.s*mesh;
    Memory test{mesh,path};
    paired_trial<11>(state,bridge,path,mesh,reps,[&] {
        Witness x;
        const double score=test.visit(0,end,8,{0,0,0,&state.left},{end,0,0,&state.right},
                                      {},{},0,&x)[2];
        if (std::abs(x.exact-score)>1e-8 || x.separate512>x.two+1e-8
            || x.separate128>x.grid128+1e-8 || x.separate512>x.grid512+1e-8)
            throw std::logic_error("witness trace");
        return std::array<double,11>{score,x.floor,x.crossing,x.grid128,x.grid512,x.two,
                                     x.separate128,x.separate512,score-x.grid128,score-x.two,
                                     x.extra25};
    });
}

void memory_trial(const State& state, Bridge& bridge, Vec& path, int mesh, int reps) {
    const int end=state.s*mesh;
    Memory test{mesh,path};
    paired_trial<6>(state,bridge,path,mesh,reps,[&] {
        const auto scores=test.visit(0,end,8,{0,0,0,&state.left},{end,0,0,&state.right});
        const double full=Tree{mesh,path}.visit(0,end,bias(state.s),0).prefix;
        if (!(0<=scores[1] && scores[1]<=scores[2] && scores[2]<=scores[0]
              && scores[0]<=full+1e-8)) throw std::logic_error("wall score order");
        return std::array<double,6>{full,scores[0],scores[1],scores[2],
                                    scores[0]-scores[1],scores[0]-scores[2]};
    });
}

// At an off-knot midpoint check the free and excursion second moments.
// These fixed-seed diagnostics can catch mistakes in the contact factors
// and the interpolation. They do not bound the sampling error in a pilot.
void controls() {
    constexpr int s=5, mesh=16, reps=32768;
    for (bool flat : {false,true}) {
        Bridge bridge({s,{}, {},flat},1,24,8349+flat);
        Vec path(s*mesh+1);
        double sum=0;
        for (int j=0; j<reps; ++j) {
            bridge.draw(mesh,path);
            if (flat && *std::max_element(path.begin(),path.end())>0)
                throw std::logic_error("excursion above wall");
            const double x=path[s*mesh/2];
            sum += x*x;
        }
        const double expected=(flat ? 3. : 1.)*s/4;
        std::cout << (flat ? "excursion " : "free ") << sum/reps << " expected "
                  << expected << '\n';
        if (std::abs(sum/reps-expected)>.05*expected)
            throw std::logic_error("midpoint moment");
    }
}
// Two creating cuts, cart-gate §5. Inward displacement d
// means the current length is a/2-d. j is a times the relative excess
// of the signed maximum above the midpoint signal.
Wall contact48(double l, double d, double j, double shift) {
    const double a=2*(l+d), h=std::sqrt(1-4*d*d/(a*a));
    const double z=(1+j/a-h)*a*std::sqrt(a)/4;
    return {a,d,z,z*std::sqrt(a)*h/(2*l)-shift,a/4};
}

double debit48(const Wall& u) {
    double r=inf;
    const double h=u.length, d=u.d, m=4*u.z/(h*std::sqrt(h))+std::sqrt(1-4*d*d/(h*h));
    for (int i=0; i<=512; ++i) {
        const double t=(h/4-d)*i/512;
        auto radius=[&](double y){return std::sqrt(1-4*y*y/(h*h));};
        const double q=0.5-m/(2*(radius(d)+radius(d+t)));
        r=std::min(r,u.beta+q*(2*d+t)-0.2*t);
    }
    return std::clamp(-0.3-r,0.,13.);
}

// Give each leaf an allowance at its own parent. A pressure
// charge is needed only on the inherited side.
double reducedTarget(const State& st, double older, bool consecutive) {
    const double a=st.left.length, y=a-st.s;
    const double z=st.left.z;
    const double extra=std::max(0., z*z-10.24);
    const double pool=1.992-136/(3*a)+extra;
    const double share=y<48 ? pool/(2*1.087)+st.left.d/40 :
        (pool-.996+34/(3*y))/1.087;
    const double rate=(consecutive ? 9.2 : 23.)/a;
    return 3.001+L/st.s*(older*rate-share);
}

// Consecutive example in (18). Omit the parts of the two initial
// tests beyond the exterior quarters before conditioning on the pin.
// For --pair12 also fix the central, noiseless pin at 24 and
// use its first child. The opposite wall may still be active.
int childPair(int argc,char** argv,bool small) {
    if (argc!=8) return 1;
    const int d=std::stoi(argv[2]), rate=std::stoi(argv[4]), space=std::stoi(argv[5]);
    const int mesh=std::stoi(argv[6]), reps=std::stoi(argv[7]);
    const double z=std::stod(argv[3]);
    if (std::abs(d)>=(small ? 3 : 6) || !(std::abs(z)<=8) || rate<1 || rate>32 || space<4 || space>128 ||
        mesh<16 || mesh>8192 || mesh%rate || reps<2) return 1;
    auto left=contact48(24,0,1,0), right=contact48(48,1,0,left.beta);
    const int a=small ? 12 : 24;
    left.limit=6;
    right.limit=7;
    if (small) right={24.,0.,0.,0.,6.};
    const double w=z*std::sqrt((a*a/4-d*d)/double(a));
    if (left.value(a/2-d)<=w || right.value(a/2+d)<=w) return 1;
    std::cout<<d<<','<<z<<','<<rate<<','<<space<<','<<mesh<<','<<reps
             <<std::fixed<<std::setprecision(7);
    std::array<double,4> totals{};
    for(int side : {0,1}) {
        const int r=side ? -d : d, s=a/2-r;
        auto wall=side ? right : left;
        wall.beta-=w/s;
        State st{s,wall,{double(a),double(r),z,w/s,a/4.}};
        if (small) st.third=side ? left : right;
        const uint64_t seed=633151+side;
        Bridge bridge(st,rate,space,seed);
        Vec path(s*mesh+1);
        std::array<double,2> sum{},sq{};
        for(int i=0;i<reps;i++) {
            bridge.draw(mesh,path);
            const double score=Tree{mesh,path}.visit(0,s*mesh,bias(s),0).optimum;
            const double paid=Memory{mesh,path}.visit(0,s*mesh,8,
                  {0,0,0,&st.left},{s*mesh,0,0,&st.right})[0];
            for(int j : {0,1}) {
                const double x=3.001*s/L-(j ? paid : score);
                sum[j]+=x;
                sq[j]+=x*x;
            }
        }
        for(int j : {0,1}) {
            const double avg=sum[j]/reps, se2=std::max(0.,sq[j]-sum[j]*avg)/(reps*(reps-1.));
            std::cout<<','<<avg<<','<<std::sqrt(se2);
            totals[2*j]+=avg;
            totals[2*j+1]+=se2;
        }
    }
    for(int j : {0,1})std::cout<<','<<totals[2*j]<<','<<std::sqrt(totals[2*j+1]);
    std::cout<<'\n';
    return 0;
}

int gate48(int argc, char** argv) {
    if (argc!=11 && argc!=13) return 1;
    const int s=std::stoi(argv[2]), rate=std::stoi(argv[7]), space=std::stoi(argv[8]);
    const int mesh=std::stoi(argv[9]), reps=std::stoi(argv[10]);
    const double d=std::stod(argv[3]), j=std::stod(argv[4]);
    const double e=std::stod(argv[5]), k=std::stod(argv[6]);
    if (s<16 || s>=48 || s+d<24 || rate<1 || rate>32 || space<4 || space>128 ||
        mesh<16 || mesh>8192 || mesh%rate || reps<2) return 1;
    for (double x : {d,j,e,k}) if (!(std::abs(x)<=8)) return 1;
    const auto left=contact48(s,d,j,0);
    auto right=contact48(left.length,e,k,left.beta);
    if (argc==13) {
        const double arm=std::stod(argv[11]), offset=std::stod(argv[12]);
        if (!(arm>left.length && arm<=1.e6 && std::abs(offset)<=4)) return 1;
        right=contact48(arm,e,k,0);
        right.beta=offset;
    }
    for (auto u : {left,right}) {
        const double end=(u.length/4-u.d)*rate;
        if (std::round(end)!=end || std::abs(u.beta)>4 || u.value(s)<=0) return 1;
    }
    const State state{s,left,right};
    const uint64_t seed=633101+s;
    Bridge bridge(state,rate,space,seed);
    Vec path(s*mesh+1);
    const auto a=debit48(left), b=debit48(right);
    const double target=3.001+L/s*(.48*(a+b)-std::max(0.,1.68-.05*s));
    std::cout<<s<<','<<d<<','<<j<<','<<e<<','<<k<<','<<rate<<','<<space<<','<<mesh
             <<','<<reps;
    if (argc==13) std::cout<<','<<argv[11]<<','<<argv[12];
    std::cout<<','<<seed<<std::fixed<<std::setprecision(7)
             <<','<<a<<','<<b<<','<<target<<','<<reducedTarget(state,b,argc==11);
    paired_trial<2>(state,bridge,path,mesh,reps,[&] {
        const double score=Tree{mesh,path}.visit(0,s*mesh,bias(s),0).optimum;
        const double signedScore=Memory{mesh,path}.visit(0,s*mesh,8,
            {0,0,0,&state.left},{s*mesh,0,0,&state.right})[0];
        return std::array<double,2>{score,signedScore};
    });
    return 0;
}
} // namespace

int main(int argc, char** argv) {
    if (argc>1 && std::string(argv[1])=="--pair24") return childPair(argc,argv,false);
    if (argc>1 && std::string(argv[1])=="--pair12") return childPair(argc,argv,true);
    if (argc>1 && std::string(argv[1])=="--gate48") return gate48(argc,argv);
    if (argc==2 && std::string(argv[1])=="--check") {
        controls();
        return 0;
    }
    if (argc!=7 && argc!=8) return 1;
    const int s=std::stoi(argv[1]), id=std::stoi(argv[2]), rate=std::stoi(argv[3]);
    const int space=std::stoi(argv[4]), mesh=std::stoi(argv[5]), reps=std::stoi(argv[6]);
    if (s<32 || s>96 || id<0 || id>12 || rate<1 || rate>32 || space<4 || space>128
        || mesh<16 || mesh>8192 || mesh%rate || reps<2) return 1;
    const uint64_t seed=54200+100*s+id;
    Bridge bridge(scenario(s,id),rate,space,seed);
    Vec path(mesh*s+1);
    Tree tree{mesh,path};
    const bool mid_states=argc==8 && std::string(argv[7])=="--mid-states";
    if (mid_states || (argc==8 && std::string(argv[7])=="--states")) {
        if (s!=33 || id!=9) return 1;
        const State state=scenario(s,id);
        const int end=s*mesh;
        const Memory test{mesh,path,mid_states};
        std::cout << "name,length,a1,b1,m1,wa1,wb1,a2,b2,m2,wa2,wb2,a3,b3,m3,wa3,wb3\n"
                  << std::setprecision(std::numeric_limits<double>::max_digits10);
        for (int i=0; i<reps; ++i) {
            bridge.draw(mesh,path);
            test.visit(0,end,8,{0,0,0,&state.left},{end,0,0,&state.right},{},{},i+1);
        }
        return 0;
    }
    if (argc==8 && (std::string(argv[7])=="--witness" || std::string(argv[7])=="--walls")) {
        std::cout << s << ',' << id << ',' << rate << ',' << space << ',' << mesh << ','
                  << reps << ',' << seed << std::fixed << std::setprecision(7);
        const auto run=std::string(argv[7])=="--witness" ? witness_trial : memory_trial;
        run(scenario(s,id),bridge,path,mesh,reps);
        return 0;
    }
    if (argc==8) {
        const Credits table(argv[7]);
        std::array<double,8> total{};
        for (int i=0; i<reps; ++i) {
            bridge.draw(mesh,path);
            const double actual=tree.visit(0,s*mesh,bias(s),0).prefix;
            const auto c=tree.compare(0,s*mesh,8,table);
            if (!(actual+1e-8>=c[0] && c[0]+1e-8>=c[2] && c[2]+1e-8>=c[1] &&
                  c[2]+1e-8>=c[3] && c[0]+1e-8>=c[4]))
                throw std::logic_error("signed charge");
            total[0]+=actual;
            for (int k=0; k<7; ++k) total[k+1]+=c[k];
        }
        std::cout << s << ',' << id << ',' << rate << ',' << space << ',' << mesh
                  << ',' << reps << std::fixed << std::setprecision(7);
        for (double t:total) std::cout << ',' << t*L/s/reps;
        std::cout << '\n';
        return 0;
    }
    std::array<double,5> sum{}, squares{};
    for (int i=0; i<reps; ++i) {
        bridge.draw(mesh,path);
        const Cost c=tree.visit(0,s*mesh,bias(s),0);
        const double mid=path[s*mesh/2];
        const std::array<double,5> values{
            c.price*L/s,c.optimum*L/s,c.prefix*L/s,std::max(0.,c.optimum-c.price)*L/s,mid*mid};
        for (int k=0; k<5; ++k) {
            sum[k]+=values[k];
            squares[k]+=values[k]*values[k];
        }
    }
    std::cout << s << ',' << id << ',' << rate << ',' << space << ',' << mesh << ','
              << reps << ',' << seed << std::fixed << std::setprecision(7);
    for (int k=0; k<5; ++k)
        std::cout << ',' << sum[k]/reps << ','
                  << std::sqrt(std::max(0.,squares[k]-sum[k]*sum[k]/reps)/(reps*(reps-1.)));
    std::cout << '\n';
}
