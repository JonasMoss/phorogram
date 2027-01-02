// Deterministic diagnostic for the joint winner density in cart-spine.md.
// Polygon interpolation, Gaussian quadrature, normal tails and floating
// point are *not* enclosed. No random input.
#include <algorithm>
#include <cmath>
#include <iomanip>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
using std::vector;
const double pi = std::acos(-1.);
double phi(double x) { return std::exp(-x*x/2)/std::sqrt(2*pi); }
struct Point { double x, weight; };
// Gauss-Legendre nodes on [0,1].
vector<Point> rule(int n) {
    vector<Point> grid;
    for (int i=0;i<n;++i) {
        double x=std::cos(pi*(i+.75)/(n+.5)), deriv=0;
        for (int it=0;it<12;++it) {
            double a=1,b=x;
            for (int j=2;j<=n;++j) {
                double next=((2*j-1)*x*b-(j-1)*a)/j;
                a=b; b=next;
            }
            deriv=n*(x*b-a)/(x*x-1);
            double dx=b/deriv;
            x-=dx;
            if (std::abs(dx)<1e-15) break;
        }
        grid.push_back({(x+1)/2,1/((1-x*x)*deriv*deriv)});
    }
    return grid;
}

struct End { double t,w; int sign=0; }; // contact with upper (+) or lower (-) wall
struct Box { double lo,hi; };
struct Span {
    End a,b;
    double length() const { return b.t-a.t; }
    double chord(double x) const { return a.w+(x-a.t)*(b.w-a.w)/length(); }
    double sd(double x) const { return std::sqrt((x-a.t)*(b.t-x)/length()); }
};
struct Wall {
    Span span;
    double height;
    double start() const { return span.a.t+span.length()/4; }
    double finish() const { return span.b.t-span.length()/4; }
    bool active(double t) const { return start()<=t && t<=finish(); }
    Box band(double x) const {
        const double base=span.chord(x)-(x-span.a.t)*(span.b.t-x)/2;
        const double delta=height*span.sd(x);
        return {base-delta,base+delta};
    }
};
using History=vector<Wall>;
End split(Span s,double p,double z,History& walls) {
    const double t=s.a.t+p*s.length(), h=s.sd(t);
    const double m=z+s.length()*h/2;
    walls.push_back({s,std::abs(m)});
    return {t,s.chord(t)+z*h,m>0 ? 1 : -1};
}
Box bounds(const History& walls,double activeAt,double x) {
    Box b{-INFINITY,INFINITY};
    for (const auto& wall:walls) if (wall.active(activeAt)) {
        const Box w=wall.band(x);
        b.lo=std::max(b.lo,w.lo); b.hi=std::min(b.hi,w.hi);
    }
    return b;
}
vector<double> edges(Span s,const History& walls) {
    vector<double> v{s.a.t,s.b.t};
    for (const auto& w:walls)
        for (double t:{w.start(),w.finish()})
            if (s.a.t<t && t<s.b.t) v.push_back(t);
    std::sort(v.begin(),v.end());
    v.erase(std::unique(v.begin(),v.end()),v.end());
    return v;
}

// Bridge in an affine strip. Coordinates u and v are fractions of
// the two endpoint widths measured from the same wall. At most one
// endpoint touches. Reverse time and reflect as needed to put it at u=0.
double strip(double u,double v,double D,bool contact) {
    if (D<1) {
        double sum=0;
        for (int k=1;k<=4;++k) {
            const double t=pi*k;
            sum+=(contact ? t : std::sin(t*u))*std::sin(t*v)*std::exp(-t*t/(2*D));
        }
        return 2*std::sqrt(2*pi/D)*std::exp(D*(v-u)*(v-u)/2)*sum;
    }
    if (contact) {
        double sum=v;
        for (int k=1;k<=4;++k) {
            sum+=(2*k+v)*std::exp(-2*D*k*(k+v))+(v-2*k)*std::exp(-2*D*k*(k-v));
            if (2*D*k*(k-v)>42) break;
        }
        return 2*D*sum;
    }
    // Direct images, including both reflections at the nearest walls.
    double sum=1-std::exp(-2*D*u*v)-std::exp(-2*D*(1-u)*(1-v));
    if (2*D*(1-std::abs(v-u))>42) return sum;
    for (int k=1;k<=4;++k) {
        sum+=std::exp(-2*D*k*(k+v-u))+std::exp(-2*D*k*(k+u-v))
            -std::exp(-2*D*(k+u)*(k+v))-std::exp(-2*D*(k+1-u)*(k+1-v));
    }
    return sum;
}
double stay(Box a,Box b,double x,double y,int start,int end,double dt) {
    if (std::isinf(a.hi)) {
        if (start || end) throw std::logic_error("missing contact");
        return 1;
    }
    if (end) {
        if (start) throw std::logic_error("subdivide double contacts");
        return stay(b,a,y,x,end,0,dt);
    }
    double A=a.hi-a.lo, B=b.hi-b.lo;
    if (!(A>0 && B>0 && y>b.lo && y<b.hi)) return 0;
    if (start) {
        if (std::abs(x-(start==1 ? a.hi : a.lo))>1e-8) return 0;
        return std::max(0.,strip(0,(start==1 ? b.hi-y : y-b.lo)/B,A*B/dt,true)/A);
    }
    if (!(x>a.lo && x<a.hi)) return 0;
    return std::max(0.,strip((x-a.lo)/A,(y-b.lo)/B,A*B/dt,false));
}

struct Site { double w,z,weight; };
struct Heat {
    int steps;
    vector<Point> space;

    // Free bridge at each knot, parametrized in marginal standard deviations.
    double mass(Span s,const History& walls) const {
        const auto e=edges(s,walls);
        vector<double> knots{s.a.t};
        for (size_t i=1;i<e.size();++i) {
            const double a=e[i-1],b=e[i];
            int n=std::max(2,int(std::ceil(steps*(b-a)/s.length())));
            if (std::isinf(bounds(walls,(a+b)/2,a).hi)) n=1;
            for (int j=1;j<n;++j) knots.push_back(a+(b-a)*j/n);
            knots.push_back(b);
        }
        vector<Site> row{{s.a.w,0,1}}, next;
        for (size_t i=1;i<knots.size();++i) {
            double a=knots[i-1],b=knots[i],mid=(a+b)/2;
            Box l=bounds(walls,mid,a),r=bounds(walls,mid,b);
            int start=i==1 ? s.a.sign : 0;
            if (i+1==knots.size()) {
                double total=0;
                for (const auto& t:row)
                    total+=t.weight*stay(l,r,t.w,s.b.w,start,s.b.sign,b-a);
                return total;
            }
            Box other=bounds(walls,(b+knots[i+1])/2,b);
            const double h=s.sd(b),center=s.chord(b);
            const double lo=std::max(-8.,(std::max(r.lo,other.lo)-center)/h);
            const double hi=std::min(8.,(std::min(r.hi,other.hi)-center)/h);
            if (lo>=hi) return 0;
            const double rho=std::sqrt((a-s.a.t)*(s.b.t-b)/((b-s.a.t)*(s.b.t-a)));
            const double sd=std::sqrt(1-rho*rho);
            next.clear();
            for (const auto& q:space) {
                double z=lo+(hi-lo)*q.x,w=center+z*h,weight=0;
                for (const auto& t:row) {
                    double v=(z-rho*t.z)/sd;
                    if (std::abs(v)>9) continue;
                    weight+=t.weight*phi(v)/sd*stay(l,r,t.w,w,start,0,b-a);
                }
                next.push_back({w,z,weight*q.weight*(hi-lo)});
            }
            row.swap(next);
        }
        throw std::logic_error("empty span");
    }
};

struct State {
    Span node;
    History walls;
    // Follow a prescribed split, leaving the other child behind.
    void descend(double p,double z,bool right) {
        auto c=split(node,p,z,walls);
        if (right) node.a=c; else node.b=c;
    }
};

struct Result { double mass=0, simple=0, negative=0; };
Result integrate(const Heat& heat,const State& state,int np,int nz) {
    auto s=state.node;
    auto walls=state.walls;
    const auto locations=rule(np), noise=rule(nz);
    const double l=s.length();
    auto breaks=edges({{s.a.t+l/4,0},{s.b.t-l/4,0}},walls);
    Result out;
    for (size_t i=1;i<breaks.size();++i) for (const auto& x:locations) {
        // Flatten both endpoint singularities of the location density.
        const double u=(1-std::cos(pi*x.x))/2;
        const double t=breaks[i-1]+(breaks[i]-breaks[i-1])*u;
        const double dt=(breaks[i]-breaks[i-1])*(pi/2)*std::sin(pi*x.x)*x.weight;
        const double p=(t-s.a.t)/l, h=s.sd(t), signal=l*h/2;
        const Box box=bounds(walls,t,t);
        const double lo=std::max(-7.,(box.lo-s.chord(t))/h);
        const double hi=std::min(7.,(box.hi-s.chord(t))/h);
        if (lo>=hi) continue;
        vector<double> zs{lo,hi};
        for (double z:{-signal,0.,signal}) if (lo<z && z<hi) zs.push_back(z);
        std::sort(zs.begin(),zs.end());
        for (size_t k=1;k<zs.size();++k) for (const auto& y:noise) {
            const double z=zs[k-1]+(zs[k]-zs[k-1])*y.x;
            const auto c=split(s,p,z,walls);
            const double left=heat.mass({s.a,c},walls),right=heat.mass({c,s.b},walls);
            walls.pop_back();
            const double w=dt/2*(zs[k]-zs[k-1])*y.weight*phi(z)*left*right;
            out.mass+=w;
            out.simple+=w*std::min(z*z,signal*signal);
            if (c.sign<0) out.negative+=w;
        }
    }
    return out;
}
} // namespace

int main(int argc,char** argv) {
    if (argc!=6) return 1;
    int test=std::stoi(argv[1]),steps=std::stoi(argv[2]),nx=std::stoi(argv[3]);
    int np=std::stoi(argv[4]),nz=std::stoi(argv[5]);
    if (test<0 || test>4 || steps<2 || nx<4 || np<2 || nz<2) return 1;
    const double L=2*std::cbrt(6.);
    State s{{{0,0},{2*L,0}},{}};
    if (test==0) s.node.b.t=L;
    if (test==1 || test==2) s.descend(.5,1,false);
    if (test==2) s.descend(.55,.5,true);
    if (test==3) s.node.b.t=.45*L;
    if (test==4) {
        // Sign reversed at the interior contact.
        s.descend(.5,1,false);
        s.descend(.55,-3,true);
    }
    Heat heat{steps,rule(nx)};
    double base=heat.mass(s.node,s.walls);
    if (!(base>0 && std::isfinite(base))) throw std::logic_error("empty history");
    auto out=integrate(heat,s,np,nz);
    std::cout<<test<<','<<steps<<','<<nx<<','<<np<<','<<nz<<std::fixed<<std::setprecision(8)
             <<','<<base<<','<<out.mass/base<<','<<out.simple/base<<','<<out.negative/base<<'\n';
}
