// Deterministic floating-point quadrature for one and two signed cuts.
// See notes/cart-integral.md for the score and the finite-grid conventions.
#include <algorithm>
#include <array>
#include <cmath>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
constexpr int maxGrid=32, maxOrder=96;
constexpr double inf=std::numeric_limits<double>::infinity();
constexpr double truncation=8;
using Sites=std::array<double,maxGrid+1>;
using Weights=std::array<double,maxOrder>;
double bias(double l) { return l*l*l/12; }
double pdf(double x) { return 0.39894228040143268*std::exp(-0.5*x*x); }
double interval(double a,double b) {
    constexpr double u=0.70710678118654752;
    if (a>=b) return 0;
    if (b<0) return interval(-b,-a);
    return .5*(std::erfc(u*a)-std::erfc(u*b));
}

struct Rule {
    int size;
    Weights nodes{},weights{};
    explicit Rule(int n):size(n) {
        if (n<2 || n>maxOrder) throw std::invalid_argument("invalid quadrature order");
        for (int i=0;i<(n+1)/2;++i) {
            double x=std::cos(std::acos(-1.)*(i+.75)/(n+.5)),deriv=0;
            for (int k=0;;++k) {
                if (k>30) throw std::logic_error("Legendre root");
                double p=1,q=0;
                for (int j=1;j<=n;++j) {
                    const double next=((2*j-1)*x*p-(j-1)*q)/j;
                    q=p; p=next;
                }
                deriv=n*(x*p-q)/(x*x-1);
                if (std::abs(p/deriv)<2e-16) break;
                x-=p/deriv;
            }
            nodes[i]=-x; nodes[n-1-i]=x;
            weights[i]=weights[n-1-i]=2/((1-x*x)*deriv*deriv);
        }
    }
};

// All walls are in physical coordinates. The current noise chord is zero.
struct Wall {
    double a=0,b=0,m=0,wa=0,wb=0;
    double operator()(double x) const {
        if (a==b || x<a+(b-a)/4 || x>b-(b-a)/4) return inf;
        const double p=(x-a)/(b-a);
        return wa+p*(wb-wa)-(x-a)*(b-x)/2+m*std::sqrt(p*(1-p)*(b-a));
    }
};
struct State {
    std::string name;
    double length;
    std::array<Wall,3> wall;
    explicit State(const std::string& line) {
        std::istringstream input(line);
        std::string s;
        auto field=[&](){ if (!std::getline(input,s,',')) s.clear(); return s; };
        name=field();
        length=std::stod(field());
        if (length<=0) throw std::invalid_argument("length");
        for (Wall& w:wall) {
            const auto a=field();
            if (a.empty()) {for (int j=0;j<4;++j) field(); continue;}
            w={std::stod(a),std::stod(field()),std::stod(field()),std::stod(field()),std::stod(field())};
            if (!(w.a<=0 && w.b>=length)) throw std::invalid_argument("wall domain");
        }
    }
};
struct Node {
    int n,first,last;
    double length,stop,small;
    Sites r{},signal{};
    Node(int count,double h):n(count),first((n+3)/4),last(n-first),
        length(n*h),stop(bias(length)),small(std::sqrt(stop)/4) {
        for (int i=1;i<n;++i) {
            r[i]=std::sqrt(h*i*(n-i)/n);
            signal[i]=length*r[i]/2;
        }
    }
    bool tip() const {return length<=.67;}
    bool search(int i) const {return first<=i && i<=last;}
};
struct Totals {
    double recovered=0,one=0,full=0,lost=0,childError=0;
};

struct Solver {
    double h;
    Rule outer,inner;
    Sites incoming{},loose{},dropLeft{},dropRight{};
    Solver(const State& s,int n,int order,int space,double padding,int probes)
        :h(s.length/n),outer(order),inner(space) {
        for (int i=1;i<n;++i) {
            const double x=i*h,eps=padding*h*std::min(i,n-i);
            const double cap=std::min({s.wall[0](x),s.wall[1](x),s.wall[2](x)});
            incoming[i]=cap-eps;
            loose[i]=cap+eps;
        }
        for (int i=1;i<n;++i) {
            const int at=i*(probes/n);
            dropLeft[i]=threshold(s,probes,at,true,padding);
            dropRight[i]=threshold(s,probes,at,false,padding);
        }
    }

    // A witness requires a candidate to beat the retained old wall and
    // the other candidate, then beat the new ceiling. The last test is a
    // lower threshold on m. With padding, flag even separately possible
    // witnesses. Optional finer probes change only the discard decision.
    static double threshold(const State& s,int probes,int at,bool left,double padding) {
        double oldHeight=inf,extraHeight=inf;
        const double step=s.length/probes;
        for (int j=left ? 1 : at+1;j<(left ? at : probes);++j) {
            const double x=j*step,eps=padding*step*std::min(j,probes-j);
            const double keep=s.wall[left ? 0 : 1](x)+eps;
            const double old=s.wall[left ? 1 : 0](x),other=s.wall[2](x);
            auto height=[&](double w) {
                if (4*j<probes || 4*(probes-j)<probes) return -inf;
                const double r=std::sqrt(step*j*(probes-j)/probes);
                return s.length*r/2+(w-eps)/r;
            };
            if (old-eps<keep && old-eps<=other+eps) oldHeight=std::min(oldHeight,height(old));
            if (other-eps<keep && other-eps<old+eps) extraHeight=std::min(extraHeight,height(other));
        }
        return std::max(oldHeight,extraHeight);
    }

    // Forward Gaussian transitions of the standardized bridge. Integrate the
    // final constrained site by its conditional CDF. Free sites are skipped.
    double mass(const Node& d,const Sites& top,const Sites* bottom=nullptr) const {
        Sites lo,hi;
        int last=0;
        for (int i=1;i<d.n;++i) {
            lo[i]=bottom ? (*bottom)[i]/d.r[i] : -inf;
            hi[i]=top[i]/d.r[i];
            if (lo[i]>=hi[i]) return 0;
            if (hi[i]<inf || lo[i]>-inf) last=i;
        }
        if (!last) return 1;
        Weights x{},p{},next{};
        int prev=0;
        for (int i=1;i<=last;++i) {
            if (hi[i]==inf && lo[i]==-inf) continue;
            const double rho=std::sqrt(double(prev*(d.n-i))/(i*(d.n-prev)));
            const double sd=std::sqrt(1-rho*rho);
            if (i==last) {
                if (!prev) return interval(lo[i],hi[i]);
                double result=0;
                for (int j=0;j<inner.size;++j)
                    result+=p[j]*interval((lo[i]-rho*x[j])/sd,(hi[i]-rho*x[j])/sd);
                return result;
            }
            const double l=std::max(-truncation,lo[i]),r=std::min(truncation,hi[i]);
            if (l>=r) return 0;
            const double mid=(r+l)/2,half=(r-l)/2;
            for (int j=0;j<inner.size;++j) {
                const double y=mid+half*inner.nodes[j];
                double v=0;
                if (!prev) v=pdf(y);
                else for (int k=0;k<inner.size;++k)
                    v+=p[k]*pdf((y-rho*x[k])/sd)/sd;
                next[j]=v*half*inner.weights[j];
            }
            for (int j=0;j<inner.size;++j) {
                x[j]=mid+half*inner.nodes[j];
                p[j]=next[j];
            }
            prev=i;
        }
        throw std::logic_error("missing terminal site");
    }

    struct Side {
        double upper,match,survive,tip=0,next=0,lost=0,error=0;
    };
    Side side(const Node& d,int i,double m,double z,const Sites& cap,bool left,bool two) const {
        const Node child(left ? i : d.n-i,h);
        Sites top,bot;
        for (int j=1;j<child.n;++j) {
            const int k=left ? j : i+j;
            const double pin=d.r[i]*z*(left ? double(j)/i : double(d.n-k)/(d.n-i));
            top[j]=cap[k]-pin;
            if (d.search(k)) top[j]=std::min(top[j],d.r[k]*(m-d.signal[k])-pin);
        }
        auto lower_test=[&](double y) {
            if (m < -y) return 0.;
            for (int j=1;j<child.n;++j) {
                const int k=left ? j : i+j;
                const double pin=d.r[i]*z*(left ? double(j)/i : double(d.n-k)/(d.n-i));
                bot[j]=d.search(k) ? d.r[k]*(-y-d.signal[k])-pin : -inf;
            }
            return mass(child,top,&bot);
        };
        Side s{mass(child,top),0,0};
        if (m>0) s.match=lower_test(m);
        s.survive=m>=d.small ? s.match : lower_test(d.small);
        if (m<=0) return s;
        if (child.tip()) s.tip=child.stop;
        else if (two && child.n>1 && s.upper>0) {
            const Totals t=integrate(child,top,false);
            s.next=t.one;
            if (m>(left ? dropLeft[i] : dropRight[i])) s.lost=s.next;
            s.error=std::abs(t.recovered-s.upper);
        }
        return s;
    }

    // Split at the local payoff changes and contacts with fixed caps.
    // A nested child score may have further changes as its pin varies.
    Totals integrate(const Node& d,const Sites& cap,bool two) const {
        Totals total;
        if (d.tip() || d.n<2) {
            total.recovered=mass(d,cap);
            total.full=total.one=d.tip() ? d.stop*total.recovered : 0;
            return total;
        }
        std::vector<double> points{-d.small,0,d.small};
        for (int i=d.first;i<=d.last;++i) {
            const double u=d.signal[i]+cap[i]/d.r[i];
            if (std::isfinite(u)) {
                points.push_back(u); points.push_back(-u);
            }
        }
        // For each t, min(G,z²) changes formula at m=0 and m=2*signal[t].
        // Include both discard thresholds even if they use a finer mesh.
        for (int i=d.first;i<=d.last;++i) {
            const double signal=d.signal[i],low=signal-truncation;
            const double high=signal+std::min(truncation,cap[i]/d.r[i]);
            if (high<=low) continue;
            std::vector<double> stops{low,high};
            for (double x:points) if (low<x && x<high) stops.push_back(x);
            if (two)
                for (double x:{dropLeft[i],dropRight[i]})
                    if (low<x && x<high) stops.push_back(x);
            if (2*signal<high) stops.push_back(2*signal);
            std::sort(stops.begin(),stops.end());
            for (size_t w=1;w<stops.size();++w) {
                const double start=stops[w-1],width=stops[w]-start;
                const int parts=int(std::ceil(width/2));
                for (int p=0;p<parts;++p) {
                    const double half=width/(2*parts),mid=start+(2*p+1)*half;
                    for (int j=0;j<outer.size;++j) {
                        const double m=mid+half*outer.nodes[j],z=m-signal;
                        const double weight=half*outer.weights[j]*pdf(z);
                        const Side l=side(d,i,m,z,cap,true,two);
                        const Side r=side(d,i,m,z,cap,false,two);
                        const double P=l.upper*r.upper, H=l.survive*r.survive;
                        const double charge=m<=0 ? d.stop*(P-7*H/16) :
                            std::min(signal*signal,z*z)*l.match*r.match+
                            signal*signal*(P-H)+(l.tip+r.tip)*P;
                        total.recovered+=weight*P;
                        total.one+=weight*charge;
                        total.full+=weight*(charge+l.next*r.upper+r.next*l.upper);
                        total.lost+=weight*(l.lost*r.upper+r.lost*l.upper);
                        total.childError+=weight*(l.error*r.upper+r.error*l.upper);
                    }
                }
            }
        }
        return total;
    }
};
} // namespace

int main(int argc,char** argv) {
    if (argc<5 || argc>8) {
        std::cerr<<"usage: integral wall_states.csv cells height_order space_order [padding [name [probes]]]\n";
        return 1;
    }
    const int n=std::stoi(argv[2]),q=std::stoi(argv[3]),p=std::stoi(argv[4]);
    if (n<2 || n>maxGrid) throw std::invalid_argument("grid size");
    std::ifstream file(argv[1]);
    std::string line;
    if (!std::getline(file,line)) throw std::runtime_error("missing states");
    std::cout<<"name,n,height_order,space_order,D,mass_error,child_error,one,three,full,loss,padding,loose,one_lo,one_hi,two_lo,two_hi,probes\n";
    bool found=false;
    while (std::getline(file,line)) {
        const State s(line);
        if (argc>=7 && s.name!=argv[6]) continue;
        found=true;
        const double eta=argc>=6 ? std::stod(argv[5]) : 0.;
        if (!(eta>=0 && eta<=1)) throw std::invalid_argument("invalid padding");
        const int probes=argc==8 ? std::stoi(argv[7]) : n;
        if (probes<n || probes>1000000 || probes%n)
            throw std::invalid_argument("probes must be a multiple of grid size up to 1000000");
        Solver solver(s,n,q,p,eta,probes);
        const Node root(n,solver.h);
        const double D=solver.mass(root,solver.incoming);
        if (!(D>0)) throw std::logic_error("zero survival");
        const double U=eta>0 ? solver.mass(root,solver.loose) : D;
        const Totals t=solver.integrate(root,solver.incoming,true);
        std::cout<<s.name<<','<<n<<','<<q<<','<<p<<std::setprecision(14)<<','
                 <<D<<','<<std::abs(t.recovered-D)/D<<','<<t.childError/D<<','
                 <<t.one/D<<','<<(t.full-t.lost)/D<<','<<t.full/D<<','<<t.lost/D<<','
                 <<eta<<','<<U<<','<<t.one/U<<','<<(t.one+root.stop*(U-D))/U<<','
                 <<(t.full-t.lost)/U<<','<<(t.full+root.stop*(U-D))/U<<','<<probes<<std::endl;
    }
    return found ? 0 : 1;
}
