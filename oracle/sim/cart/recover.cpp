// A branch of the localized high-level CART search, compared with
// the corresponding half root. Usage: ./recover cells_per_length levels reps seed
// Brownian bridge totals are sampled in physical units. Only the central
// windows are meshed. This is a coupling diagnostic, not a risk estimator.
#include <algorithm>
#include <array>
#include <cmath>
#include <iomanip>
#include <iostream>
#include <random>
#include <stdexcept>
#include <utility>
#include <vector>

constexpr double w=6.;
const double T=32*std::cbrt(6.); // 16 matched blocks
struct Normal { double mu, sd; };
struct State {
    double length, left, right, wl, wr, gap;
    double width() const { return length-left-right; }
    double total() const { return wl+gap+wr; }
    Normal central() const {
        double p=2*w/width();
        return {p*gap,std::sqrt(2*w*(1-p))};
    }
    Normal side(bool keepLeft, double dist, double x) const {
        double a=dist-w-(keepLeft?left:right);
        double p=a/(width()-2*w);
        if (!(p>0 && p<1)) throw std::runtime_error("overlapping windows");
        return {p*(gap-x),std::sqrt(a*(1-p))};
    }
};

struct Trial {
    bool earlyMiss=false, miss=false, edge=false;
    int joined=0;
    double unmatched=0;
};

struct Sampler {
    std::mt19937_64 rng;
    std::normal_distribution<double> normal;
    int half;
    std::vector<double> path;
    Sampler(int cells, unsigned long long seed)
        : rng(seed), half(int(w*cells)), path(2*half+1) {}
    double uniform() { return std::generate_canonical<double,53>(rng); }
    double z() { return normal(rng); }

    // Maximal coupling of two centered normals given the first draw.
    // On rejection sample the second residual density using a mixture
    // of phi and z^2 phi, efficient even for almost equal variances.
    double rescale(double a, double s, double t) {
        if (s==t) return a;
        double r=s/t;
        if (std::log(uniform())<=std::log(r)+0.5*(1-r*r)*(a/s)*(a/s)) return a;
        double c=std::log(t/s), d=0.5*(1-(t/s)*(t/s));
        for (;;) {
            double v=z();
            if (uniform()*(std::abs(c)+std::abs(d))>std::abs(c)) {
                double y=z(), u=z();
                v=std::copysign(std::sqrt(v*v+y*y+u*u),v);
            }
            double h=c+d*v*v;
            if (h<0 && uniform()*(std::abs(c)+std::abs(d)*v*v)<-std::expm1(h))
                return t*v;
        }
    }
    // Shift using maximal reflection, then change variance.
    std::pair<double,double> pair(Normal a, Normal b) {
        double v=z(), x=a.mu+a.sd*v, delta=(b.mu-a.mu)/a.sd;
        bool hit=std::log(uniform())<=delta*(v-0.5*delta);
        double y=hit?x:b.mu-a.sd*v;
        double u=y-b.mu, u2=rescale(u,a.sd,b.sd);
        return {x,u==u2?y:b.mu+u2};
    }
    void bridge() {
        double step=std::sqrt(w/half);
        for (int j=1;j<=2*half;++j) path[j]=path[j-1]+step*z();
        for (int j=1;j<2*half;++j) path[j]-=path.back()*j/(2*half);
        path.back()=0;
    }
    double inc(int j, double x) const { return path[j]+x*(double(j)/(2*half)); }
    int winner(double l, double total, double before, double center, double x) const {
        double best=-INFINITY;
        int k=-1;
        for (int j=0;j<=2*half;++j) {
            double d=center-l/2+w*(j-half)/half;
            double s=std::sqrt(1-4*(d/l)*(d/l));
            double b=before+inc(j,x)-(0.5+d/l)*total;
            // Absolute scaled score minus the constant l^2/8.
            double val=b/s-d*d/(2*(1+s));
            val=std::max(val,-l*l/4-val);
            if (val>best) { best=val; k=j; }
        }
        return k;
    }
    State child(const State& s, bool left, double dist, double x, double side, int j) const {
        double width=w*(left?j:2*half-j)/half;
        if (left) return {dist-w+width,s.left,width,s.wl,inc(j,x),side};
        return {dist-w+width,width,s.right,x-inc(j,x),s.wr,side};
    }

    Trial run(int n) {
        Trial out;
        double r=std::ldexp(T,n);
        // One extra root cut. Initially both experiments use the same
        // increments on the chosen nominal half.
        double lsum=std::sqrt(r-w)*z(), rsum=std::sqrt(r-w)*z(), x=std::sqrt(2*w)*z();
        bridge();
        int j=winner(2*r,lsum+x+rsum,lsum,r,x);
        out.edge=(j==0 || j==2*half);
        bool left=rng()&1;
        State root{2*r,0,0,0,0,lsum+x+rsum};
        State a=child(root,left,r,x,left?lsum:rsum,j);
        State b=child(root,left,r,x,left?lsum:rsum,half);
        bool sameL=left || j==half, sameR=!left || j==half;
        if (sameL && sameR) return out;
        for (int step=1;step<=n;++step) {
            left=rng()&1;
            double da=a.length/2, db=b.length/2;
            // Every third level try to match the retained child's length.
            if (step%3==0 && std::abs(da-db)<=w/2) db=da;
            auto [xa,xb]=pair(a.central(),b.central());
            auto [ga,gb]=pair(a.side(left,da,xa),b.side(left,db,xb));
            bridge();
            auto search=[&](const State& s, double d, double u, double g) {
                double before=left?s.wl+g:s.total()-s.wr-g-u;
                int k=winner(s.length,s.total(),before,left?d:s.length-d,u);
                if (k==0 || k==2*half) out.edge=true;
                return k;
            };
            int ia=search(a,da,xa,ga), ib=search(b,db,xb,gb);
            if (ia!=ib) {
                out.miss=true;
                if (step<=3) out.earlyMiss=true;
            }
            a=child(a,left,da,xa,ga,ia);
            b=child(b,left,db,xb,gb,ib);
            // Equal index and total with a shared bridge give identical
            // increments on the whole new endpoint strip.
            (left?sameR:sameL)=(ia==ib && xa==xb);
            if (sameL && sameR && ga==gb && a.length==b.length) {
                out.joined=step;
                return out;
            }
        }
        out.joined=n+1;
        out.unmatched=b.length/T;
        return out;
    }
};

int main(int argc, char** argv) {
    if (argc!=5) return 1;
    int cells=std::stoi(argv[1]), n=std::stoi(argv[2]), reps=std::stoi(argv[3]);
    if (cells<1 || cells>100000 || n<3 || n>24 || n%3 || reps<2) return 1;
    Sampler s(cells,std::stoull(argv[4]));
    int early=0, remains=0, miss=0, failed=0, edge=0, first=0, late=0;
    double sum=0, sq=0;
    for (int k=0;k<reps;++k) {
        auto t=s.run(n);
        bool bad=t.joined>n;
        early+=t.earlyMiss;
        remains+=t.earlyMiss && bad;
        first+=t.joined>3;
        late+=t.joined>3 && !bad;
        miss+=t.miss;
        failed+=bad;
        edge+=t.edge;
        sum+=t.unmatched;
        sq+=t.unmatched*t.unmatched;
    }
    double mean=sum/reps;
    std::cout << cells << ',' << n << ',' << reps << ',' << argv[4] << ','
              << first << ',' << late << ',' << early << ',' << remains << ','
              << miss << ',' << failed << ',' << edge << ',' << std::setprecision(9)
              << mean << ',' << std::sqrt(std::max(0.,sq/reps-mean*mean)/(reps-1)) << '\n';
    return 0;
}
