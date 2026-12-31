// Continuous-height range DP by sweeping possible slopes. See constant-c.md §3.
// g++ -std=c++17 -O3 -ffp-contract=off -fopenmp precision.cpp -o precision
#define RANGES_NO_MAIN
#include "ranges.cpp"
#include <stdexcept>

namespace {
constexpr double inf = numeric_limits<double>::infinity();
constexpr double pad = 1e-9;

// The two tangents from a source to a suffix bound all slopes ending there.
// Build persistent lower and upper hulls by prepending one time at a time.
template<bool upper>
struct Suffix {
    const vector<Site>& w;
    vector<int> link;
    double height(int k) const { return upper ? w[k].hi : w[k].lo; }
    int tangent(int k, double t, double x) const {
        for (int m=link[k]; m<int(w.size()); m=link[k]) {
            double a=(height(m)-x)*(w[k].t-t), b=(height(k)-x)*(w[m].t-t);
            if (upper ? a<b : a>b) break;
            k=m;
        }
        return k;
    }
    explicit Suffix(const vector<Site>& sites):w(sites),link(w.size(),w.size()) {
        for (int i=int(w.size())-2; i>=0; --i)
            link[i]=tangent(i+1,w[i].t,height(i));
    }
};

// All slopes in a region have the same hits so far. At a future hit a
// distance d from the source the noise since the source is just d*m*m.
// A missed cell gives an affine constraint in the next hit time. Keep
// at most one such constraint per side. Dropping one only weakens pruning.
struct Region {
    double lo, hi, prev, price;
    double lower=-inf, upper=inf, rise=0, fall=0;
};

// A known solution reaching an endpoint of the current cell can move just
// its last height. Discard an interval only if this competitor is cheaper
// throughout. Check the ends and any interior minimum of the difference.
bool dominated(const State& alt, double h, double d, double B, double l, double r) {
    if (alt.cost >= B+d*max(l*l,r*r)) return false;
    auto cheaper = [&](double m) {
        double v=d*(m-h);
        return B+d*m*m > alt.cost+2*alt.slope*v+v*v/alt.last+pad;
    };
    if (!cheaper(l) || !cheaper(r)) return false;
    if (alt.last<=d) return true;
    double z=(alt.slope*alt.last-d*h)/(alt.last-d);
    return z<=l || z>=r || cheaper(z);
}

// A free end can reach its first fixed height horizontally. Charge the
// cubic term between all hits, including the first and last boundaries.
double horizontal(const vector<Site>& w, int i, int dir, double x,
                  double cutoff, double& first) {
    int end=dir>0 ? int(w.size())-1 : 0;
    int last=i;
    double cost=0;
    for (int k=i+dir; ; k+=dir) {
        if (k!=end && !(w[k].lo<=x && x<=w[k].hi)) {
            if ((k&15)==0 && cost+cube(abs(w[k].t-w[last].t))>=cutoff)
                return cutoff;
            continue;
        }
        double gap=abs(w[k].t-w[last].t);
        cost+=cube(gap);
        if (last==i) first=gap;
        if (k==end || cost>=cutoff) return cost;
        last=k;
    }
}

// Both boundary conditions can use the same slope intervals. Carry the
// difference of the two source prices through the straight run. A common
// interval can only be discarded when neither optimum needs it.
template<bool both>
Result joint(const vector<Site>& w, double burn, double& answer) {
    const int n=w.size();
    Suffix<false> lower(w);
    Suffix<true> upper(w);
    vector<State> dp(2*n), free_dp(both ? 2*n : 0);
    dp[0].cost=0;
    vector<Region> work, next;
    answer=cube(w.back().t);
    // An explicit free partition (lower endpoints about a unit apart)
    // caps the horizontal suffix searches even at the first source.
    if (both) {
        double price=0;
        int k=0;
        for (int j=1; j<n; ++j) {
            double d=w[j].t-w[k].t;
            if (d<1 && j+1<n) continue;
            double gap=w[j].lo-w[k].lo;
            price+=cube(d)+(k && j+1<n ? gap*gap/d : 0);
            k=j;
        }
        answer=min(answer,price+pad);
    }
    for (int i=0; i<n-1; ++i) for (int a=0; a<=int(w[i].lo!=w[i].hi); ++a) {
        State& s=dp[2*i+a];
        double x=a ? w[i].hi : w[i].lo;
        State& f=both && i ? free_dp[2*i+a] : s;
        if (both && i) {
            double first=0;
            double start=horizontal(w,i,-1,x,f.cost,first);
            if (start<f.cost) f={start,0,first,0};
            if (f.cost<answer)
                answer=min(answer,f.cost+horizontal(w,i,1,x,answer-f.cost,first));
        }
        if (!isfinite(s.cost) || !isfinite(f.cost)) throw runtime_error("unreachable range endpoint");
        double t=w[i].t, p=s.slope;
        bool bend=w[i].lo!=w[i].hi;
        double lo=bend && a ? min(p,f.slope)-pad : -inf;
        double hi=bend && !a ? max(p,f.slope)+pad : inf;
        double offset=f.cost-s.cost;
        work.clear();
        work.push_back({lo,hi,t,s.cost});
        int kl=i, ku=i;
        double min_slope=0, max_slope=0;
        for (int j=i+1; j<n && !work.empty(); ++j) {
            double d=w[j].t-t, dt=w[j].t-w[j-1].t;
            double L=(w[j].lo-x)/d, U=(w[j].hi-x)/d;
            if (kl<j) {
                kl=lower.tangent(j,t,x);
                min_slope=(w[kl].lo-x)/(w[kl].t-t)-pad;
            }
            if (ku<j) {
                ku=upper.tangent(j,t,x);
                max_slope=(w[ku].hi-x)/(w[ku].t-t)+pad;
            }
            next.clear();
            for (auto v:work) {
                v.lower+=dt*v.rise;
                v.upper-=dt*v.fall;
                v.lo=max(v.lo,max(min_slope,v.lower));
                v.hi=min(v.hi,min(max_slope,v.upper));
                if (v.hi<v.lo) continue;
                double gap=w[j].t-v.prev;
                if (v.lo<L) {
                    auto q=v;
                    q.hi=min(q.hi,L);
                    if (L<q.upper) {
                        q.upper=L+pad/d;
                        q.fall=gap/(2*d);
                    }
                    next.push_back(q);
                }
                if (v.hi>U) {
                    auto q=v;
                    q.lo=max(q.lo,U);
                    if (U>q.lower) {
                        q.lower=U-pad/d;
                        q.rise=gap/(2*d);
                    }
                    next.push_back(q);
                }
                if (v.hi<L || v.lo>U) continue;
                double l=v.lo, r=v.hi;
                if (v.prev==t && i) {
                    double jump=(s.last+d)/2+pad;
                    double fjump=(f.last+d)/2+pad;
                    l=max(l,min(p-jump,f.slope-fjump));
                    r=min(r,max(p+jump,f.slope+fjump));
                }
                if (r<l || r<L || l>U) continue;
                double B=v.price+cube(gap);
                auto record=[&](int k,double m) {
                    double c=B+d*m*m;
                    auto& best=dp[2*j+k];
                    if (c<best.cost) best={c,m,gap,2*i+a};
                    if (both && i) {
                        auto& alt=free_dp[2*j+k];
                        if (c+offset<alt.cost) alt={c+offset,m,gap,2*i+a};
                    }
                };
                if (l<=L) record(0,L);
                if (r>=U) record(1,U);
                l=max(l,L);
                r=min(r,U);
                auto beaten=[&](const vector<State>& states, double cost) {
                    return dominated(states[2*j],L,d,cost,l,r)
                        || dominated(states[2*j+1],U,d,cost,l,r);
                };
                if (l<r && (!beaten(dp,B) || (both && i && !beaten(free_dp,B+offset))))
                    next.push_back({l,r,w[j].t,B});
            }
            work.swap(next);
        }
    }
    double tv=0, central=0, longest=0;
    for (int j=2*(n-1); j>0; j=dp[j].prev) {
        int i=dp[j].prev;
        if (i<0 || i>=j) throw runtime_error("invalid predecessor");
        double t=w[i/2].t;
        longest=max(longest,w[j/2].t-t);
        if (i && burn<=t && t<w.back().t-burn)
            tv+=abs(dp[j].slope-dp[i].slope);
        if (i && 2*burn<=t && t<w.back().t-2*burn)
            central+=abs(dp[j].slope-dp[i].slope);
    }
    return {dp[2*(n-1)].cost,tv,central,longest};
}

Result sweep(const vector<Site>& w, double burn, bool free_ends) {
    double answer;
    if (!free_ends) return joint<false>(w,burn,answer);
    joint<true>(w,burn,answer);
    return {answer,0,0,0};
}

struct Path {
    int R;
    vector<double> grid{0};
    vector<Range> cells;
    Path(int seed,int T,int fine):R(fine) {
        mt19937_64 rng(seed);
        normal_distribution<double> normal;
        double y=0, sd=1/sqrt(R);
        for (int j=0; j<T*R; ++j) {
            double z=normal(rng);
            Range b=sample(z,rng);
            cells.push_back({y+sd*b.lo,y+sd*b.hi});
            y+=sd*z;
            if ((j+1)%(R/16)==0) grid.push_back(y);
        }
    }
    vector<Site> sites(int T, int r) const {
        vector<Site> w{{0,0,0}};
        for (int j=0; j<T*r; ++j) {
            int start=j*(R/r);
            Range b=cells[start];
            for (int k=start+1; k<start+R/r; ++k) {
                b.lo=min(b.lo,cells[k].lo);
                b.hi=max(b.hi,cells[k].hi);
            }
            w.push_back({(j+.5)/r,b.lo,b.hi});
        }
        w.push_back({double(T),grid[T*16],grid[T*16]});
        return w;
    }
};

int check() {
    mt19937_64 rng(98766);
    normal_distribution<double> normal;
    double err=0;
    auto compare=[&](double x,double y) {
        if (!isfinite(x) || !isfinite(y) || abs(x-y)>1e-8)
            throw runtime_error("range solver disagreement");
        err=max(err,abs(x-y));
    };
    for (int rep=0; rep<512; ++rep) {
        vector<Site> sites{{0,0,0}};
        double dt=ldexp(1.,rep%7-4);
        for (int i=1; i<=7; ++i) {
            double x=normal(rng), a=rep%4 ? abs(normal(rng)) : 0;
            if (rep%3==0) { x=round(x); a=round(a); }
            sites.push_back({(i-.5)*dt,x-a,x+a});
        }
        double y=normal(rng);
        sites.push_back({7*dt,y,y});
        for (bool f:{true,false})
            compare(exhaustive(sites,f),sweep(sites,0,f).cost);
    }
    for (int i=0; i<32; ++i) {
        auto w=Path(18530000+i,4,128).sites(4,16<<(i%4));
        auto a=optimum(w,.5,false), b=sweep(w,.5,false);
        compare(a.cost,b.cost);
        compare(a.tv,b.tv);
        compare(a.central,b.central);
        double c;
        compare(b.cost,joint<true>(w,.5,c).cost);
        if (c<0 || c>b.cost+1e-8) throw runtime_error("free cost");
        double T=w.back().t;
        reverse(w.begin(),w.end());
        for (auto& p:w) p.t=T-p.t;
        compare(c,sweep(w,0,true).cost);
        compare(b.cost,sweep(w,0,false).cost);
    }
    printf("512 exhaustive pairs and 32 Brownian comparisons, max difference %.4g\n",err);
    // All 6^5 five-cell ranges with endpoints in {-1,0,1}. Repeated
    // heights and singleton ranges test the slope interval boundaries.
    vector<pair<int,int>> ranges;
    for (int a=-1; a<=1; ++a)
        for (int b=a; b<=1; ++b) ranges.push_back({a,b});
    int pairs=0;
    err=0;
    for (double width : {.25,.5,1.,2.}) for (int end=-1; end<=1; ++end) {
        for (int mask=0; mask<7776; ++mask) {
            vector<Site> sites{{0,0,0}};
            int code=mask;
            for (int i=0; i<5; ++i) {
                auto [a,b]=ranges[code%6];
                code/=6;
                sites.push_back({(i+.5)*width,double(a),double(b)});
            }
            sites.push_back({5*width,double(end),double(end)});
            double freeCost;
            auto pinned=joint<true>(sites,0,freeCost);
            compare(pinned.cost,exhaustive(sites,false));
            compare(freeCost,exhaustive(sites,true));
            ++pairs;
        }
    }
    printf("%d exhaustive range pairs, max difference %.4g\n",pairs,err);
    return 0;
}

void trial_row(int seed, int T, int R, int low, bool both, bool nested) {
    Path path(seed,T,R);
    double base=point(path.grid,10);
    for (int r=low; r<=R; r*=2) {
        double initial=sweep(path.sites(10,r),0,false).cost;
        for (int t=nested ? T/2 : T; t<=T; t*=2) {
            auto w=path.sites(t,r);
            double f=0;
            auto p=both ? joint<true>(w,5,f) : sweep(w,5,false);
            double change=(p.cost-initial)/(t-10);
            double anchor=(point(path.grid,t)-base)/(t-10);
            if (!(f>=0 && f<=p.cost+1e-9 && isfinite(p.cost)))
                throw runtime_error("boundary costs out of order");
            printf("%d,%d,%d,%d,%.16g,%.16g,%.16g,%.16g,%.16g,%.16g\n",
                   seed,t,R,r,change,anchor,p.tv/(t-10),p.central/(t-20),p.cost/t,f/t);
        }
    }
}
} // namespace

int main(int argc,char** argv) {
    if (argc==2 && string(argv[1])=="--check") return check();
    if (argc!=8) {
        fprintf(stderr,"usage: precision runs seed duration finest coarsest free nested\n");
        return 2;
    }
    int count=stoi(argv[1]), seed=stoi(argv[2]), T=stoi(argv[3]);
    int R=stoi(argv[4]), low=stoi(argv[5]), both=stoi(argv[6]), nested=stoi(argv[7]);
    if (count<=0 || seed<=0 || T<=20 || R<16 || low<1 || R<low || (R&(R-1)) ||
        (low&(low-1)) || (nested && (T%2 || T<=40)) || (both&~1) || (nested&~1)) return 2;
    puts("seed,T,R,r,cost,anchor,beta,central,pinned,free");
    #pragma omp parallel for schedule(dynamic)
    for (int i=0; i<count; ++i)
        trial_row(seed+i,T,R,low,both,nested);
}
