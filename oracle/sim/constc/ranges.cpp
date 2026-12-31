// Brownian range DP for both histogram constants. See notes/brownian-constant.md.
// g++ -O3 -march=native -fopenmp ranges.cpp -o ranges
#define BROWNIAN_NO_MAIN
#include "../brownian_range.cpp"
#include <cstdlib>
#include <array>
#include <limits>
#include <string>

struct Site {
    double t, lo, hi;
};
struct State {
    double cost = numeric_limits<double>::infinity();
    double slope = 0, last = 0;
    int prev = -1;
};
struct Result {
    double cost, tv, central, longest;
};

double cube(double x) { return x*x*x/12; }

// States are fixed heights, two per cell. A straight segment between
// states may take additional knots inside any ranges it passes through.
Result optimum(const vector<Site>& w, double burn, bool prune) {
    const int n = w.size();
    vector<State> dp(2*n);
    dp[0].cost = 0;
    for (int j=1; j<n; ++j) {
        for (int b=0; b<=int(w[j].lo!=w[j].hi); ++b) {
            double y = b ? w[j].hi : w[j].lo;
            State &best = dp[2*j+b];
            for (int i=j-1; i>=0; --i) {
                double len = w[j].t-w[i].t;
                for (int a=0; a<=int(w[i].lo!=w[i].hi); ++a) {
                    const State &s = dp[2*i+a];
                    double x = a ? w[i].hi : w[i].lo;
                    double m = (y-x)/len;
                    double price = s.cost + (y-x)*m;
                    if (price >= best.cost) continue;
                    // At an active maximum the right slope must be at
                    // least the left one. Also test merging at i.
                    double jump = m-s.slope;
                    bool movable = prune && w[i].lo!=w[i].hi;
                    if (movable && (a ? jump : -jump) < -1e-10) continue;
                    double first = movable ? 2*abs(jump)-s.last-1e-10 : 0;
                    if (first>len) continue;
                    double prev = w[i].t, until = w[j].t;
                    for (int k=i+1; k<j; ++k) {
                        if (w[k].t > until) { price = best.cost; break; }
                        double z = x + m*(w[k].t-w[i].t);
                        if (w[k].lo<=z && z<=w[k].hi) {
                            double gap = w[k].t-prev;
                            if (gap < first) { price = best.cost; break; }
                            first = 0;
                            price += cube(gap);
                            if (price>=best.cost) break;
                            prev = w[k].t;
                            until = w[j].t;
                        } else if (prune) {
                            // A missed range inside a gap must be outside
                            // the two parabolas, or one split improves it.
                            double d = max(w[k].lo-z,z-w[k].hi);
                            until = min(until,w[k].t+(2*d+1e-10)/(w[k].t-prev));
                        }
                    }
                    if (until < w[j].t) continue;
                    double last = w[j].t-prev;
                    price += cube(last);
                    if (price<best.cost) best = {price,m,last,2*i+a};
                }
            }
        }
    }
    double tv = 0, central = 0, longest = 0;
    for (int j=2*(n-1); j>0; j=dp[j].prev) {
        int i = dp[j].prev;
        if (i<0) abort();
        double t = w[i/2].t;
        longest = max(longest,w[j/2].t-t);
        if (i && burn<=t && t<w.back().t-burn)
            tv += abs(dp[j].slope-dp[i].slope);
        if (i && 2*burn<=t && t<w.back().t-2*burn)
            central += abs(dp[j].slope-dp[i].slope);
    }
    return {dp[2*(n-1)].cost,tv,central,longest};
}

// Ordinary grid DP as a control variate, at 16 points per unit.
double point(const vector<double>& y, int T) {
    vector<double> dp(T*16+1);
    for (int j=1; j<=T*16; ++j) {
        double best = 1e100;
        for (int i=j-1; i>=0; --i) {
            double t = (j-i)/16., d = y[j]-y[i];
            if (cube(t)>=best) break;
            best = min(best,dp[i]+d*d/t+cube(t));
        }
        dp[j] = best;
    }
    return dp.back();
}

using Stats = array<double,6>;
Stats trial(int seed, int T, int R, int r, bool check) {
    // Generate the same path from this seed at both resolutions.
    mt19937_64 rng(seed);
    normal_distribution<double> normal;
    double y=0, sd=1/sqrt(R);
    vector<Site> sites{{0,0,0}};
    vector<double> grid{0};
    for (int i=0; i<T*r; ++i) {
        Range a{1e100,-1e100};
        for (int k=0; k<R/r; ++k) {
            double z = normal(rng);
            Range b = sample(z,rng);
            a.lo = min(a.lo,y+sd*b.lo);
            a.hi = max(a.hi,y+sd*b.hi);
            y += sd*z;
            if (((i*(R/r)+k+1)%(R/16))==0) grid.push_back(y);
        }
        sites.push_back({(i+.5)/r,a.lo,a.hi});
    }
    sites.push_back({double(T),y,y});
    Result out = optimum(sites,5,true);
    sites.resize(10*r+1);
    sites.push_back({10,grid[160],grid[160]});
    Result start = optimum(sites,0,true);
    if (check) {
        Result full = optimum(sites,0,false);
        if (!(abs(full.cost-start.cost)<1e-9)) abort();
    }
    double anchor = (point(grid,T)-point(grid,10))/(T-10);
    double cost = (out.cost-start.cost)/(T-10);
    return {cost-anchor, cost, out.tv/(T-10), out.central/(T-20), out.cost/T, out.longest};
}

// Independent small-case check: each box is skipped, fixed at its low
// or high endpoint, or used strictly inside. In the fourth case solve
// the stationarity equations by linear interpolation between fixed sites.
// Here even the subset of collinear knots is explicitly enumerated.
double exhaustive(const vector<Site>& w, bool free_ends=false) {
    int n = w.size();
    double best = 1e100;
    for (int key=0; key<(1 << (2*(n-2))); ++key) {
        int mask=key, left=0;
        double cost=0, x=w[0].lo, last=0;
        vector<int> interior;
        for (int i=1; i<n; ++i, mask>>=2) {
            int mode = i==n-1 ? 1 : mask%4;
            if (mode==0) continue;
            if (mode==3) { interior.push_back(i); continue; }
            double y = mode==1 ? w[i].lo : w[i].hi;
            double dt = w[i].t-w[left].t;
            // At a free end the intervening flexible heights are
            // constant. A path with no fixed heights can slide until
            // one of its heights reaches a range endpoint.
            bool flat = free_ends && (!left || i==n-1);
            if (flat && !left && i==n-1 && !interior.empty()) cost=1e100;
            if (!flat) cost += (y-x)*(y-x)/dt;
            for (int k:interior) {
                double z = flat ? (left ? x : y) : ((w[i].t-w[k].t)*x+(w[k].t-w[left].t)*y)/dt;
                if (z<w[k].lo || z>w[k].hi) cost=1e100;
                cost += cube(w[k].t-last);
                last = w[k].t;
            }
            cost += cube(w[i].t-last);
            last = w[i].t;
            left = i;
            x = y;
            interior.clear();
            if (cost>=best) break;
        }
        best = min(best,cost);
    }
    return best;
}

int check_cases() {
    mt19937_64 rng(952);
    normal_distribution<double> normal;
    double err=0;
    for (int rep=0; rep<128; ++rep) {
        vector<Site> sites{{0,0,0}};
        double step = ldexp(1.,rep%7-4);
        for (int i=1; i<=7; ++i) {
            double x=normal(rng), a=rep%4 ? abs(normal(rng)) : 0;
            sites.push_back({i*step,x-a,x+a});
        }
        double y=normal(rng);
        sites.push_back({8*step,y,y});
        double expected = exhaustive(sites);
        for (bool prune:{true,false}) {
            double actual = optimum(sites,0,prune).cost;
            if (!isfinite(actual)) return 1;
            err = max(err,abs(expected-actual));
        }
    }
    printf("128 exhaustive checks, maximum absolute difference %.4g\n",err);
    return err>1e-9;
}

#ifndef RANGES_NO_MAIN
int main(int argc, char **argv) {
    if (argc==2 && string(argv[1])=="--check") return check_cases();
    if (argc!=6) {
        fprintf(stderr,"usage: ranges runs seed duration finest coarsest\n");
        return 2;
    }
    int runs = atoi(argv[1]), seed = atoi(argv[2]), T = atoi(argv[3]);
    int R = atoi(argv[4]), low = atoi(argv[5]);
    if (runs<=0 || T<=20 || R<16 || low<1 || R<low || (R&(R-1)) || (low&(low-1))) return 2;
    puts("seed,T,r,difference,cost,beta,central,pinned,longest");
    #pragma omp parallel for schedule(dynamic)
    for (int rep=0; rep<runs; ++rep) {
        for (int r=low; r<=R; r*=2) {
            auto v = trial(seed+rep,T,R,r,rep<4);
            printf("%d,%d,%d,%.12g,%.12g,%.12g,%.12g,%.12g,%.6f\n",
                   seed+rep,T,r,v[0],v[1],v[2],v[3],v[4],v[5]);
        }
    }
}
#endif
