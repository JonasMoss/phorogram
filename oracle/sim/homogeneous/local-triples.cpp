// Local count changes in the Brownian lattice window at d=1.9 and price zero.
// Build: c++ -O3 -std=c++17 local-triples.cpp -o local-triples
// Run: ./local-triples --levels local-levels.csv >local-triples.csv
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

using std::min;
using std::max;
using std::vector;
constexpr double d = 1.9, inf = std::numeric_limits<double>::infinity();
enum Test { Free, Two, Pair, PairTwo, Same, Local, More, Both, Full, Fine, Loose, Count };
using Result = std::array<double, Count>;
void require(bool b) { if (!b) throw std::runtime_error("lattice check failed"); }

// Match the path streams of local-window.js and crop to radius 6.
struct Random {
    uint32_t a, b=0x243f6a88, c=0x85a308d3, e=0x13198a2e;
    double uniform() {
        uint32_t x=b*5, t=b<<9, out=((x<<7)|(x>>25))*9;
        c^=a; e^=b; b^=c; a^=e; c^=t;
        e=(e<<11)|(e>>21);
        return (out+.5)/4294967296.;
    }
    vector<double> path(int m, int radius) {
        vector<double> w(2*radius*m+1);
        for (int i=1; i<=2*radius*m; i+=2) {
            double r=std::sqrt(-2*(d/m)*std::log(uniform()));
            double angle=2*std::acos(-1.)*uniform();
            w[i]=w[i-1]+r*std::cos(angle);
            w[i+1]=w[i]+r*std::sin(angle);
        }
        return {w.begin()+(radius-6)*m,w.begin()+(radius+6)*m+1};
    }
};

struct Table {
    int size;
    vector<double> data;
    Table(int n, double v=-inf) : size(n+1), data(size*size,v) {}
    double *operator[](int i) {return data.data()+i*size;}
};

struct Window {
    int m,n;
    Table score,cost,pair;
    vector<int> split;
    Window(int steps, const vector<double>& w) :
        m(steps), n(12*m), score(n), cost(n), pair(n), split((n+1)*(n+1),-1) {
        require((int)w.size()==n+1);
        for (int i=0; i<=n; ++i)
            for (int j=i+m; j<=min(n,i+6*m); ++j) {
                double l=(j-i)*(d/m), z=(w[j]-w[i])/l;
                // Subtract terms in the chord energy common to fixed endpoints.
                score[i][j]=l*(z*z-l*l/12-w[i]-w[j]);
                int overlap=max(0,min(j,7*m)-max(i,5*m));
                cost[i][j]=(l*l/12+z*z)*overlap/(2*m);
            }
        // No upper width bound for a two-bin challenger.
        for (int a=0; a+2*m<=n; ++a)
            for (int b=a+2*m; b<=min(a+6*m,n); ++b)
                for (int x=a+m; x<=b-m; ++x) {
                    double s=score[a][x]+score[x][b];
                    require(s!=pair[a][b]);
                    if (s>pair[a][b]) {
                        pair[a][b]=s;
                        split[a*(n+1)+b]=x;
                    }
                }
    }

    double unconstrained() {
        vector<double> val(n+1,inf);
        std::fill_n(val.begin(),2*m+1,0.);
        for (int b=m; b<=n; ++b)
            for (int a=max(0,b-2*m); a<=b-m; ++a)
                val[b]=min(val[b],val[a]+cost[a][b]);
        return *std::min_element(val.begin()+10*m,val.end());
    }

    // Keep the last two bins [i,j],[j,k]. Each new bin [k,l]
    // completes one triple. The threshold is either the best single
    // split or the best of one and two cuts, up to a tolerance.
    double triples(Table& threshold, double tolerance=0.) {
        int side=m+1;
        vector<double> dp((n+1)*side*side,inf);
        auto row=[&](int j, int k) {
            return dp.data()+(k*side+k-j-m)*side;
        };
        for (int i=0; i<=2*m; ++i)
            for (int j=i+m; j<=i+2*m; ++j)
                for (int k=j+m; k<=j+2*m; ++k)
                    row(j,k)[j-i-m]=cost[i][j]+cost[j][k];
        double answer=inf;
        for (int k=2*m; k<=n; ++k)
            for (int j=max(m,k-2*m); j<=k-m; ++j) {
                double *prefix=row(j,k);
                for (int i=max(0,j-2*m); i<=j-m; ++i) {
                    double v=prefix[j-i-m];
                    if (v==inf) continue;
                    if (k>=10*m) answer=min(answer,v);
                    double s=score[i][j]+score[j][k];
                    // Any better split of just the first two bins also
                    // improves the triple by the same amount.
                    if (&threshold!=&pair && s+tolerance<pair[i][k]) continue;
                    for (int l=k+m; l<=min(n,k+2*m); ++l) {
                        double& next=row(k,l)[k-j-m];
                        if (v+cost[k][l]<next && s+score[k][l]+tolerance>=threshold[i][l])
                            next=v+cost[k][l];
                    }
                }
            }
        return answer;
    }

    // Costs without and with three-to-two, subject to a local
    // same-count test. Keeping only the best split at fixed outer
    // endpoints is valid on the grid since score ties have probability zero.
    struct Costs { double alone=inf, combined=inf; };
    void update(Costs& dst, Costs src, double v, bool passes) {
        dst.alone=min(dst.alone,src.alone+v);
        if (passes) dst.combined=min(dst.combined,src.combined+v);
    }
    int arg(int i, int k) { return split[i*(n+1)+k]; }
    void pairs(Result& r) {
        // [i,k] determines the intervening cut. Advance by one bin.
        vector<Costs> dp((n+1)*(n+1));
        for (int i=0; i+2*m<=n; ++i)
            for (int k=i+2*m; k<=min(n,i+4*m); ++k) {
                int j=arg(i,k);
                if (k-j>2*m || j-i>2*m) continue;
                Costs& src=dp[i*(n+1)+k];
                if (i<=2*m) {
                    double v=cost[i][j]+cost[j][k];
                    src.alone=min(src.alone,v);
                    src.combined=min(src.combined,v);
                }
                if (k>=10*m) {
                    r[Pair]=min(r[Pair],src.alone);
                    r[PairTwo]=min(r[PairTwo],src.combined);
                }
                for (int l=k+m; l<=min(n,k+2*m); ++l)
                    if (arg(j,l)==k)
                        update(dp[j*(n+1)+l],src,cost[k][l],pair[i][k]+score[k][l]>=pair[i][l]);
            }
    }
    void local(Result& r) {
        Table joint(n);
        // Require every triple to beat all three-bin replacements.
        // On [a,l] maximise first over j (the precomputed pair),
        // then over k. Both overlapping pairs must be optimal too.
        vector<Costs> dp((n+1)*(n+1));
        for (int a=0; a+3*m<=n; ++a)
            for (int l=a+3*m; l<=min(n,a+6*m); ++l) {
                double top=-inf;
                int k=-1;
                for (int y=a+2*m; y<=l-m; ++y) {
                    double s=pair[a][y]+score[y][l];
                    require(s!=top);
                    if (s>top) {top=s; k=y;}
                }
                joint[a][l]=max(top,pair[a][l]);
                int j=arg(a,k);
                if (l-k>2*m || k-j>2*m || j-a>2*m) continue;
                require(arg(j,l)==k);
                Costs& src=dp[a*(n+1)+k];
                if (a<=2*m) {
                    double v=cost[a][j]+cost[j][k];
                    src.alone=min(src.alone,v);
                    src.combined=min(src.combined,v);
                }
                Costs& dst=dp[j*(n+1)+l];
                update(dst,src,cost[k][l],top>=pair[a][l]);
                if (l>=10*m) {
                    r[Same]=min(r[Same],dst.alone);
                    r[Local]=min(r[Local],dst.combined);
                }
            }
        // With tolerance there may be many admissible interior
        // cuts. Keep both previous bins, even for the same-count test.
        double tol=1./std::cbrt(m);
        r[Fine]=triples(joint,tol/10);
        r[Loose]=triples(joint,tol);
    }

    // Optimise global score at each count and endpoints. A list
    // beating all alternatives with at least its count must have
    // widths <=2m: a wider bin admits a profitable split a.s.
    void global(Result& result) {
        struct Node { double s=-inf, v=inf; int left=-1, prev=-1; bool ok=true; };
        vector<Node> last(n+1), next(n+1), ends(13*(2*m+1));
        for (int a=0; a<=2*m; ++a) {
            last[a]=Node{0.,0.};
            int counts=(n-a)/m;
            for (int r=1; r<=counts; ++r) {
                for (int j=a+r*m; j<=min(n,a+2*r*m); ++j) {
                    int arg=-1;
                    double best=-inf;
                    for (int i=max(a+(r-1)*m,j-2*m); i<=min(a+2*(r-1)*m,j-m); ++i) {
                        double s=last[i].s+score[i][j];
                        if (s>best) {best=s; arg=i;}
                        else require(s!=best);
                    }
                    require(arg>=0);
                    Node u=last[arg];
                    bool ok=u.ok;
                    if (ok && r>=3)
                        ok=score[u.prev][u.left]+score[u.left][arg]+score[arg][j]>=pair[u.prev][j];
                    next[j]={best,u.v+cost[arg][j],arg,u.left,ok};
                    if (j>=10*m) ends[r*(2*m+1)+j-10*m]=next[j];
                }
                next.swap(last);
            }
            for (int b=10*m; b<=n; ++b) {
                double best=-inf, winner=inf;
                for (int r=(b-a)/m; 2*r*m>=b-a; --r) {
                    Node u=ends[r*(2*m+1)+b-10*m];
                    require(u.s!=best);
                    if (u.s>best) {
                        best=u.s;
                        winner=u.v;
                        result[More]=min(result[More],u.v);
                        if (u.ok) result[Both]=min(result[Both],u.v);
                    }
                }
                result[Full]=min(result[Full],winner);
            }
        }
    }

    Result run() {
        Result r;
        r.fill(inf);
        r[Free]=unconstrained();
        r[Two]=triples(pair);
        pairs(r);
        local(r);
        global(r);
        require(std::isfinite(r[Full]) && r[Free]>=d*d/12-1e-10);
        for (auto p : {std::pair<int,int>{Free,Two},{Two,PairTwo},{PairTwo,Local},
                       {Free,Loose},{Loose,Fine},{Fine,Local},
                       {Free,Pair},{Pair,PairTwo},{Pair,Same},{Same,Local},
                       {Same,More},{Local,Both},{More,Both},{Both,Full}})
            require(r[p.first]<=r[p.second]+1e-10);
        return r;
    }
};

// Independent tiny-grid check using raw chord energies. Enumerate
// all lists, even those with bins wider than twice the floor.
Result brute(int m, const vector<double>& w) {
    Result ans;
    ans.fill(inf);
    double dx=d/m;
    auto raw=[&](int i,int j) {
        double y=w[j]-w[i]+(j-i)*(j+i-12*m)*dx*dx/2;
        return y*y/((j-i)*dx);
    };
    for (int a=0; a<=2*m; ++a)
        for (int b=10*m; b<=12*m; ++b) {
            struct Entry { double score,cost; int count; bool capped,t,l,p; double regret; };
            vector<Entry> all;
            vector<int> cuts{a};
            auto visit=[&](auto&& self, int i, double s, bool capped, bool t, bool l, bool p, double regret)->void {
                if (i==b) {
                    double v=0.;
                    for (int q=5*m; q<7*m; ++q) {
                        auto end=std::upper_bound(cuts.begin(),cuts.end(),q);
                        int x=end[-1], y=end[0];
                        double len=(y-x)*dx, z=(w[y]-w[x])/len;
                        v+=len*len/12+z*z;
                    }
                    all.push_back({s,v/(2*m),int(cuts.size()-1),capped,t,l,p,regret});
                    return;
                }
                for (int j=i+m; j<=b; ++j) {
                    bool two=t,local=l,pair=p;
                    double worst=regret;
                    if (cuts.size()>=2) {
                        int h=cuts[cuts.size()-2];
                        double base=raw(h,i)+raw(i,j);
                        for (int x=h+m; x<=j-m; ++x)
                            if (raw(h,x)+raw(x,j)>base+1e-10) pair=false;
                    }
                    if (cuts.size()>=3) {
                        int h=cuts[cuts.size()-3],k=cuts[cuts.size()-2];
                        double triple=raw(h,k)+raw(k,i)+raw(i,j);
                        for (int x=h+m; x<=j-m; ++x) {
                            double twoGain=raw(h,x)+raw(x,j)-triple;
                            if (twoGain>1e-10) two=false;
                            worst=max(worst,twoGain);
                            for (int y=x+m; y<=j-m; ++y) {
                                double gain=raw(h,x)+raw(x,y)+raw(y,j)-triple;
                                if (gain>1e-10) local=false;
                                worst=max(worst,gain);
                            }
                        }
                    }
                    cuts.push_back(j);
                    self(self,j,s+raw(i,j),capped && j-i<=2*m,two,local,pair,worst);
                    cuts.pop_back();
                }
            };
            visit(visit,a,0.,true,true,true,true,0.);
            vector<double> best(13,-inf);
            for (auto z : all)
                for (int i=0; i<=z.count; ++i) best[i]=max(best[i],z.score);
            for (auto z : all) if (z.capped) {
                ans[Free]=min(ans[Free],z.cost);
                if (z.t) ans[Two]=min(ans[Two],z.cost);
                if (z.p) ans[Pair]=min(ans[Pair],z.cost);
                if (z.t && z.p) ans[PairTwo]=min(ans[PairTwo],z.cost);
                if (z.l) ans[Same]=min(ans[Same],z.cost);
                if (z.t && z.l) ans[Local]=min(ans[Local],z.cost);
                if (z.regret<=0.1/std::cbrt(m)) ans[Fine]=min(ans[Fine],z.cost);
                if (z.regret<=1./std::cbrt(m)) ans[Loose]=min(ans[Loose],z.cost);
                if (z.score==best[z.count]) {
                    ans[More]=min(ans[More],z.cost);
                    if (z.t) ans[Both]=min(ans[Both],z.cost);
                }
                if (z.score==best[0]) ans[Full]=min(ans[Full],z.cost);
            }
        }
    return ans;
}

void selftest() {
    Random rng{1701};
    for (int m : {1,2,2,4,8,16}) {
        auto w=rng.path(m,6);
        Result x=Window(m,w).run();
        if (m<=2) {
            Result y=brute(m,w);
            for (int i=0; i<Count; ++i) require(std::abs(x[i]-y[i])<1e-9);
        }
        std::reverse(w.begin(),w.end());
        Result y=Window(m,w).run();
        for (int i=0; i<Count; ++i) require(std::abs(x[i]-y[i])<1e-9);
    }
}

struct Moment {
    double s=0., t=0.;
    void add(double x) {s+=x; t+=x*x;}
    void print(int n) const {
        std::printf(",%.6f,%.6f",s/n,std::sqrt(max(0.,t-s*s/n)/(n*(n-1.))));
    }
};

struct Batch {int m,n,seed,radius;};
// The tail sum counts levels of scaled excess, in eighths, up to four.
// Accumulate its sampling error by path since the 32 events are nested.
struct Levels {
    static constexpr int count=32;
    std::array<int,count> hits{};
    Moment number;
    void add(double cost) {
        int n=0;
        for (int j=1; j<=count; ++j)
            if (8*d*(cost-d*d/12)>j) {
                ++hits[j-1];
                ++n;
            }
        number.add(n);
    }
    void check() const {
        double s=0, t=0;
        for (int i=0; i<count; ++i) {
            if (i>0) require(hits[i-1]>=hits[i]);
            s+=hits[i];
            t+=(2*i+1.)*hits[i];
        }
        require(s==number.s && t==number.t);
    }
};
void sample(Batch b, std::ofstream& levels) {
    Random rng{uint32_t(b.seed)};
    Moment out[Count+16];
    Moment below,cross,above,crossOnly;
    Levels exact,small,large;
    const double target=1.5/std::cbrt(6.);
    for (int q=0; q<b.n; ++q) {
        auto w=rng.path(b.m,b.radius);
        auto v=Window(b.m,w).run();
        for (int i=0; i<Count; ++i) out[i].add(v[i]);
        out[Count].add(v[Two]-v[Free]);
        out[Count+1].add(v[Both]-v[More]);
        out[Count+2].add(v[Two]-v[Free]>1e-10);
        out[Count+3].add(v[Both]-v[More]>1e-10);
        out[Count+4].add(v[Full]-v[Both]>1e-10);
        out[Count+5].add(v[PairTwo]-v[Pair]);
        out[Count+6].add(v[Local]-v[Same]);
        out[Count+7].add(v[Local]-v[Two]);
        out[Count+8].add(v[Full]-v[Local]);
        // Allow different lists on the SAME path, then require a common list.
        const double separate=max(v[Two],v[Same]);
        out[Count+9].add(separate);
        out[Count+10].add(v[Local]-separate);
        out[Count+11].add(v[Local]-separate>1e-10);
        out[Count+12].add(separate<=target && target<v[Local]);
        // Exact separate tests upper-bound the separate minima with slack.
        out[Count+13].add(max(0.,v[Loose]-separate));
        out[Count+14].add(separate<=target && target<v[Loose]);
        out[Count+15].add(v[Local]-v[PairTwo]);
        // Credit the whole gain on a crossing, including its two sides.
        double gain=v[Local]-separate;
        bool crossing=separate<=target && target<v[Local];
        below.add(v[Local]<=target ? gain : 0.);
        cross.add(crossing ? gain : 0.);
        above.add(separate>target ? gain : 0.);
        crossOnly.add(crossing ? v[Local] : separate);
        exact.add(v[Local]);
        small.add(v[Fine]);
        large.add(v[Loose]);
    }
    require(std::abs(below.s+cross.s+above.s-out[Count+10].s)<1e-9*b.n);
    require(std::abs(crossOnly.s-cross.s-out[Count+9].s)<1e-9*b.n);
    exact.check();
    small.check();
    large.check();
    for (int i=0; i<Levels::count; ++i) {
        require(exact.hits[i]>=small.hits[i] && small.hits[i]>=large.hits[i]);
        if (levels.is_open())
            levels << b.m << ',' << b.n << ',' << b.seed << ',' << i+1 << ','
                   << exact.hits[i] << ',' << small.hits[i] << ',' << large.hits[i] << '\n';
    }
    std::printf("%d,%d,%d",b.m,b.n,b.seed);
    for (auto p:out) p.print(b.n);
    for (auto p:{below,cross,above,crossOnly,exact.number,small.number,large.number})
        p.print(b.n);
    std::puts("");
    std::fflush(stdout);
}

int main(int argc,char** argv) {
    selftest();
    std::ofstream levels;
    if (argc>1 && std::string(argv[1])=="--levels") {
        require(argc>=3);
        levels.exceptions(std::ios::badbit | std::ios::failbit);
        levels.open(argv[2]);
        levels << "steps,paths,seed,level,exact,small_tolerance,large_tolerance\n";
        argc-=2;
        argv+=2;
    }
    std::printf("steps,paths,seed");
    for (auto name:{"free","triple","pair","pair_triple","same","local","more","both","full",
                    "joint_small_tolerance","joint_large_tolerance",
                    "triple_gain",
                    "both_gain","triple_change","both_change","remaining_change","pair_gain","local_gain",
                    "local_minus_triple","full_minus_local","separate","joint_gain","joint_change",
                    "joint_cross","loose_gain_lower","loose_cross_lower","local_minus_pair_triple",
                    "gain_below","gain_cross","gain_above","cross_only",
                    "levels","levels_small_tolerance","levels_large_tolerance"})
        std::printf(",%s,%s_se",name,name);
    std::puts("");
    std::array<Batch,4> jobs={{{8,1024,19001,32},{16,1024,19002,12},
                             {32,384,19003,8},{64,192,19004,8}}};
    for (Batch b:jobs) {
        if (argc>1 && b.m!=std::atoi(argv[1])) continue;
        if (argc>2) b.n=std::atoi(argv[2]);
        require(b.n>1);
        sample(b,levels);
    }
    if (levels.is_open()) levels.close();
}
