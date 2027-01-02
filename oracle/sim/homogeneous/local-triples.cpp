// Local count changes in the Brownian lattice window at d=1.9 and price zero.
// Build: c++ -O3 -std=c++17 local-triples.cpp -o local-triples
// Run: ./local-triples --levels local-levels.csv >local-triples.csv
//      ./local-triples --overlap >local-overlap.csv
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <charconv>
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

// Two central bins [i,j],[j,k] with j nearest the origin. Left and
// right tests add one neighbouring bin at a time, moving outwards.
// Stop on first reaching an endpoint strip. From a marked cut in [-1,1]
// at most five bins per side are needed, hence at most four triples.
constexpr int depth=4;
struct Overlap {
    double separate=inf, cut=inf, omit=inf;
    std::array<double,depth> chain;
    Overlap() {chain.fill(inf);}
    void check() const {
        require(separate<=cut+1e-10 && cut<=chain.front()+1e-10);
        require(separate<=omit+1e-10 && omit<=chain.back()+1e-10);
        require(std::isfinite(chain.back()));
        for (int i=1; i<depth; ++i) require(chain[i-1]<=chain[i]+1e-10);
    }
    void compare(const Overlap& other) const {
        require(std::abs(separate-other.separate)<1e-9 && std::abs(cut-other.cut)<1e-9);
        require(std::abs(omit-other.omit)<1e-9);
        for (int i=0; i<depth; ++i) require(std::abs(chain[i]-other.chain[i])<1e-9);
    }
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
    Table local_scores(Result& r) {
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
        return joint;
    }
    void local(Result& r) {
        auto joint=local_scores(r);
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

    Overlap overlap(Table& joint, double tolerance) {
        // Any pair in a tested triple is within tolerance of the best
        // single split. A pair may have several admissible middle cuts.
        struct State {
            int i,j,k;
            std::array<double,depth> left,right;
        };
        vector<State> states;
        int side=m+1;
        vector<int> index((n+1)*side*side,-1);
        auto id=[&](int i,int j,int k)->int& {
            return index[(i*side+j-i-m)*side+k-j-m];
        };
        for (int i=0; i+2*m<=n; ++i)
            for (int j=i+m; j<=i+2*m; ++j)
                for (int k=j+m; k<=min(n,j+2*m); ++k)
                    if (score[i][j]+score[j][k]+tolerance>=pair[i][k]) {
                        id(i,j,k)=int(states.size());
                        states.push_back({i,j,k,{},{}});
                    }

        // Costs outside the two bins, before testing any triples.
        vector<double> prefix(n+1,inf), suffix(n+1,inf);
        for (int i=0; i<=n; ++i) {
            if (i<=2*m) prefix[i]=suffix[n-i]=0.;
            for (int x=max(0,i-2*m); x<=i-m; ++x) {
                prefix[i]=min(prefix[i],prefix[x]+cost[x][i]);
                suffix[n-i]=min(suffix[n-i],suffix[n-x]+cost[n-i][n-x]);
            }
        }
        // Before [i,j] or after [j,k], test every triple beyond
        // the nearest one. Stopping in a strip needs no tested pair.
        Table skipL(n,inf), skipR(n,inf);
        // If x is already in the strip then this last bin has zero
        // central overlap: it ends at i <= 4m, before the start at 5m.
        for (int i=m; i<=4*m; ++i)
            for (int j=i+m; j<=i+2*m; ++j)
                skipL[i][j]=skipR[n-j][n-i]=0.;

        auto extend=[](auto& dst, const auto& src, double free, double bin) {
            dst[0]=min(dst[0],free+bin);
            for (int h=1; h<depth; ++h) dst[h]=min(dst[h],src[h-1]+bin);
        };
        auto passes=[&](int a,int b,int c,int e) {
            return score[a][b]+score[b][c]+score[c][e]+tolerance>=joint[a][e];
        };
        // States are sorted by i. Every predecessor has a smaller i.
        for (auto& s:states) {
            int i=s.i,j=s.j,k=s.k;
            s.left.fill(i<=2*m ? 0. : inf);
            for (int x=max(0,i-2*m); x<=i-m; ++x) {
                int p=id(x,i,j);
                if (p>=0 && passes(x,i,j,k))
                    extend(s.left,states[p].left,prefix[x],cost[x][i]);
            }
            skipL[j][k]=min(skipL[j][k],s.left.back()+cost[i][j]);
        }
        for (auto it=states.rbegin(); it!=states.rend(); ++it) {
            int i=it->i,j=it->j,k=it->k;
            it->right.fill(k>=n-2*m ? 0. : inf);
            for (int x=k+m; x<=min(n,k+2*m); ++x) {
                int p=id(j,k,x);
                if (p>=0 && passes(i,j,k,x))
                    extend(it->right,states[p].right,suffix[x],cost[k][x]);
            }
            skipR[i][j]=min(skipR[i][j],it->right.back()+cost[j][k]);
        }

        Overlap ans;
        vector<double> left(n+1,inf), right(n+1,inf);
        double omitL=inf, omitR=inf;
        for (auto& s:states) {
            int i=s.i,j=s.j,k=s.k;
            if (i+j>n || j+k<n) continue;
            double v=cost[i][j]+cost[j][k];
            left[j]=min(left[j],s.left.front()+v+suffix[k]);
            right[j]=min(right[j],prefix[i]+v+s.right.front());
            for (int h=0; h<depth; ++h)
                ans.chain[h]=min(ans.chain[h],s.left[h]+v+s.right[h]);
            omitL=min(omitL,skipL[i][j]+v+s.right.back());
            omitR=min(omitR,s.left.back()+v+skipR[j][k]);
        }
        ans.omit=max(omitL,omitR);
        ans.separate=max(*std::min_element(left.begin(),left.end()),
                         *std::min_element(right.begin(),right.end()));
        for (int j=0; j<=n; ++j) ans.cut=min(ans.cut,max(left[j],right[j]));
        ans.check();
        return ans;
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

// Tiny-grid control. Mark each possible nearest cut in each complete
// list, checking the raw score gains stored in order of triple starts.
struct Direct {
    int m;
    double tolerance;
    Overlap best;
    vector<double> left,right;
    double omitL=inf, omitR=inf;
    Direct(int m,double tol):m(m),tolerance(tol),left(12*m+1,inf),right(left) {}

    void add(const vector<int>& cuts,const vector<double>& gains,double v) {
        require(cuts.size()==gains.size()+3);
        for (int j=2; j+2<int(cuts.size()); ++j) {
            int t=cuts[j];
            if (t+cuts[j-1]>12*m || t+cuts[j+1]<12*m) continue;
            int L=j-2, R=j-1;
            bool skipL=true,skipR=true;
            int distance=depth+1;
            for (int h=0; h<int(gains.size()); ++h) {
                if (gains[h]<=tolerance+1e-10) continue;
                if (h!=L) skipL=false;
                if (h!=R) skipR=false;
                distance=min(distance,h<=L ? L-h+1 : h-R+1);
            }
            if (skipL) omitL=min(omitL,v);
            if (skipR) omitR=min(omitR,v);
            if (gains[L]<=tolerance+1e-10) left[t]=min(left[t],v);
            if (gains[R]<=tolerance+1e-10) right[t]=min(right[t],v);
            for (int h=1; h<distance; ++h) best.chain[h-1]=min(best.chain[h-1],v);
        }
    }

    Overlap finish() {
        best.separate=max(*std::min_element(left.begin(),left.end()),
                          *std::min_element(right.begin(),right.end()));
        for (int j=0; j<=12*m; ++j) best.cut=min(best.cut,max(left[j],right[j]));
        best.omit=max(omitL,omitR);
        return best;
    }
};

// Independent tiny-grid check using raw chord energies. Enumerate
// all lists, even those with bins wider than twice the floor.
Result brute(int m, const vector<double>& w, Direct& exact, Direct& loose) {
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
            vector<double> gains;
            auto visit=[&](auto&& self, int i, double s, bool capped, bool t, bool l, bool p, double regret)->void {
                if (i==b) {
                    double v=0.;
                    for (int q=5*m; q<7*m; ++q) {
                        auto end=std::upper_bound(cuts.begin(),cuts.end(),q);
                        int x=end[-1], y=end[0];
                        double len=(y-x)*dx, z=(w[y]-w[x])/len;
                        v+=len*len/12+z*z;
                    }
                    if (capped) {
                        exact.add(cuts,gains,v/(2*m));
                        loose.add(cuts,gains,v/(2*m));
                    }
                    all.push_back({s,v/(2*m),int(cuts.size()-1),capped,t,l,p,regret});
                    return;
                }
                for (int j=i+m; j<=b; ++j) {
                    bool two=t,local=l,pair=p;
                    double newest=0.;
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
                            newest=max(newest,twoGain);
                            for (int y=x+m; y<=j-m; ++y) {
                                double gain=raw(h,x)+raw(x,y)+raw(y,j)-triple;
                                if (gain>1e-10) local=false;
                                newest=max(newest,gain);
                            }
                        }
                    }
                    if (cuts.size()>=3) gains.push_back(newest);
                    cuts.push_back(j);
                    self(self,j,s+raw(i,j),capped && j-i<=2*m,two,local,pair,max(newest,regret));
                    cuts.pop_back();
                    if (cuts.size()>=3) gains.pop_back();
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
        double tol=1./std::cbrt(m);
        Window a(m,w);
        Result x=a.run();
        Result check;
        check.fill(inf);
        auto joint=a.local_scores(check);
        auto exact=a.overlap(joint,0.);
        auto loose=a.overlap(joint,tol);
        require(std::abs(exact.chain.back()-x[Local])<1e-9);
        require(std::abs(loose.chain.back()-x[Loose])<1e-9);
        if (m<=2) {
            Direct plain(m,0.),relaxed(m,tol);
            Result y=brute(m,w,plain,relaxed);
            exact.compare(plain.finish());
            loose.compare(relaxed.finish());
            for (int i=0; i<Count; ++i) require(std::abs(x[i]-y[i])<1e-9);
        }
        std::reverse(w.begin(),w.end());
        Window b(m,w);
        Result y=b.run();
        check.fill(inf);
        auto reflected=b.local_scores(check);
        exact.compare(b.overlap(reflected,0.));
        loose.compare(b.overlap(reflected,tol));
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
    static int cleared(double cost) {
        int n=0;
        for (int j=1; j<=count; ++j) n+=8*d*(cost-d*d/12)>j;
        return n;
    }
    void add(double cost) {
        int n=cleared(cost);
        for (int j=0; j<n; ++j) ++hits[j];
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

// Compare adjacent minima on the same sample. The sampling unit is a
// path, even if many of the 32 decisions change together.
struct Crossings {
    Moment added, margin;
    int paths=0, marginPaths=0, all=0, target=0;
    std::array<int,Levels::count> hits{}, strict{};
    void add(double from, double to) {
        double benchmark=1.5/std::cbrt(6.);
        target+=from<=benchmark && benchmark<to;
        double low=2*d*(from-d*d/12), high=2*d*(to-d*d/12);
        int diff=0, inside=0;
        for (int j=0; j<Levels::count; ++j) {
            double v=(j+1)/4.;
            if (low<=v && v<high) {
                ++hits[j];
                ++diff;
                if (low<v-.01 && v+.01<high) {
                    ++strict[j];
                    ++inside;
                }
            }
        }
        require(diff==Levels::cleared(to)-Levels::cleared(from));
        added.add(diff);
        margin.add(inside);
        paths+=diff>0;
        marginPaths+=inside>0;
        all+=inside==Levels::count;
    }
    void print(int n) const {
        added.print(n);
        margin.print(n);
        auto covered=[](const auto& counts) {
            return int(std::count_if(counts.begin(),counts.end(),[](int x){return x>0;}));
        };
        std::printf(",%d,%d,%d,%d,%d,%d",paths,marginPaths,hits[0],strict[0],
                    covered(hits),covered(strict));
    }
};

void check_crossings() {
    auto cost=[](double v) { return d*d/12+v/(2*d); };
    Crossings c;
    c.add(cost(.23),cost(8.02));      // all 32 with margin
    c.add(cost(.249),cost(2.501));    // ten, only eight with margin
    c.add(cost(.249),cost(.251));     // just the first, no margin
    c.add(cost(1.4),cost(1.4));
    require(c.paths==3 && c.marginPaths==2 && c.all==1 && c.target==2);
    require(c.hits[0]==3 && c.strict[0]==1 && c.margin.s==40);
    require(c.added.s==43 && c.added.t==1125);
}

void overlaps(Batch b) {
    constexpr int modes=2;
    static_assert(depth==4);
    struct Record {
        Moment separate,cut,omit,chain[depth],levels[depth],gain,extra,skip;
        int crosses=0, shared=0, missed=0, both=0;
        Crossings step[depth];
        void add(const Overlap& a) {
            double target=1.5/std::cbrt(6.);
            double one=a.chain.front(), all=a.chain.back();
            separate.add(a.separate);
            cut.add(a.cut);
            omit.add(a.omit);
            gain.add(one-a.separate);
            extra.add(one-a.cut);
            skip.add(all-a.omit);
            crosses+=a.separate<=target && target<one;
            shared+=a.cut<=target && target<one;
            missed+=a.omit<=target && target<all;
            both+=a.omit<=target && target<one;
            for (int i=0; i<depth; ++i) {
                chain[i].add(a.chain[i]);
                levels[i].add(Levels::cleared(a.chain[i]));
                step[i].add(i==0 ? a.cut : a.chain[i-1],a.chain[i]);
            }
        }
    } out[modes];
    Random rng{uint32_t(b.seed)};
    for (int q=0; q<b.n; ++q) {
        Window w(b.m,rng.path(b.m,b.radius));
        Result r;
        r.fill(inf);
        Table joint=w.local_scores(r);
        auto exact=w.overlap(joint,0.);
        auto loose=w.overlap(joint,1./std::cbrt(b.m));
        require(std::abs(exact.chain.back()-r[Local])<1e-9);
        require(w.unconstrained()<=loose.separate+1e-10);
        require(loose.cut<=exact.cut+1e-10 && loose.separate<=exact.separate+1e-10);
        require(loose.omit<=exact.omit+1e-10);
        for (int h=0; h<depth; ++h) require(loose.chain[h]<=exact.chain[h]+1e-10);
        out[0].add(exact);
        out[1].add(loose);
    }
    for (int i=0; i<modes; ++i) {
        auto& r=out[i];
        std::printf("%d,%d,%d,%d",b.m,b.n,b.seed,i);
        for (auto x:{r.separate,r.cut,r.omit}) x.print(b.n);
        for (auto x:r.chain) x.print(b.n);
        for (auto x:r.levels) x.print(b.n);
        for (auto x:{r.gain,r.extra,r.skip}) x.print(b.n);
        std::printf(",%d,%d,%d,%d",r.crosses,r.shared,r.missed,r.both);
        require(r.step[0].target==r.shared);
        r.step[0].print(b.n);
        for (int h=1; h<depth; ++h) {
            auto& c=r.step[h];
            require(c.added.s==r.levels[h].s-r.levels[h-1].s);
            c.print(b.n);
            std::printf(",%d,%d",c.all,c.target);
        }
        std::puts("");
        std::fflush(stdout);
    }
}

void print_header() {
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
}

#ifndef TRIPLE_LIBRARY
int main(int argc,char** argv) {
    const std::array<Batch,4> jobs={{{8,1024,19001,32},{16,1024,19002,12},
                                     {32,384,19003,8},{64,192,19004,8}}};
    const char* usage="usage: local-triples [--levels FILE | --overlap] [8|16|32|64 [PATHS>=2]]\n";
    const std::string mode=argc>1 ? argv[1] : "";
    const bool overlap=mode=="--overlap", save_levels=mode=="--levels";
    int start=save_levels ? 3 : overlap ? 2 : 1;
    int grid=0, paths=0;
    auto parse=[](const std::string& text,int& value) {
        auto end=text.data()+text.size();
        auto result=std::from_chars(text.data(),end,value);
        return result.ec==std::errc{} && result.ptr==end;
    };
    if (argc<start || argc>start+2 ||
        (save_levels && (!*argv[2] || argv[2][0]=='-')) ||
        (argc>start && (!parse(argv[start],grid) ||
            std::none_of(jobs.begin(),jobs.end(),[&](Batch b){return b.m==grid;}))) ||
        (argc>start+1 && (!parse(argv[start+1],paths) || paths<2))) {
        std::fputs(usage,stderr);
        return 2;
    }
    selftest();
    check_crossings();
    std::ofstream levels;
    if (save_levels) {
        levels.exceptions(std::ios::badbit | std::ios::failbit);
        levels.open(argv[2]);
        levels << "steps,paths,seed,level,exact,small_tolerance,large_tolerance\n";
    }
    if (overlap) {
        std::printf("steps,paths,seed,tolerance_factor");
        for (auto name:{"separate","cut","omit","h1","h2","h3","h4",
                        "levels1","levels2","levels3","levels4",
                        "gain","extra","skip"})
            std::printf(",%s,%s_se",name,name);
        std::printf(",crosses,shared,missed,both,added_levels,added_levels_se,margin_levels,margin_levels_se"
                  ",added_paths,margin_paths,added_first,margin_first,added_thresholds,margin_thresholds");
        for (int h=2; h<=depth; ++h)
            for (auto name:{"levels","levels_se","margin","margin_se","paths","margin_paths",
                            "first","margin_first","thresholds","margin_thresholds","margin_all","benchmark"})
                std::printf(",step%d_%s",h,name);
        std::puts("");
    } else print_header();
    for (Batch b:jobs) {
        if (grid && b.m!=grid) continue;
        if (paths) b.n=paths;
        if (overlap) overlaps(b);
        else sample(b,levels);
    }
    if (levels.is_open()) levels.close();
    if (std::fflush(stdout) || std::ferror(stdout)) return 1;
}
#endif
