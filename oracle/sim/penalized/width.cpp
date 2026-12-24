// Capped half squared residual, with a maximum width and optional trend boundaries.
// Costs use cell coordinates and counts. See relaxed-cuts.md for the recurrence.
#include <algorithm>
#include <cmath>
#include <iomanip>
#include <iostream>
#include <limits>
#include <memory>
#include <stdexcept>
#include <vector>
using namespace std;
using Real = long double;
struct Path {int end; shared_ptr<const Path> prev;};
struct Point {Real z, cost; shared_ptr<const Path> path;};
using Hull=vector<Point>;
struct State {Real offset=0; Hull h;};

// Fixed entry bin fixes the mass offset. Every continuation then adds
// a concave function of z, so a lower-hull vertex always suffices.
void prune(Hull& h) {
    sort(h.begin(),h.end(),[](const Point& a,const Point& b){
        return a.z==b.z ? a.cost<b.cost : a.z<b.z;
    });
    size_t len=0;
    for (auto& p:h) {
        if (len && p.z==h[len-1].z) continue;
        while (len>=2) {
            auto &a=h[len-2], &b=h[len-1];
            if ((b.cost-a.cost)*(p.z-b.z)<(p.cost-b.cost)*(b.z-a.z)) break;
            --len;
        }
        h[len++]=p;
    }
    h.resize(len);
}

void solve(int G,int k,int B,int m,int pin) {
    // A negative block count requests k-1 explicit interior trend knots.
    bool custom=k<0;
    if(custom) k=-k;
    if (G<=0 || k<=0 || k>G || (!custom && G%k) || B<1 || m<1) throw invalid_argument("bad design");
    vector<Real> p(G+1);
    for(int i=1;i<=G;++i) {
        Real v;
        if (!(cin>>v) || v<0) throw invalid_argument("bad count");
        p[i]=p[i-1]+v;
    }
    if (!p[G]) throw invalid_argument("no observations");
    vector<int> knots(k+1),left(G+1),span(G+1);
    knots[k]=G;
    for(int t=1;t<k;++t) {
        if(custom) cin>>knots[t];
        else knots[t]=t*(G/k);
        if(knots[t]<=knots[t-1] || knots[t]>=G) throw invalid_argument("bad knots");
    }
    for(int t=0;t<k;++t) for(int j=knots[t];j<knots[t+1];++j) {
        left[j]=knots[t];
        span[j]=knots[t+1]-knots[t];
    }
    left[G]=G;
    // At each position group paths by the most recent crossing bin.
    // Process one trend block at a time. At its exit only the best path
    // for each outgoing crossing and total bin count need survive.
    B=min(B,G);
    vector<vector<vector<State>>> starts(G+1,vector<vector<State>>(B+1));
    starts[0][0].push_back({0,{{0,0,nullptr}}});
    // A feasible regular width gives an incumbent for branch and bound.
    Real bound=numeric_limits<Real>::infinity();
    for(int w=1;w<=min(m,G/k);++w) {
        if(G/w>B || any_of(knots.begin(),knots.end(),[w](int x){return x%w!=0;})) continue;
        Real total=0;
        for(int b=0;b<G;b+=span[b]) {
            const int q=span[b];
            const Real a=3.L/q/q/q;
            Real z=0, mass=p[b+q]-p[b];
            total-=mass*mass/q;
            for(int i=b;i<b+q;i+=w) {
                Real c=p[i+w]-p[i];
                total+=c*c/w;
                z+=c*(2*i+w-2*b-q);
            }
            total-=a*z*z;
        }
        bound=min(bound,total);
    }
    // Slack only weakens pruning. Each prefix can refit its own line.
    bound+=1e-13L*(1+p[G]*p[G]);
    Point best{0,numeric_limits<Real>::infinity(),nullptr};
    for(int b=0;b<G;b+=span[b]) {
        const int q=span[b];
        const Real a=3.L/q/q/q;
        const int r=b+q;
        // Work backwards on the final block once for all entry bins.
        // A suffix starts at a knot, so its mass at fixed i is known.
        if (r==G && k>1) {
            vector<Hull> cur(q+1),next(q+1);
            cur[q].push_back({0,0,nullptr});
            for (int u=1;u<=min(B,q);++u) {
                for(int j=r;j>b;--j) {
                    for(int i=max(b,j-m);i<j;++i) {
                        Real N=p[j]-p[i], dz=N*(i+j-2*b-q);
                        for(auto& t:cur[j-b]) next[i-b].push_back({t.z+dz,
                            t.cost+N*N/(j-i),make_shared<Path>(Path{j,t.path})});
                    }
                    cur[j-b].clear();
                }
                cur[0].clear();
                cur.swap(next);
                for(int i=b;i<r;++i) {
                    auto& h=cur[i-b];
                    prune(h);
                    for(int used=1;used<=B-u;++used) for(auto& entry:starts[i][used]) {
                        const auto& src=entry.h[0];
                        Real mass=entry.offset+p[r]-p[b];
                        for(auto& t:h) {
                            Real z=t.z+src.z;
                            Real cost=src.cost+t.cost-mass*mass/q-a*z*z;
                            if(cost<best.cost) {
                                auto path=src.path;
                                for(auto tail=t.path;tail;tail=tail->prev)
                                    path=make_shared<Path>(Path{tail->end,path});
                                best={0,cost,path};
                            }
                        }
                    }
                }
            }
            break;
        }
        // Exit bin [i,j) is identified by i,j. Store its best prefix.
        int last=min(G,r+m-1);
        vector<vector<vector<Point>>> exits(last-r+1,vector<vector<Point>>(B+1));
        for(int j=r;j<=last;++j)
            for(int u=1;u<=B;++u)
                exits[j-r][u].resize(r-max(b,j-m),{0,numeric_limits<Real>::infinity(),nullptr});
        for(int start=b;start<r;++start) {
            for(int used=0;used<B;++used) {
                for(auto& entry:starts[start][used]) {
                    vector<Hull> cur(r-start),next(r-start);
                    cur[0]=move(entry.h);
                    for(int u=used+1;u<=B;++u) {
                        bool any=false;
                        for(int i=start;i<r;++i) {
                            Hull& h=cur[i-start];
                            if(h.empty()) continue;
                            if(i>b) {
                                Real l=i-b, mass=entry.offset+p[i]-p[b];
                                h.erase(remove_if(h.begin(),h.end(),[&](const Point& t) {
                                    Real z=t.z+(q-l)*mass;
                                    return t.cost-mass*mass/l-3*z*z/(l*l*l)>bound;
                                }),h.end());
                                if(h.empty()) continue;
                            }
                            prune(h);
                            for(int j=i+1;j<=min(i+m,pin?r:G);++j) {
                                if ((G-j+m-1)/m>B-u) continue;
                                Real N=p[j]-p[i], v=N/(j-i), energy=N*v;
                                if(j<r) {
                                    auto& dest=next[j-start];
                                    Real dz=N*(i+j-2*b-q);
                                    for(auto& t:h) dest.push_back({t.z+dz,t.cost+energy,
                                        make_shared<Path>(Path{j,t.path})});
                                    any=true;
                                } else {
                                    Real mass=entry.offset+p[i]-p[b]+v*(r-i);
                                    Real dz=v*(r-i)*(i-b);
                                    // Any complete intermediate blocks have zero
                                    // residual, since this bin is constant there.
                                    Real base=energy-mass*mass/q-v*v*(left[j]-r);
                                    auto& dst=exits[j-r][u][i-max(b,j-m)];
                                    for(auto& t:h) {
                                        Real z=t.z+dz, cost=t.cost+base-a*z*z;
                                        if(cost<dst.cost)
                                            dst={0,cost,make_shared<Path>(Path{j,t.path})};
                                    }
                                }
                            }
                            h.clear();
                        }
                        if(!any) break;
                        cur.swap(next);
                    }
                }
                starts[start][used].clear();
            }
        }
        for(int j=r;j<=last;++j) for(int u=1;u<=B;++u) {
            auto& row=exits[j-r][u];
            for(int s=0;s<int(row.size());++s) {
                auto& t=row[s];
                if(!t.path) continue;
                if(j==G) { if(t.cost<best.cost) best=t; continue; }
                int i=s+max(b,j-m), l=j-left[j];
                Real v=(p[j]-p[i])/(j-i);
                t.z=v*l*(l-span[j]);
                if(l==0) {
                    auto& dest=starts[j][u];
                    if(dest.empty()) dest.push_back({0,{t}});
                    else if(t.cost<dest.front().h.front().cost) dest.front().h.front()=t;
                } else starts[j][u].push_back({v*l-(p[j]-p[j-l]),{t}});
            }
        }
    }
    if(!best.path) throw invalid_argument("infeasible cap and width");
    vector<int> ends;
    for(auto t=best.path;t;t=t->prev) ends.push_back(t->end);
    cout<<setprecision(18)<<best.cost*G/(2*p[G]*p[G]);
    for(auto it=ends.rbegin();it!=ends.rend();++it) cout<<" "<<*it;
    cout<<endl;
}

int main() {
    int G,k,B,m,pin;
    while(cin>>G>>k>>B>>m>>pin) solve(G,k,B,m,pin);
}
