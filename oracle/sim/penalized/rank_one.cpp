// Exact capped residual + direct TV on a uniform grid. See README.md.
#include <gmpxx.h>
#include <algorithm>
#include <iostream>
#include <memory>
#include <stdexcept>
#include <vector>
using namespace std;
using Z = mpz_class;
static_assert(sizeof(long) >= 8, "requires 64-bit long for moment indices");
struct Path { int end; shared_ptr<const Path> prev; };
struct Point { long z; Z cost; shared_ptr<const Path> path; };
using Hull = vector<Point>; // increasing doubled first moment
struct Group { Z height; Hull hull; };
struct Edge { int end; long dz; Z height, energy; };
struct Stats { size_t max_hull=0, generated=0; };

// Keep only vertices exposed by a possible continuation slope in [lo,hi].
// A common offset on the incoming hull is a one-sided TV charge.
void merge_hull(Hull& a, const Hull& b, const Z& offset, const Z& lo, const Z& hi) {
    Hull h;
    h.reserve(a.size()+b.size());
    size_t i=0,j=0;
    while (i<a.size() || j<b.size()) {
        bool take = j==b.size() || (i<a.size() && a[i].z<b[j].z);
        Point p = take ? move(a[i++]) : b[j++];
        if (!take) {
            p.cost += offset;
            if (i<a.size() && a[i].z==p.z) {
                if (a[i].cost<p.cost) p=move(a[i]);
                ++i;
            }
        }
        while (h.size()>=2) {
            auto &u=h[h.size()-2], &v=h.back();
            if ((v.cost-u.cost)*(p.z-v.z)<(p.cost-v.cost)*(v.z-u.z)) break;
            h.pop_back();
        }
        h.push_back(move(p));
    }
    size_t first=0;
    while (first+1<h.size() && h[first+1].cost-h[first].cost<=lo*(h[first+1].z-h[first].z))
        ++first;
    while (first+1<h.size() && h.back().cost-h[h.size()-2].cost>=hi*(h.back().z-h[h.size()-2].z))
        h.pop_back();
    h.erase(h.begin(),h.begin()+first);
    a.swap(h);
}

void solve(int G,int k,int d,int B,mpq_class gamma) {
    if (G<1 || G>1000000 || k<1 || d<k || d%k || G%d || B<d || gamma<0)
        throw invalid_argument("require k | d | G, 1 <= k <= d <= B and gamma >= 0");
    B=min(B,G);
    const int q=G/k,m=G/d;
    vector<long> p(G+1);
    for (int i=1;i<=G;++i) {
        long v;
        if (!(cin>>v) || v<0 || v>1000000000-p[i-1]) throw invalid_argument("invalid counts");
        p[i]=p[i-1]+v;
    }
    const long n=p[G];
    if (!n) throw invalid_argument("empty sample");
    Z L=1;
    for (int i=2;i<=m;++i) mpz_lcm_ui(L.get_mpz_t(),L.get_mpz_t(),i);
    // Multiply the objective by 2 n^2/G and then D=L*q^3*den(gamma).
    const Z cube=Z(q)*q*q, unit=cube*gamma.get_den(), D=L*unit;
    const Z tv=2*n*gamma.get_num()*cube, a=3*L*gamma.get_den();
    vector<vector<Edge>> edges(G);
    vector<Z> lo(G+1),hi(G+1);
    Z means=0;
    for (int i=G-1;i>=0;--i) {
        int left=i/q*q;
        if (i==left) means+=D/q*(p[i+q]-p[i])*(p[i+q]-p[i]);
        for (int j=i+1;j<=i-i%m+m;++j) {
            long count=p[j]-p[i], dz=count*(i+j-2*left-q);
            Z h=L/(j-i)*count;
            edges[i].push_back({j,dz,h,h*count*unit});
            // Stop suffixes at the block boundary, including the last bin.
            Z low=2*a*dz,high=low;
            if (j%q) { low+=lo[j]; high+=hi[j]; }
            if (j==i+1 || low<lo[i]) lo[i]=low;
            if (j==i+1 || high>hi[i]) hi[i]=high;
        }
        if (tv!=0) sort(edges[i].begin(),edges[i].end(),
            [](const Edge& x,const Edge& y){return x.height<y.height;});
    }
    Stats stats;
    vector<vector<Group>> cur(G+1),next(G+1);
    cur[0].push_back({0,{{0,0,nullptr}}});
    Point best{};
    for (int used=0;used<B;++used) {
        for (int i=used;i<G;++i) {
            auto& in=cur[i];
            if (in.empty()) continue;
            auto& out=edges[i];
            vector<Hull> candidates(out.size());
            if (tv==0 || i==0) {
                Hull all;
                for (auto& g:in) merge_hull(all,g.hull,0,lo[i],hi[i]);
                for (auto& h:candidates) h=all;
            } else {
                // Two monotone sweeps evaluate min(cost + tv*abs(h_old-h_new)).
                sort(in.begin(),in.end(),[](const Group& x,const Group& y){return x.height<y.height;});
                for (int sign:{1,-1}) {
                    Hull acc;
                    int r=sign==1?0:int(in.size())-1;
                    for (int t=sign==1?0:int(out.size())-1; t>=0 && t<int(out.size()); t+=sign) {
                        const Z& h=out[t].height;
                        while (r>=0 && r<int(in.size()) &&
                               (sign==1 ? in[r].height<=h : in[r].height>=h)) {
                            merge_hull(acc,in[r].hull,-sign*tv*in[r].height,lo[i],hi[i]);
                            r+=sign;
                        }
                        merge_hull(candidates[t],acc,sign*tv*h,lo[i],hi[i]);
                    }
                }
            }
            for (size_t t=0;t<out.size();++t) {
                auto& e=out[t];
                int j=e.end;
                if (used+1+(G-j+m-1)/m>B) continue;
                auto& h=candidates[t];
                stats.generated+=h.size();
                for (auto& v:h) {
                    // Subtract the increment in a*z^2, including the cross term.
                    v.cost+=e.energy-a*e.dz*(2*v.z+e.dz);
                    v.z=j%q ? v.z+e.dz : 0;
                }
                Hull keep;
                if (j%q==0) {
                    keep.push_back(*min_element(h.begin(),h.end(),
                        [](const Point& x,const Point& y){return x.cost<y.cost;}));
                } else merge_hull(keep,h,0,lo[j],hi[j]);
                stats.max_hull=max(stats.max_hull,keep.size());
                for (auto& v:keep) v.path=make_shared<Path>(Path{j,v.path});
                if (j==G) {
                    if (!best.path || keep.front().cost<best.cost) best=keep.front();
                } else next[j].push_back({e.height,move(keep)});
            }
            in.clear();
        }
        cur.swap(next);
    }
    if (!best.path) throw logic_error("no feasible partition");
    mpq_class value((best.cost-means)*G,2*D*n*n);
    value.canonicalize();
    vector<int> ends;
    for (auto path=best.path;path;path=path->prev) ends.push_back(path->end);
    cout<<value<<" "<<stats.max_hull<<" "<<stats.generated;
    for (auto it=ends.rbegin();it!=ends.rend();++it) cout<<" "<<*it;
    cout<<endl;
}

int main() {
    int G,k,d,B;
    mpq_class gamma;
    while(cin>>G>>k>>d>>B>>gamma) {
        if (gamma.get_den()==0) return 1;
        gamma.canonicalize();
        solve(G,k,d,B,gamma);
    }
    return cin.eof()?0:1;
}
