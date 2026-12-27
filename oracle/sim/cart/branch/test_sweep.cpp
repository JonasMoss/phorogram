// Deterministic arithmetic regression. No Brownian sampling claim.
#define SWEEP_TEST
#include "sweep.cpp"
#include <cassert>

namespace {
// Set W on [0,8] by linear interpolation between integer sites.
int insert(Sweep& s, int i, int j, double peak) {
    auto w=[&](int x) { return x==2 ? peak : x==4 ? 10. : 0.; };
    int k=int(s.tree.size());
    s.tree.push_back({i*(endTick/8),w(i),w(j)});
    return k;
}

void fill(Sweep& s,int k,int i,int j,double peak) {
    if (j==i+1) return;
    int m=(i+j)/2, u=insert(s,i,m,peak), v=insert(s,m,j,peak);
    s.tree[k].child=u;
    fill(s,u,i,m,peak);
    fill(s,v,m,j,peak);
}

void check(double peak) {
    Sweep s(8,48,250000,1);
    s.sd.fill(0); // after depth three the chord is exact
    s.sd[0]=s.sd[1]=s.sd[2]=64; // cover all excursions on the coarser cells
    s.forks=s.merges=0;
    fill(s,insert(s,0,8,peak),0,8,peak);
    Pieces pieces;
    s.partition({{0,0,{0,0}},{endTick,endTick,{0,0}}},0,divisions,pieces);

    // S is largest on [3,6] at 4. On [2,3] with peak=10 it
    // decreases, while for peak=-32 its negative decreases and
    // its positive part is bounded by 8*lambda.
    auto wins=[&](double a) {
        long double r=std::sqrt(.75L), b=8*a*std::sqrt((long double)a);
        return std::abs(b*r+peak/r)>b+10;
    };
    int next=0, switches=0, misses=0;
    for (const auto& p:pieces) {
        assert(p.i==next && p.i<p.j && p.j<=divisions);
        next=p.j;
        for (int i=p.i;i<p.j;++i) {
            bool left=wins(scale(i)), right=wins(scale(i+1));
            if (left!=right) {
                ++switches;
                assert(!p.cut.found); // both possible locations are far apart
            }
            if (!p.cut.found) {
                ++misses;
                // Bounding H and S-H separately can also drop a neighbor
                // at a change of sign. Only allow misses next to the switch.
                assert(wins(scale(i-1))!=wins(scale(i+2)));
                continue;
            }
            Tick t=left ? endTick/4 : endTick/2;
            double w=left ? peak : 10;
            double noise=w*w*8/(left ? 12 : 16);
            assert(p.cut.at.lo<=t && t<=p.cut.at.hi);
            assert(p.cut.at.w.lo<=w && w<=p.cut.at.w.hi);
            assert(p.cut.noiseLo<=noise && noise<=p.cut.noiseHi);
            assert(p.cut.gainLo<=(left ? 24 : 32));
        }
    }
    assert(next==divisions && switches==1);
#ifdef PEAKS
    assert(misses==1);
#else
    assert(misses==(peak>0 ? 1 : 2));
#endif
    assert(s.forks>0 && s.merges>0 && !s.result.exhausted);
}
} // namespace

int main() {
    check(10);
    check(-32);
    std::cout << "Both changes of winner enclosed over all 4096 slabs\n";
}
