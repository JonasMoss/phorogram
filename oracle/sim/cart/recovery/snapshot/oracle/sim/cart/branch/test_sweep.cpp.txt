// Arithmetic and seeded regressions. No Brownian sampling claim.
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
#ifdef ANCHOR
    // Exercise production padding on a synthetic length-eight path.
    // Each proposal (x,y) = (0,0) accepts in one word. The budget is
    // smaller than the buffer, so the fixture never calls getrandom.
    Sweep s(1048576,61,250000,0);
    s.rng.buf.fill(uint64_t(1)<<63);
    s.rng.pos=0;
    s.budget=4000;
    s.depth=32; // stop before the fixed path allowance dominates the mesh
    s.tick=8./endTick;
#else
    Sweep s(8,48,250000,1);
#endif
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
    assert(s.forks>0 && !s.result.exhausted);
#if !defined(ANCHOR) || defined(PEAKS)
    // In the padded basic search the boxes can exceed the merge cutoff.
    assert(s.merges>0);
#endif
}
#ifdef ANCHOR
// Exact dyadic input prices on a length-four node with midpoint splits.
// Child savings turn on at different scales and the parent noise caps q.
void prices() {
    Sweep s(1048576,61,250000,0);
    s.score.fill(0);
    Tick end=4*(endTick/1048576);
    Node n{{0,0,{0,0}},{end,end,{0,0}}};
    Piece parent{0,divisions,{true,{},15,15,4}};
    Pieces left{{0,divisions,{true,{},.75,.75,.5}}};
    Pieces right{{0,divisions,{true,{},1.25,1.25,.5}}};
    s.price(n,parent,left,right);
    for (int i=0;i<divisions;++i) {
        long double a=scale(i), b=scale(i+1);
        long double cube=a*a*a;
        long double q=std::min(15.L,4*cube+std::max(0.L,cube/2-.75L)
                                    +std::max(0.L,cube/2-1.25L));
        long double ref=3.63424118L*q/(4*b);
        assert(s.score[i]<=ref && ref-s.score[i]<1e-12L);
    }
    std::cout << "Guarded prices checked on all 4096 slabs\n";
}
#endif
#if defined(PEAKS) && !defined(ANCHOR)
// The original single-parameter search independently refines the same
// Brownian tree. Both boxes must contain the same winner on band success.
// Probe every returned piece at both ends and its midpoint, including
// both sides of a shared boundary whenever both pieces resolve.
void cross_check() {
    int compared=0, unresolved=0;
    for (double r:{.5,1.,2.,4.,8.,32.,128.,1024.,1048576.}) {
        Sweep s(r,61,250000,971);
        for (int trial=0;trial<24;++trial) {
            s.tree.clear();
            s.result={};
            s.forks=s.merges=0;
            double w=s.sd[0]*s.normal(s.rng);
            s.tree.push_back({0,0,w});
            Node n{{0,0,{0,0}},{endTick,endTick,observed(w)}};
            Pieces pieces;
            s.partition(n,0,divisions,pieces);
            int next=0;
            for (auto& p:pieces) {
                assert(p.i==next && p.i<p.j && p.j<=divisions);
                next=p.j;
                const Cut& c=p.cut;
                if (!c.found) {
                    unresolved+=p.j-p.i;
                    continue;
                }
                for (double a:{scale(p.i), (scale(p.i)+scale(p.j))/2, scale(p.j)}) {
                    Cut other=s.locate(n,point(power(a)));
                    assert(other.found);
                    assert(other.at.lo<=c.at.hi && c.at.lo<=other.at.hi);
                    assert(other.at.w.lo<=c.at.w.hi && c.at.w.lo<=other.at.w.hi);
                    assert(other.noiseLo<=c.noiseHi && c.noiseLo<=other.noiseHi);
                    ++compared;
                }
            }
            assert(next==divisions && !s.result.exhausted);
        }
    }
    assert(compared>=600 && unresolved<1000);
    std::cout << compared << " shared-path comparisons, " << unresolved
              << " unresolved slabs across 216 nodes\n";
}
#endif
} // namespace

int main() {
    check(10);
    check(-32);
#ifdef ANCHOR
    prices();
#elif defined(PEAKS)
    cross_check();
#endif
    std::cout << "Both changes of winner enclosed over all 4096 slabs\n";
}
