// Adaptive lower-score experiment for a branch in a single Brownian root.
// Default floating-point pilot. Compile with -DANCHOR for the separate
// fixed-length test with rounding allowances. See README for assumptions.
// Usage: ./branch log2_root reps seed [depth [midpoint_budget]]
#include "search.h"

namespace {
struct Branch : Search {
    using Search::Search;
    Result run() {
        result={};
        tree.clear();
        double w=sd[0]*normal(rng);
        tree.push_back({0,0,w});
        Node n{{0,0,{0,0}},{endTick,endTick,observed(w)}};
        Tick pos=Tick(rng()>>3); // point somewhere in [pos,pos+1] ticks
        Cut cur=locate(n);
        while (cur.found) {
            Bounds len=length(n);
            if (len.hi<L/16) break;
            bool left=pos+1<=cur.at.lo, right=pos>=cur.at.hi;
            Node a{n.a,cur.at}, b{cur.at,n.b};
            Cut l,r;
            bool charge=len.lo>=Lhi/16 && len.hi<=16*L;
            if (charge || left) l=locate(a);
            if (charge || right) r=locate(b);
            if (charge) {
                ++result.charged;
                result.base=down(result.base+L/len.hi*std::min(cur.noiseLo,cur.gainLo));
                result.score=down(result.score+L/len.hi*std::min(cur.noiseLo,cur.gainLo+l.saving()+r.saving()));
            }
            if (!left && !right) break;
            n=left?a:b;
            cur=left?l:r;
        }
        result.base=std::clamp(result.base,0.,8.);
        result.score=std::clamp(result.score,0.,8.);
        return result;
    }
};
} // namespace

#ifdef ANCHOR
int main(int argc,char** argv) {
    static_assert(std::numeric_limits<double>::is_iec559);
    if (argc!=2) return 1;
    int count=std::stoi(argv[1]);
    Branch s(1048576,61,250000,0);
    for (int i=0;i<count;++i) {
        try {
            Result t=s.run();
            if (!(t.score>=0 && t.score<=8)) throw std::logic_error("score");
            // Truncate down to increments of 1/10000.
            std::cout << std::max(0,int(down(t.score*10000))) << ',' << s.tree.size()/2
                      << ',' << t.unresolved << ',' << t.exhausted << ",0\n";
        } catch (Ambiguous&) {
            std::cout << "0," << s.tree.size()/2 << ",0,0,1\n";
        }
    }
}
#else
int main(int argc,char** argv) {
    if (argc<4 || argc>6) return 1;
    double h=std::stod(argv[1]);
    int count=std::stoi(argv[2]);
    uint64_t seed=std::stoull(argv[3]);
    int depth=argc>4?std::stoi(argv[4]):61, budget=argc>5?std::stoi(argv[5]):250000;
    if (!(h>=0 && h<=32) || count<2 || depth<4 || depth>61 || budget<1 || budget>10000000) return 1;
    Branch s(std::exp2(h),depth,budget,seed);
    double base=0,sum=0,sqr=0;
    int64_t mid=0,cuts=0,miss=0,exhausted=0,charged=0,zero=0;
    for (int i=0;i<count;++i) {
        auto t=s.run();
        if (!(t.base>=0 && t.base<=t.score && t.score<=8)) throw std::logic_error("score");
        sum+=t.score; sqr+=sq(t.score); base+=t.base; mid+=s.tree.size()/2;
        cuts+=t.cuts; miss+=t.unresolved; exhausted+=t.exhausted;
        zero+=t.score==0; charged+=t.charged;
    }
    double mean=sum/count;
    std::cout << std::setprecision(9) << h << ',' << count << ',' << seed << ',' << depth
              << ',' << budget << ',' << base/count << ',' << mean << ','
              << std::sqrt(std::max(0.,sqr/count-sq(mean))/(count-1))
              << ',' << double(mid)/count << ',' << double(charged)/count
              << ',' << cuts << ',' << miss << ',' << exhausted << ',' << zero << '\n';
}
#endif
