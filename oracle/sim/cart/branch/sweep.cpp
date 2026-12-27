// Common Brownian input for slabs of physical root lengths.
// Each index i covers the CLOSED interval of scale factors
// [1+i/4096,1+(i+1)/4096] relative to the reference root 2^20.
#include "search.h"

namespace {
constexpr int divisions=4096;
double scale(int i) { return 1+i/double(divisions); }
double power(double a) { return a*std::sqrt(a); }

struct Piece {
    int i,j;
    Cut cut;
};
using Pieces=std::vector<Piece>;

struct Sweep : Search {
    using Search::Search;
    Tick pos;
    int forks,merges;
    std::array<double,divisions> score;

    void partition(const Node& n, int i, int j, Pieces& pieces, const Frontier* start=nullptr) {
        Frontier fork{};
        auto cut=locate(n,pad(power(scale(i)),power(scale(j))),j-i>1 ? &fork : nullptr,start);
        if (!fork.cells.empty()) {
            ++forks;
            int m=(i+j)/2;
            partition(n,i,m,pieces,&fork);
            partition(n,m,j,pieces,&fork);
            return;
        }
        if (!pieces.empty() && cut.found && pieces.back().cut.found) {
            auto& p=pieces.back();
            auto& c=p.cut;
            auto& a=c.at;
            auto& b=cut.at;
            // Taking a hull is safe even if the two cuts differ.
            if (std::max(b.hi,a.hi)-std::min(b.lo,a.lo)<=1000000) {
                a={std::min(a.lo,b.lo),std::max(a.hi,b.hi),
                   {std::min(a.w.lo,b.w.lo),std::max(a.w.hi,b.w.hi)}};
                c.noiseLo=std::min(c.noiseLo,cut.noiseLo);
                c.noiseHi=std::max(c.noiseHi,cut.noiseHi);
                c.gainLo=std::min(c.gainLo,cut.gainLo);
                p.j=j;
                ++merges;
                return;
            }
        }
        pieces.push_back({i,j,cut});
    }

    void follow(const Node& n, const Piece& p) {
        const auto& c=p.cut;
        if (!c.found) return;
        auto len=length(n);
        if (up(len.hi*scale(p.j))<L/16) return;
        bool left=pos+1<=c.at.lo, right=pos>=c.at.hi;
        Node a{n.a,c.at}, b{c.at,n.b};
        bool charge=down(scale(p.i)*len.lo)<=16*Lhi;
        Pieces l,r;
        if (left || charge) partition(a,p.i,p.j,l);
        if (right || charge) partition(b,p.i,p.j,r);
        if (charge) {
            size_t u=0,v=0;
            for (int i=p.i;i<p.j;++i) {
                if (down(scale(i)*len.lo)<Lhi/16 || up(scale(i+1)*len.hi)>16*L) continue;
                while (l[u].j<=i) ++u;
                while (r[v].j<=i) ++v;
                double cube=down(sq(scale(i))*scale(i));
                auto saving=[&](const Cut& k) {
                    return k.found ? std::max(0.,down(down(cube*k.gainLo)-k.noiseHi)) : 0.;
                };
                double q=std::min(c.noiseLo,down(cube*c.gainLo)+saving(l[u].cut)+saving(r[v].cut));
                score[i]=std::max(0.,down(score[i]+L/up(scale(i+1)*len.hi)*q));
            }
        }
        if (left) for (auto& q:l) follow(a,q);
        if (right) for (auto& q:r) follow(b,q);
    }

    void run(int i,int j) {
        result={};
        forks=merges=0;
        score.fill(0);
        tree.clear();
        double w=sd[0]*normal(rng);
        tree.push_back({0,0,w});
        Node n{{0,0,{0,0}},{endTick,endTick,observed(w)}};
        pos=Tick(rng()>>3);
        Pieces pieces;
        partition(n,i,j,pieces);
        for (auto& p:pieces) follow(n,p);
        for (int k=i;k<j;++k) score[k]=std::min(8.,score[k]);
    }
};
} // namespace

#ifndef SWEEP_TEST
int main(int argc,char** argv) {
#ifdef ANCHOR
    static_assert(std::numeric_limits<double>::is_iec559);
    if (argc!=2) return 1;
    int count=std::stoi(argv[1]);
    constexpr int i=0,j=128,budget=250000;
    constexpr uint64_t seed=0;
#else
    if (argc!=6) return 1;
    int i=std::stoi(argv[1]),j=std::stoi(argv[2]),count=std::stoi(argv[3]);
    int budget=std::stoi(argv[4]);
    uint64_t seed=std::stoull(argv[5]);
#endif
    if (i<0 || j>divisions || i>=j || count<1 || budget<1 || budget>10000000) return 1;
    Sweep s(1048576,61,budget,seed);
    for (int k=0;k<count;++k) {
        bool ambiguous=false;
#ifdef ANCHOR
        try {
            s.run(i,j);
        } catch (Ambiguous&) {
            ambiguous=true;
            s.score.fill(0);
        }
#else
        s.run(i,j);
#endif
        std::cout << s.tree.size()/2 << ',' << s.result.cuts << ',' << s.forks << ','
                  << s.merges << ',' << s.result.unresolved << ',' << s.result.exhausted
                  << ',' << ambiguous;
        for (int t=i;t<j;++t) std::cout << ',' << std::max(0,int(down(s.score[t]*10000)));
        std::cout << '\n';
    }
}
#endif
