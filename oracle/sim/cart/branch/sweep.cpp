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

#ifdef PEAKS
#include "peaks.h"
#endif
struct Sweep : Search {
    using Search::Search;
    Tick pos;
    int forks,merges;
    std::array<double,divisions> score;

    void bisect(const Node& n, int i, int j, Pieces& pieces, const Frontier* start=nullptr) {
        Frontier fork{};
        auto cut=locate(n,pad(power(scale(i)),power(scale(j))),j-i>1 ? &fork : nullptr,start);
        if (!fork.cells.empty()) {
            ++forks;
            int m=(i+j)/2;
            bisect(n,i,m,pieces,&fork);
            bisect(n,m,j,pieces,&fork);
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

    void partition(const Node& n,int i,int j,Pieces& pieces) {
#ifdef PEAKS
        Peaks scan(*this,n);
        if (scan.scan(pad(power(scale(i)),power(scale(j))))) {
            Pieces first;
            scan.split(i,j,first,forks,merges);
            for (auto& p:first) {
                if (p.cut.found || p.j-p.i<=2) {
                    pieces.push_back(p);
                } else {
                    // Wide unresolved runs can repay a finer comparison.
                    Pieces extra;
                    bisect(n,p.i,p.j,extra);
                    pieces.insert(pieces.end(),extra.begin(),extra.end());
                }
            }
            return;
        }
#endif
        bisect(n,i,j,pieces);
    }

#ifdef PEAKS
    struct Job {
        Node n;
        Piece p;
        Pieces l,r;
        Node child(bool left) const {
            return left ? Node{n.a,p.cut.at} : Node{p.cut.at,n.b};
        }
        Pieces& part(bool left) { return left ? l : r; }
    };
    static End hull(const End& a,const End& b) {
        return {std::min(a.lo,b.lo),std::max(a.hi,b.hi),
                {std::min(a.w.lo,b.w.lo),std::max(a.w.hi,b.w.hi)}};
    }
    // Different histories can lead back to the same reference interval.
    // Enclose neighboring requests together, distributing the results only
    // to jobs that actually requested them.
    void children(std::vector<Job>& jobs,bool left) {
        for (size_t k=0;k<jobs.size();) {
            if (!jobs[k].part(left).empty()) { ++k; continue; }
            Node group=jobs[k].child(left);
            size_t h=k+1;
            while (h<jobs.size() && jobs[h].part(left).empty()) {
                Node v=jobs[h].child(left);
                End a=hull(group.a,v.a), b=hull(group.b,v.b);
                if (a.hi-a.lo>1000000 || b.hi-b.lo>1000000) break;
                group={a,b};
                ++h;
            }
            Pieces pieces;
            partition(group,jobs[k].p.i,jobs[h-1].p.j,pieces);
            for (;k<h;++k) {
                Job& job=jobs[k];
                for (auto& p:pieces) {
                    int lo=std::max(p.i,job.p.i), hi=std::min(p.j,job.p.j);
                    if (lo<hi) job.part(left).push_back({lo,hi,p.cut});
                }
            }
        }
    }
    void descend(Node root,const Pieces& pieces) {
        std::vector<Job> jobs;
        auto add=[&](std::vector<Job>& output,Node n,const Piece& p) {
            if (!p.cut.found) return;
            auto len=length(n);
            if (up(len.hi*scale(p.j))<L/16) return;
            Job job{n,p,{},{}};
            // Dropping a nonnegative child saving is always permitted.
            bool savings=down(scale(p.i)*len.lo)<=16*Lhi &&
                         p.cut.noiseLo>down(p.cut.gainLo*sq(scale(p.i))*scale(p.i));
            if (!savings && pos+1>p.cut.at.lo) job.l.push_back({p.i,p.j,{}});
            if (!savings && pos<p.cut.at.hi) job.r.push_back({p.i,p.j,{}});
            output.push_back(std::move(job));
        };
        for (auto& p:pieces) add(jobs,root,p);
        while (!jobs.empty()) {
            children(jobs,true);
            children(jobs,false);
            std::vector<Job> nextJobs;
            for (auto& job:jobs) {
                const auto& p=job.p;
                price(job.n,p,job.l,job.r);
                if (pos+1<=p.cut.at.lo)
                    for (auto& q:job.l) add(nextJobs,job.child(true),q);
                if (pos>=p.cut.at.hi)
                    for (auto& q:job.r) add(nextJobs,job.child(false),q);
            }
            jobs.swap(nextJobs);
        }
    }
#endif
    void price(const Node& n,const Piece& p,const Pieces& l,const Pieces& r) {
        const auto& c=p.cut;
        auto len=length(n);
        bool charge=down(scale(p.i)*len.lo)<=16*Lhi;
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
    }
#ifndef PEAKS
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
        price(n,p,l,r);
        if (left) for (auto& q:l) follow(a,q);
        if (right) for (auto& q:r) follow(b,q);
    }

#endif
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
#ifdef PEAKS
        descend(n,pieces);
#else
        for (auto& p:pieces) follow(n,p);
#endif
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
#ifdef PEAKS
    constexpr int i=128,j=4096,budget=250000;
#else
    constexpr int i=0,j=128,budget=250000;
#endif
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
