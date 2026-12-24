// Exact interval DP or one greedily grown tree followed by exact pruning.
// Loss = integral(target^2) + sum h_I * (empirical mass - 2 target mass).
#include <algorithm>
#include <vector>
#include <cmath>

struct Result {
    double score, truth;
    int bins;
    Result operator+(Result other) const {
        return {score+other.score, truth+other.truth, bins+other.bins};
    }
};

struct Fit {
    int g;
    const double *p, *q, *f;
    const std::vector<std::vector<int>>& cuts;
    std::vector<Result> memo;
    int visits=0, tried=0;
    static constexpr double eps=2e-14;
    Result leaf(int i, int j) const {
        double d=p[j]-p[i], h=d*g/(j-i);
        return {h*(d-2*(q[j]-q[i])), h*(d-2*(f[j]-f[i])), 1};
    }
    Result search(int i, int j, int mode) {
        Result& saved=memo[i*(g+1)+j];
        if (saved.bins) return saved;
        ++visits;
        auto best=leaf(i,j);
        auto local=best;
        int split=-1;
        for (auto offset: cuts[j-i]) {
            ++tried;
            int k=i+offset;
            if (mode==0) {
                auto candidate=search(i,k,mode)+search(k,j,mode);
                if (candidate.score < best.score-eps) best=candidate;
            } else {
                auto candidate=leaf(i,k)+leaf(k,j);
                if (split<0 || candidate.score < local.score-eps) {
                    split=k;
                    local=candidate;
                }
            }
        }
        if (split>=0 && (mode==1 || local.score < best.score-eps)) {
            auto candidate=search(i,split,mode)+search(split,j,mode);
            if (candidate.score < best.score-eps) best=candidate;
        }
        return saved=best;
    }
};

// Fractions are in tenths. Round to nearest interior site, ties to the right.
// Empty dictionary means all interior grid points.
extern "C" void evaluate(int rows, int g, const double* p, const double* q,
                         const double* f, int d, const int* fractions, int mode, double* out) {
    std::vector<std::vector<int>> cuts(g+1);
    for (int w=2;w<=g;w++) {
        if (!d) for (int k=1;k<w;k++) cuts[w].push_back(k);
        for (int j=0;j<d;j++) {
            int k=std::clamp((w*fractions[j]+5)/10,1,w-1);
            if (cuts[w].empty() || cuts[w].back()!=k) cuts[w].push_back(k);
        }
    }
    for (int i=0;i<rows;i++) {
        Fit fit{g,p+i*(g+1),q+i*(g+1),f,cuts,std::vector<Result>((g+1)*(g+1))};
        auto z=fit.search(0,g,mode);
        out[5*i]=z.score;
        out[5*i+1]=z.truth;
        out[5*i+2]=z.bins;
        out[5*i+3]=fit.visits;
        out[5*i+4]=fit.tried;
    }
}
