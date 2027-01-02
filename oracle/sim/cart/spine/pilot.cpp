// Exploratory comparison of lower scores on the same Brownian mesh.
// Each terminal cell has the same weight. The sibling-free score uses
// only the next cut on the path containing that cell.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <random>
#include <stdexcept>
#include <vector>

namespace {
const double L = 2 * std::cbrt(6.);
using Scores = std::array<double, 5>;  // zero, one, both, truncate, terminal price
struct Cut {
    int at;
    double gain, noise;
    double saving() const { return std::max(0., gain - noise); }
};

struct Tree {
    double dx;
    std::vector<double> w;
    Scores total{};

    Cut locate(int a, int b) const {
        const int n = b-a;
        if (n<2) throw std::logic_error("mesh too coarse");
        const double r = dx*n;
        Cut result{};
        double best = -1;
        for (int j=(n+3)/4; j<=n-(n+3)/4; ++j) {
            const double p = double(j)/n, h = std::sqrt(r*p*(1-p));
            const double z = (w[a+j]-w[a]-p*(w[b]-w[a]))/h;
            const double signal = r*h/2, score = z+signal;
            if (score*score > best) {
                best = score*score;
                result = {a+j, signal*signal, z*z};
            }
        }
        return result;
    }

    void visit(int a, int b, Cut root, Scores prefix, bool priced=false) {
        const double r = dx*(b-a);
        if (r<=0.67 && !priced) {
            if (r>=L/16) prefix[4]=std::min(8.,prefix[4]+3*L*r*r/64);
            priced=true;
        }
        if (r<L/16) {
            for (int i=0; i<5; ++i) total[i] += (b-a)*std::min(8.,prefix[i]);
            return;
        }
        const Cut left = locate(a,root.at), right = locate(root.at,b);
        auto extend = [&](Cut next, double length) {
            Scores s = prefix;
            if (r<=16*L) {
                const Scores extra{0., next.saving(), left.saving()+right.saving()};
                for (int i=0; i<3; ++i)
                    s[i] += L/r*std::min(root.noise,root.gain+extra[i]);
                if (r>0.91)
                    s[3] += L/r*std::min(root.noise,root.gain+(length>0.91 ? next.saving() : 0.));
                if (r>0.67)
                    s[4] += L/r*std::min(root.noise,root.gain+(length>0.67 ? next.saving() : 0.));
            }
            if (!(s[0]<=s[1] && s[1]<=s[2] && s[3]<=s[1])) throw std::logic_error("order");
            return s;
        };
        visit(a,root.at,left,extend(left,dx*(root.at-a)),priced);
        visit(root.at,b,right,extend(right,dx*(b-root.at)),priced);
    }
};
} // namespace

int main(int argc, char** argv) {
    if (argc!=5) return 1;
    int mesh=std::stoi(argv[1]), blocks=std::stoi(argv[2]);
    int reps=std::stoi(argv[3]), phase=std::stoi(argv[4]);
    if (mesh<256 || blocks<1 || reps<2 || phase<0 || phase>=8) return 1;
    const double units=blocks*std::exp2(phase/8.);
    const auto size=std::llround(mesh*units);
    if (size>100000000) return 1;
    const int n=int(size);
    Tree t{L*units/n, std::vector<double>(n+1)};
    const uint64_t seed=7100+phase;
    std::mt19937_64 rng(seed);
    std::normal_distribution<double> normal;
    std::array<double,6> sum{}, squares{};
    for (int i=0; i<reps; ++i) {
        for (int k=1; k<=n; ++k) t.w[k]=t.w[k-1]+std::sqrt(t.dx)*normal(rng);
        t.total={};
        t.visit(0,n,t.locate(0,n),{});
        for (int j=0; j<6; ++j) {
            const double x=(j==3 ? t.total[2]-t.total[1] : t.total[j>3 ? j-1 : j])/n;
            sum[j]+=x;
            squares[j]+=x*x;
        }
    }
    std::cout << mesh << ',' << blocks << ',' << reps << ',' << phase << ',' << seed
              << std::fixed << std::setprecision(7);
    for (int j=0; j<6; ++j)
        std::cout << ',' << sum[j]/reps << ','
                  << std::sqrt((squares[j]-sum[j]*sum[j]/reps)/(reps*(reps-1.)));
    std::cout << '\n';
}
