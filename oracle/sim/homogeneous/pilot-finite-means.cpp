// Exploratory finite means for the forced-cut test. No confidence claim.
// g++ -O3 -std=c++17 pilot-finite-means.cpp -o pilot-finite-means
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdio>
#include <random>
#include <stdexcept>

constexpr double h = 19./160;
constexpr int end_site = 1536, trials = 196608;
constexpr std::array<int, 8> lengths{880, 944, 1024, 1088, 1152, 1280, 1408, end_site};

struct Moments {
    double s = 0, t = 0;
    void add(double v) { s += v; t += v*v; }
    double mean() const { return s/trials; }
    double se() const { return std::sqrt((t/trials-mean()*mean())/(trials-1)); }
};

int main() {
    std::mt19937_64 engine(73512648);
    std::normal_distribution<double> normal;
    const double tau = h*std::sqrt(h);
    std::array<double, 33> penalty{};
    for (int p=16; p<=32; ++p) penalty[p] = p*p*p*h*h*h/6;
    std::array<Moments, lengths.size()> scores;
    Moments delta;
    std::array<double, end_site+1> low, best, z, d;
    for (int rep=0; rep<trials; ++rep) {
        double height = 0, centre = 0;
        std::size_t index = 0;
        double previous = 0;
        for (int i=0; i<=end_site; ++i) {
            double x = normal(engine), y = normal(engine), w = normal(engine);
            z[i] = tau*x;
            d[i] = tau*(std::sqrt(x*x+y*y+w*w)-x)/2;
            low[i] = height-d[i];
            centre += 2*height;
            height += z[i];
            best[i] = i==0 ? 0. : -1.e90;
            for (int p=16; p<=std::min(i,32); ++p) {
                int j = i-p;
                double edge = -p*(low[j]+low[i])-penalty[p];
                best[i] = std::max(best[i], best[j]+edge);
                if (rep < 4) {
                    // Rebuild the centred score directly from independent cells.
                    double direct = p*(d[j]+z[j]+d[i])-penalty[p], correction = 0;
                    for (int k=1; k<p; ++k) direct += (p-2*k)*z[j+k];
                    for (int k=1; k<=p; ++k) correction += 2*(low[j+k]+d[j+k]);
                    if (std::abs(edge+correction-direct)>1.e-9)
                        throw std::logic_error("edge centring");
                }
            }
            if (i == lengths[index]) {
                double value = best[i]+centre;
                scores[index].add(value);
                if (i == 880) previous = value;
                if (i == 944) delta.add(value-previous);
                ++index;
            }
        }
    }
    std::puts("Exploratory only. Length, mean, standard error, threshold");
    for (std::size_t i=0; i<lengths.size(); ++i)
        std::printf("%4d %.6f %.6f %.6f\n", lengths[i], scores[i].mean(), scores[i].se(),
                    lengths[i]*h*.872-6.95);
    std::printf("944 minus 880 on each path %.6f %.6f\n", delta.mean(), delta.se());
}
