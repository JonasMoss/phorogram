// First completion of a cheap stretch at floor 1.9 and zero price.
// g++ -O3 -std=c++17 local-renewal.cpp -o local-renewal
// ./local-renewal --check    or    ./local-renewal
#define TRIPLE_LIBRARY
#include "local-triples.cpp"

namespace {
constexpr double kappa = 1.30, theta = .45, cap = 9., mesh = 1./16;
constexpr int top = 12;
const double truncated_mean = 1 - 6 * std::exp(-4.5) / std::sqrt(2 * std::acos(-1.))
                              + 8 * std::erfc(3 / std::sqrt(2.));

struct Packing {
    // For each threshold retain the first available starting point.
    vector<int> start, count;
    int highest = -1;
    Packing() : start(1 + int(std::ceil(2*d*top*(kappa+theta*cap)/mesh))),
                count(start.size()) {}
    void add(int a, int b, double gain) {
        int level = int(std::floor(gain / mesh));
        require(level < int(start.size()));
        // Candidates are visited by increasing finish, then DECREASING start.
        // At this finish the first list above a level has the latest start.
        for (int j = highest + 1; j <= level; ++j) {
            if (start[j] <= a) {
                ++count[j];
                start[j] = b;
            }
        }
        highest = max(highest, level);
    }
    double value(double length) const {
        long long mass = 0;
        for (size_t j = 1; j < count.size(); ++j) {
            require(count[j] <= count[j-1]);
            mass += count[j];
        }
        return kappa - mesh * (mass + .5 * count[0]) / length;
    }
};
using Packs = std::array<std::array<Packing, 2>, top+1>;
struct Arc { double score, loss, length, control; };
struct Candidate { int a, b, k; double gains[2]; };

vector<double> noise(int n, int rate, uint32_t seed) {
    Random random{seed};
    vector<double> w(n+1);
    for (int i = 1; i < n; i += 2) {
        double radius = std::sqrt(-2*(d/rate)*std::log(random.uniform()));
        double angle = 2*std::acos(-1.)*random.uniform();
        w[i] = w[i-1] + radius * std::cos(angle);
        w[i+1] = w[i] + radius * std::sin(angle);
    }
    return w;
}

Packs solve(const vector<double>& w, int m, int K, vector<Candidate>* save = nullptr) {
    int n = int(w.size()) - 1;
    double step = d/m;
    int h = max(1, 5*m/8);
    vector<double> J(n+1), integral(n+1);
    for (int i = h; i+h <= n; ++i) {
        double z = w[i+h] - w[i-h];
        J[i] = min(cap, z*z/(2*h*step)) - truncated_mean;
    }
    for (int i = 1; i <= n; ++i)
        integral[i] = integral[i-1] + step * (J[i-1] + J[i])/2;
    vector<Arc> arcs(size_t(n+1)*(m+1));
    auto arc = [&](int a, int k) -> Arc& {return arcs[size_t(a)*(m+1)+k-m];};
    for (int a = 0; a <= n; ++a) {
        for (int k = m; k <= min(2*m,n-a); ++k) {
            int b = a+k;
            double l = k*step, z = w[b]-w[a], N = z*z/l, B = l*l*l/12;
            arc(a,k) = {N-B-l*(w[a]+w[b]), B+N, l, integral[b]-integral[a]};
        }
    }
    // Reverse the longest path recursion separately for each right endpoint.
    // A width greater than 2d could be split, so it never needs to be tried.
    int width = 2*m*K;
    vector<double> best(width+1,-inf);
    vector<int> cnt(width+1), next(width+1);
    best[0] = 0;
    Packs result;
    for (int b = m; b <= n; ++b) {
        for (auto& r : result) for (auto& f : r) f.highest = -1;
        for (int s = m; s <= min(width,b); ++s) {
            int a = b-s, cut = 0;
            double score = -inf;
            auto row = &arc(a,m);
            for (int k = m; k <= min(2*m,s); ++k) {
                double trial = row[k-m].score + best[s-k];
                if (trial > score) {
                    score = trial;
                    cut = k;
                }
            }
            require(cut > 0);
            best[s] = score;
            next[s] = cut;
            int g = cnt[s] = 1 + cnt[s-cut];
            if (g < 4 || g > K || g%2) continue;
            double gain = 0, control = 0;
            for (int j = 0, r = s; j < g; ++j) {
                int k = next[r];
                auto& x = arc(b-r,k);
                double p = min(2, min(j, g-j-1)) * (g*.5/(g-3));
                gain += p * (kappa*x.length - x.loss);
                control += p * x.control;
                r -= k;
            }
            result[g][0].add(a,b,gain);
            result[g][1].add(a,b,gain+theta*control);
            if (save) save->push_back({a,b,g,{gain,gain+theta*control}});
        }
    }
    return result;
}

// Exhaust the partitions on small lattices with raw chord energies, including
// wider bins, then count disjoint intervals by dynamic programming.
void check(int m, uint32_t seed) {
    int n = 10*m, K = 4, h = max(1,5*m/8);
    auto w = noise(n,m,seed);
    vector<Candidate> found;
    auto packs = solve(w,m,K,&found);
    double step = d/m;
    auto y = [&](int i){double t = i*step; return w[i] + t*t/2;};
    size_t pos = 0;
    for (int b = m; b <= n; ++b) {
        for (int a = b-m; a >= max(0,b-2*K*m); --a) {
            vector<int> list{a}, win;
            double best = -inf;
            auto visit = [&](auto& self,int i,double score) -> void {
                if (i == b && score > best) {
                    win = list;
                    best = score;
                }
                for (int j = i+m; j <= b; ++j) {
                    list.push_back(j);
                    double z = y(j)-y(i);
                    self(self,j,score+z*z/((j-i)*step));
                    list.pop_back();
                }
            };
            visit(visit,a,0.);
            if (win.size()!=5) continue;
            require(pos<found.size());
            const auto& item = found[pos++];
            require(item.a==a && item.b==b && item.k==4);
            double gain=0, control=0;
            for(int r=1; r<=2; ++r) {
                int i=win[r],j=win[r+1];
                double l=(j-i)*step;
                gain += 2*l*(kappa - l*l/12 - std::pow((w[j]-w[i])/l,2));
                for(int u=i; u<=j; ++u) {
                    double z = (w[u+h]-w[u-h])/std::sqrt(2*h*step);
                    control += ((u==i || u==j)?1:2)*step*(min(cap,z*z)-truncated_mean);
                }
            }
            require(std::abs(item.gains[0]-gain)<1e-8);
            require(std::abs(item.gains[1]-gain-theta*control)<1e-8);
        }
    }
    require(pos==found.size());
    for(int c=0;c<2;++c) {
        auto& counts=packs[4][c].count;
        for(int j=0;j<int(counts.size());++j) {
            vector<int> dp(n+1);
            size_t t=0;
            for(int b=1;b<=n;++b) {
                dp[b]=dp[b-1];
                while(t<found.size() && found[t].b==b) {
                    auto& v=found[t++];
                    if(v.gains[c]>=j*mesh) dp[b]=max(dp[b],1+dp[v.a]);
                }
            }
            require(dp[n]==counts[j]);
            if(!dp[n]) break;
        }
    }
}
} // namespace

int main(int argc,char**argv) {
    if(argc==2 && std::string(argv[1])=="--check") {
        for(int m=1;m<=3;++m)
            for(uint32_t seed=881;seed<921;++seed) check(m,seed);
        std::puts("120 exhaustive checks passed");
        return 0;
    }
    require(argc==1);
    constexpr int T=4096;
    std::puts("grid,floors,k,raw,controlled");
    for(int m : {8,16,32,64}) {
        auto w=noise(T*m,m,127713+m);
        auto sets=solve(w,m,top);
        for(int k=4;k<=top;k+=2)
            std::printf("%d,%d,%d,%.6f,%.6f\n",m,T,k,
                        sets[k][0].value(T*d),sets[k][1].value(T*d));
        std::fflush(stdout);
    }
}
