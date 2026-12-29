// Same exact-score lattice windows as local-triples.cpp at d=1.9, price zero.
#define TRIPLE_LIBRARY
#include "local-triples.cpp"

// Integrate the local inverse over the middle bin. Of the four cuts
// only the two outer cuts can enter or leave the search interval.
double local(const vector<double> &w, int m, int i, int j, int k, int l) {
    double step = d / m;
    auto x = [&](int t) { return (t - 6 * m) * step; };
    auto sec = [&](int a, int b) { return (x(a) + x(b)) / 2 + (w[b] - w[a]) / (x(b) - x(a)); };
    if (j >= 7 * m || k <= 5 * m)
        return 0;
    double a = max(-d, x(j)), b = min(d, x(k));
    double val = 0;
    auto cube = [](double z) { return z * z * z; };
    while (a < b) {
        double next = b;
        if (x(i) + 2 * d > a)
            next = min(next, x(i) + 2 * d);
        if (x(l) - 2 * d > a)
            next = min(next, x(l) - 2 * d);
        std::array<int, 4> cuts = {i, j, k, l};
        int first = x(i) + 2 * d > a ? 0 : 1, last = x(l) - 2 * d <= a ? 3 : 2;
        double len = 0;
        for (int u = first; u <= last; u++) {
            double lo = a, hi = next;
            for (int v = first; v < u; v++)
                lo = max(lo, sec(cuts[v], cuts[u]));
            for (int v = u + 1; v <= last; v++)
                hi = min(hi, sec(cuts[u], cuts[v]));
            if (hi > lo) {
                len += hi - lo;
                val += (cube(hi - x(cuts[u])) - cube(lo - x(cuts[u]))) / 3;
            }
        }
        require(std::abs(len - (next - a)) < 1e-9);
        a = next;
    }
    double drop = sec(i, j) - sec(j, k);
    if (j > 5 * m && drop > 0)
        val += 1 + (x(j) - x(i)) * (x(k) - x(j)) * drop / 2;
    return val / (2 * d);
}

using Costs = std::array<double, 5>;
Costs calculate(const vector<double> &w, int m) {
    Window t(m, w);
    Result r;
    r.fill(inf);
    auto joint = t.local_scores(r);
    auto arg = [&](int a, int b) { return t.split[a * (t.n + 1) + b]; };
    Costs empty;
    empty.fill(inf);
    vector<Costs> dp((t.n + 1) * (t.n + 1), empty);
    Costs answer = empty;
    for (int l = 3 * m; l <= t.n; l++)
        for (int i = max(0, l - 6 * m); i <= l - 3 * m; i++) {
            double best = -inf;
            int k = -1;
            for (int y = i + 2 * m; y <= l - m; y++) {
                double trial = t.pair[i][y] + t.score[y][l];
                if (trial > best) {
                    best = trial;
                    k = y;
                }
            }
            if (best < joint[i][l])
                continue;
            int j = arg(i, k);
            if (l - k > 2 * m || k - j > 2 * m || j - i > 2 * m)
                continue;
            require(arg(j, l) == k);
            Costs &src = dp[i * (t.n + 1) + k];
            if (i <= 2 * m)
                src.fill(0);
            if (src[0] == inf)
                continue;
            double u = local(w, m, i, j, k, l);
            Costs &dst = dp[j * (t.n + 1) + l];
            for (int z = 0; z <= 4; z++) {
                double price = (z * u + (4 - z) * t.cost[j][k]) / 4;
                dst[z] = min(dst[z], src[z] + price);
                if (l >= 10 * m)
                    answer[z] = min(answer[z], dst[z]);
            }
        }
    require(std::abs(answer[0] - r[Local]) < 1e-8);
    for (int z = 1; z < 4; z++)
        require(2 * answer[z] + 1e-8 >= answer[z - 1] + answer[z + 1]);
    return answer;
}

int main() {
    std::puts("steps,paths,seed,0,se,quarter,se,half,se,three_quarters,se,1,se,quarter_minus_zero,se,one_minus_zero,se");
    for (Batch b : std::array<Batch, 4>{{{8, 1024, 19001, 32},
                                         {16, 1024, 19002, 12},
                                         {32, 384, 19003, 8},
                                         {64, 192, 19004, 8}}}) {
        Random rng{uint32_t(b.seed)};
        std::array<Moment, 7> stats{};
        for (int i = 0; i < b.n; i++) {
            auto path = rng.path(b.m, b.radius);
            auto val = calculate(path, b.m);
            if (i < 5) {
                std::reverse(path.begin(), path.end());
                auto back = calculate(path, b.m);
                for (int z = 0; z <= 4; z++)
                    require(std::abs(val[z] - back[z]) < 1e-8);
            }
            for (int z = 0; z <= 4; z++)
                stats[z].add(val[z]);
            stats[5].add(val[1] - val[0]);
            stats[6].add(val[4] - val[0]);
        }
        std::printf("%d,%d,%d", b.m, b.n, b.seed);
        for (auto &x : stats)
            x.print(b.n);
        std::puts("");
        std::fflush(stdout);
    }
}
