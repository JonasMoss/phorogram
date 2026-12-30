// Learn a small observable record for a fair-sign lower certificate.
// Build in this folder with g++ -std=c++17 -O3 local-predict.cpp -o predict
// Run ./predict --small for two and three steps per floor, ./predict for all.
#include <map>
#define DIAGRAM_LIBRARY
#include "local-diagram.cpp"

struct Vertex {
    int next[2];
    I cost[2], visits;
};
struct Graph {
    I offset, scale;
    vector<vector<Vertex>> rows;
};
struct Bet {
    int next[2];
    I stake;
};

template<int m> Graph graph() {
    Grid<m> g;
    Value root = g.solve();
    Graph ans{root.off, g.D, {}};
    vector<int> index(g.a.nodes.size());
    vector<int> active{root.id};
    vector<I> visits{1};
    for (int t = g.n; t > 0; t--) {
        std::set<int> next;
        for (int id : active)
            for (bool b : {false, true})
                next.insert(g.a.child({id, 0}, t, b).id);
        int k = 0;
        for (int id : next) {
            assert(id >= 0);
            index[id] = k++;
        }
        vector<I> counts(next.size());
        vector<Vertex> row;
        for (size_t i = 0; i < active.size(); i++) {
            Vertex v{};
            v.visits = visits[i];
            for (int b : {0, 1}) {
                Value y = g.a.child({active[i], 0}, t, b);
                v.next[b] = index[y.id];
                v.cost[b] = y.off;
                counts[v.next[b]] += v.visits;
            }
            row.push_back(v);
        }
        ans.rows.push_back(std::move(row));
        active.assign(next.begin(), next.end());
        visits.swap(counts);
    }
    assert(active.size() == 1 && visits[0] == (I(1) << g.n));
    return ans;
}

using Table = vector<vector<I>>;
using Strategy = vector<vector<Bet>>;
using Weight = std::pair<__int128, int>;

// Return the guaranteed remainder for each possible starting diagram id.
vector<I> apply_bet(const vector<Vertex>& row, const Table& future, Bet p) {
    const auto& left = future[p.next[0]];
    const auto& right = future[p.next[1]];
    vector<I> out;
    out.reserve(row.size());
    for (const Vertex& v : row)
        out.push_back(min(v.cost[0] + left[v.next[0]] + p.stake,
                          v.cost[1] + right[v.next[1]] - p.stake));
    return out;
}

// For each diagram id ask what the best bet would be given the
// existing future states. The observer cannot see this id directly.
Strategy learn(const Graph& g, int K, int tests, __int128& total) {
    assert(K > 0 && tests > 0);
    I bound = I(1024) * g.scale;
    Table future{{0}};
    total = __int128(g.offset) << g.rows.size();
    Strategy out(g.rows.size());
    for (int t = int(g.rows.size()) - 1; t >= 0; --t) {
        const auto& row = g.rows[t];
        int n = int(row.size());
        vector<Bet> single(n);
        vector<I> target(n), twice_ideal(n);
        for (int i = 0; i < n; i++) {
            const auto& v = row[i];
            I x[2] = {-2 * bound, -2 * bound};
            for (int b : {0, 1}) {
                for (int j = 0; j < int(future.size()); j++) {
                    I y = v.cost[b] + future[j][v.next[b]];
                    if (y > x[b]) {
                        x[b] = y;
                        single[i].next[b] = j;
                    }
                }
            }
            I a = single[i].stake = (x[1] - x[0]) / 2;
            target[i] = min(x[0] + a, x[1] - a);
            twice_ideal[i] = x[0] + x[1];
        }
        // Start from frequent ids. Thereafter test the leading ids by
        // visit count times missed credit, maximising the total gain.
        Table here;
        vector<I> best(n, -2 * bound);
        vector<Weight> rank(n);
        for (int k = 0; k < min(n, K); k++) {
            for (int i = 0; i < n; i++) {
                I gap = k ? target[i] - best[i] : 1;
                assert(gap >= 0);
                rank[i] = {__int128(gap) * row[i].visits, -i};
            }
            int limit = min(n, tests);
            std::partial_sort(rank.begin(), rank.begin() + limit, rank.end(),
                              [](Weight a, Weight b) { return a > b; });
            if (!rank[0].first)
                break;
            __int128 top = -1;
            Bet choice{};
            vector<I> result;
            for (int j = 0; j < limit && rank[j].first; j++) {
                Bet p = single[-rank[j].second];
                vector<I> candidate = apply_bet(row, future, p);
                __int128 gain = 0;
                for (int i = 0; i < n; i++)
                    if (candidate[i] > best[i])
                        gain += __int128(candidate[i] - best[i]) * row[i].visits;
                if (gain > top) {
                    top = gain;
                    choice = p;
                    result.swap(candidate);
                }
            }
            assert(top > 0);
            for (int i = 0; i < n; i++) {
                assert(result[i] >= -bound && result[i] <= bound);
                best[i] = max(best[i], result[i]);
            }
            out[t].push_back(choice);
            here.push_back(std::move(result));
        }
        // Sum true cost less the loss from using these records.
        for (int i = 0; i < n; i++) {
            const auto& v = row[i];
            I loss = twice_ideal[i] - 2 * best[i];
            assert(loss >= 0);
            total += (__int128(v.visits) << (g.rows.size() - t - 1)) *
                     (v.cost[0] + v.cost[1] - loss);
        }
        future.swap(here);
    }
    return out;
}

// Replay the chosen finite automaton forwards. Keep the minimum over
// all sign prefixes giving the same (diagram id, observer state).
void verify(const Graph& g, int K, const Strategy& bets, __int128 total, I expected) {
    int n = int(g.rows.size());
    std::unordered_map<I, __int128> start{{0, g.offset}}, finish;
    I reached = 0;
    int width = 0;
    for (int t = 0; t < n; t++) {
        finish.clear();
        width = max(width, int(bets[t].size()));
        reached += start.size();
        assert(width <= K);
        for (auto [key, value] : start) {
            const Vertex& v = g.rows[t].at(key / K);
            Bet p = bets[t].at(key % K);
            for (int b : {0, 1}) {
                assert(p.next[b] >= 0 && p.next[b] < K);
                I k = I(v.next[b]) * K + p.next[b];
                __int128 loss = value + v.cost[b] + (b ? -p.stake : p.stake);
                auto [it, fresh] = finish.emplace(k, loss);
                if (!fresh)
                    it->second = min(it->second, loss);
            }
        }
        start.swap(finish);
    }
    assert(start.size() == 1 && start.count(0));
    __int128 numer = start.at(0);
    assert(numer >= -(__int128(1) << 62) && numer <= (__int128(1) << 62));
    assert(1000000 * numer / g.scale == expected);
    assert(total == numer * (__int128(1) << n));
    std::printf("m=%d K=%d width=%d pairs=%lld lower=%lld/%lld = %.10Lf\n",
                n / 12, K, width, (long long)reached, (long long)numer,
                (long long)g.scale, (long double)numer / g.scale);
    std::fflush(stdout);
}

void check(const Graph& g, int K, I expected) {
    assert(g.scale > 0 && g.scale < (I(1) << 47));
    assert(g.offset >= 0 && g.offset < 4 * g.scale && g.rows.size() <= 48);
    for (const auto& row : g.rows)
        for (const Vertex& v : row) {
            assert(0 < v.visits && v.visits < (I(1) << 48));
            for (I y : v.cost)
                assert(0 <= y && y < 4 * g.scale);
        }
    __int128 total;
    auto bets = learn(g, K, 8, total);
    verify(g, K, bets, total, expected);
}

// Upper-bound every two-record additive certificate, for m=2 only.
// Counts at step t are numerator masses with denominator 2^t.
using PairMass = std::array<int, 30>;
void check_two_records(const Graph& g) {
    constexpr int n = 24, skip = 5, width = 15;
    assert(g.rows.size() == n && g.scale > 0 && g.scale < 1000000000);
    assert(g.offset >= 0 && g.offset < 4 * g.scale);
    for (int t = 0; t < skip; t++) {
        assert(g.rows[t].size() == 1 && g.rows[t+1].size() == 1);
        for (int b : {0, 1})
            assert(g.rows[t][0].cost[b] == 0);
    }
    // E[t] totals all fair suffix costs, diff[t] subtracts the
    // negative first sign's total from the positive one's.
    vector<vector<I>> E(n + 1), diff(n);
    vector<vector<int>> order(n);
    E[n] = {0};
    for (int t = n - 1; t >= 0; t--) {
        I count = I(1) << (n - t - 1);
        assert(g.rows[t].size() <= width);
        for (Vertex v : g.rows[t]) {
            for (I y : v.cost)
                assert(0 <= y && y < 4 * g.scale);
            I l = E[t+1].at(v.next[0]) + count * v.cost[0];
            I r = E[t+1].at(v.next[1]) + count * v.cost[1];
            E[t].push_back(l + r);
            diff[t].push_back(r - l);
            order[t].push_back(int(order[t].size()));
        }
        std::stable_sort(order[t].begin(), order[t].end(),
                         [&](int a, int b) { return diff[t][a] < diff[t][b]; });
    }
    I den = g.scale << n;
    PairMass root{};
    root[0] = 1 << skip;
    std::map<PairMass, I> here;
    here[root] = E[0][0] + (g.offset << n);
    for (int t = skip; t < n; t++) {
        std::map<PairMass, I> next;
        I best = 0;
        int passed = 0;
        for (const auto& [mass, prev] : here) {
            std::array<int, width> bundles[4]{};
            I value = prev;
            for (int j : {0, 1}) {
                int left = 0;
                for (int i : order[t])
                    left += mass[width * j + i];
                for (int i : order[t]) {
                    int c = mass[width * j + i];
                    // The baseline split sends c units each way.
                    int p = min(left, 2 * c);
                    left -= p;
                    value += (p - c) * diff[t][i];
                    const auto& v = g.rows[t][i];
                    bundles[2*j].at(v.next[0]) += 2*c - p;
                    bundles[2*j+1].at(v.next[1]) += p;
                }
                assert(!left);
            }
            assert(0 <= value && value <= prev);
            best = max(best, value);
            if (__int128(1000000) * value <= __int128(804532) * den)
                continue;
            ++passed;
            for (int mask = 0; mask < 8; mask++) {
                PairMass a{};
                for (int z = 0; z < 4; z++)
                    for (int i = 0; i < width; i++)
                        a[width*((mask >> z) & 1)+i] += bundles[z][i];
                auto mid = a.begin() + width;
                if (std::lexicographical_compare(mid, a.end(), a.begin(), mid))
                    std::swap_ranges(a.begin(), mid, mid);
                I& q = next[a];
                q = max(q, value);
            }
        }
        std::printf("t=%d histograms=%zu passed=%d best=%.9Lf\n",
                    t, here.size(), passed, (long double)best / den);
        if (next.empty())
            return;
        here.swap(next);
    }
    assert(false);
}

// Upper tests by pair- and triple-uniform laws on sign words.
void parity_upper(const Graph& g, vector<int> masks, int order, int ceiling) {
    assert(order == 2 || order == 3);
    assert(masks.size() == g.rows.size());
    std::set<int> used;
    for (int k : masks) {
        assert(1 <= std::abs(k) && std::abs(k) < 64);
        assert(used.insert(std::abs(k)).second);
    }
    I sum = 0;
    int count = 1 << (4 + order);
    for (int u = 0; u < count; u++) {
        int v = 0;
        sum += g.offset;
        for (size_t i = 0; i < masks.size(); i++) {
            int k = masks[i];
            int b = (k < 0) ^ (u >= 64) ^ __builtin_parity(u & std::abs(k));
            const auto& e = g.rows[i][v];
            sum += e.cost[b];
            v = e.next[b];
        }
    }
    assert(__int128(1000000) * sum < __int128(ceiling) * count * g.scale);
    std::printf("m=%zu degree=%d upper=%.9Lf\n", masks.size() / 12, order,
                (long double)sum / count / g.scale);
}

// The lower certificate is a polynomial on the middle eight signs.
// A decimal index names the signs in a product, one-based.
int cubic_lower(int word) {
    constexpr int terms[][2] = {
        {1,308}, {2,371}, {3,217}, {4,154}, {12,-133}, {13,-133},
        {23,545}, {24,-246}, {34,916}, {35,-379}, {45,1091}, {123,308},
        {124,-175}, {134,-175}, {234,196}, {235,-266}, {245,-266}, {345,-112}
    };
    int value = 8269;
    for (const auto& term : terms) {
        int a = 1, b = 1;
        for (int i = term[0]; i; i /= 10) {
            int j = i % 10 - 1;
            a *= 2 * ((word >> j) & 1) - 1;
            b *= 1 - 2 * ((word >> (7 - j)) & 1);
        }
        if (term[0] == 45)
            b = 0; // Already fixed by reversal and sign flip.
        value += term[1] * (a + b);
    }
    return value;
}

void check_cubic(const Graph& g) {
    assert(g.rows.size() == 24);
    int total = 0;
    for (int i = 0; i < 256; i++)
        total += cubic_lower(i);
    assert(total == 256 * 8269);
    // Verify that signs outside the middle 14 are irrelevant.
    for (int i = 0; i < 24; i++)
        if (i < 5 || i >= 19)
            for (const auto& v : g.rows[i])
                assert(v.cost[0] == v.cost[1] && v.next[0] == v.next[1]);
    for (int w = 0; w < (1 << 14); w++) {
        int v = 0;
        I cost = g.offset;
        for (int i = 0; i < 24; i++) {
            int b = ((w << 5) >> i) & 1;
            const auto& e = g.rows[i][v];
            cost += e.cost[b];
            v = e.next[b];
        }
        assert(__int128(10000) * cost >= __int128(g.scale) * cubic_lower((w >> 3) & 255));
    }
    parity_upper(g, {16,17,18,19,20, -15,8,13,-7,3,-4,14,6,12,9,-5,-10,-2,-11,
                     21,22,23,24,25}, 2, 785926);
}

void check_three_way(const Graph& g) {
    parity_upper(g, {19,50,26,33,60,-6,21,23,-58,-39,-32,51,8,-13,-56,3,43,-37,
                     -45,54,35,62,-48,1,-9,-7,20,24,-16,-30,34,-25,59,27,-2,18},
                 3, 776945);
}
int main(int argc, char** argv) {
    bool small = argc == 2 && std::string(argv[1]) == "--small";
    if (argc != 1 && !small)
        return 2;
    const auto first = graph<2>();
    check(first, 3, 835290);
    check_two_records(first);
    check_cubic(first);
    const auto g = graph<3>();
    check(g, 22, 825537);
    check_three_way(g);
    check(g, 24, 835492);
    check(g, 32, 859471);
    if (!small) {
        const auto large = graph<4>();
        check(large, 128, 774591);
        check(large, 256, 841600);
    }
}
