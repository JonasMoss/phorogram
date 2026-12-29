// Diagnostic pathwise upper bound on Q23. Requires JOINT and REFINE.
// Floating point nominates chains. The certificate uses only integers.
namespace upper {
constexpr int coarse = 16;
constexpr I missed = I(1) << 50;
struct Levels {
    vector<vector<Cut>> all;
    Levels(const Path &p) {
        for (int m = coarse; m <= finest; m *= 2) {
            auto &v = all.emplace_back();
            v.reserve(12 * m);
            for (int j = 0; j < 12 * m; j++)
                v.push_back(p.cell(j, m));
        }
    }
};
struct Verify {
    const Levels &grid;
    const Cut &a, &b, &c, &d;
    Rival q;
    const Cut &first, &last;
    Verify(const Levels &g, const Cut &a, const Cut &b, const Cut &c, const Cut &d, const Cut &u,
           const Cut &v)
        : grid(g), a(a), b(b), c(c), d(d), first(u), last(v) {
        assert(abs(u.x - b.x) + u.r <= b.r && abs(v.x - c.x) + v.r <= c.r);
        assert(abs(u.h - b.h) + u.e <= b.e && abs(v.h - c.h) + v.e <= c.e);
        q.triple(a, u, v, d);
    }
    bool pair(int lev, int i) {
        const Cut &x = grid.all[lev][i];
        if (x.x + x.r < a.x - a.r + U || x.x - x.r > d.x + d.r - U)
            return true;
        Edge p(a, x), r(x, d);
        I upper = p.score + r.score + x.change(p.slope, r.slope);
        if (q.beats(a, d, upper, p.slope, r.slope))
            return true;
        if (lev + 1 >= int(grid.all.size()))
            return false;
        return pair(lev + 1, 2 * i) && pair(lev + 1, 2 * i + 1);
    }
    // Once an interval is wholly in the old time box, only heights
    // outside its old height box need elimination for this coordinate.
    struct Outside {
        Cut parts[2];
        int count = 0;
        bool inside;
        Outside(const Cut &x, const Cut &old) {
            int lo = x.h - x.e, hi = x.h + x.e, a = old.h - old.e, b = old.h + old.e;
            inside = abs(x.x - old.x) <= x.r + old.r && hi >= a && lo <= b;
            auto add = [&](int l, int h) {
                parts[count++] = Cut(x.x, x.r, (l + h) / 2, (h - l + 1) / 2);
            };
            if (abs(x.x - old.x) + x.r > old.r)
                parts[count++] = x;
            else {
                if (lo < a)
                    add(lo, min(a, hi));
                if (hi > b)
                    add(max(b, lo), hi);
            }
        }
    };
    bool both(const Cut &x, const Cut &y) const {
        Edge p(a, x), t(x, y), r(y, d);
        I upper =
            p.score + t.score + r.score + x.change(p.slope, t.slope) + y.change(t.slope, r.slope);
        return q.beats(a, d, upper, p.slope, r.slope);
    }
    static bool one(const Cut &a, const Cut &x, const Cut &d, const Cut &u) {
        if (x.x + x.r < a.x - a.r + U || x.x - x.r > d.x + d.r - U)
            return true;
        Rival alt;
        alt.split(a, u, d);
        Edge p(a, x), r(x, d);
        I upper = p.score + r.score + x.change(p.slope, r.slope);
        return alt.beats(a, d, upper, p.slope, r.slope);
    }
    // A challenger outside only one box can be compared by keeping
    // its other cut. Replacing both is needed only if both are outside.
    bool partial(const Cut &x, const Cut &y) const {
        Outside i(x, b), j(y, c);
        if (j.inside)
            for (int r = 0; r < i.count; r++)
                if (!one(a, i.parts[r], c, first))
                    return false;
        if (i.inside)
            for (int s = 0; s < j.count; s++)
                if (!one(b, j.parts[s], d, last))
                    return false;
        for (int r = 0; r < i.count; r++)
            for (int s = 0; s < j.count; s++)
                if (!both(i.parts[r], j.parts[s]))
                    return false;
        return true;
    }
    bool triple(int lev, int i, int k) {
        const Cut &x = grid.all[lev][i], &y = grid.all[lev][k];
        if (x.x + x.r < a.x - a.r + U || y.x - y.r > d.x + d.r - U ||
            max(x.x - x.r, a.x - a.r + U) + U > min(y.x + y.r, d.x + d.r - U))
            return true;
        if (both(x, y) || partial(x, y))
            return true;
        if (lev + 1 >= int(grid.all.size()))
            return false;
        for (int ix = 2 * i; ix <= 2 * i + 1; ix++)
            for (int iy = 2 * k; iy <= 2 * k + 1; iy++)
                if (!triple(lev + 1, ix, iy))
                    return false;
        return true;
    }
    bool valid() {
        int lo = (a.x - a.r + 6 * U) / (U / coarse) + coarse - 1,
            hi = (d.x + d.r + 6 * U) / (U / coarse) - coarse;
        for (int i = lo; i <= hi; i++)
            if (!pair(0, i))
                return false;
        for (int i = lo; i <= hi - coarse + 1; i++)
            for (int k = i + coarse - 1; k <= hi; k++)
                if (!triple(0, i, k))
                    return false;
        return true;
    }
};
I uppercost(const Cut &a, const Cut &b) {
    I lo = b.x - a.x - a.r - b.r, hi = b.x - a.x + a.r + b.r;
    assert(lo >= U && hi <= 2 * U);
    int overlap = max(0, min(U, b.x + b.r) - max(-U, a.x - a.r));
    I delta = abs(I(b.h) - a.h) + a.e + b.e;
    I num = 6859LL * (hi * hi - I(U) * U), den = 12000LL * U;
    __int128 sq = __int128(2048) * delta * delta;
    I rate = (num + den - 1) / den + I((sq + lo * lo - 1) / (lo * lo));
    return (rate * overlap + U - 1) / U;
}
struct Node {
    int i, t, k;
    vector<int> next;
    bool can = false;
    I best = missed;
};
// At most 768 proposed cuts. Keep only the best two- and three-bin
// splits at fixed witness endpoints. A rejected proposal costs no credit.
struct Proposal {
    vector<Cut> points;
    vector<Node> graph;
    vector<int> order;
    Proposal(const Path &p) {
        constexpr int m = 32;
        for (int i = 0; i < 12 * m; i++) {
            auto j = p.query(i * finest / m, (i + 1) * finest / m);
            points.push_back(p.bands[j.lo].low);
            points.push_back(p.bands[j.hi].high);
        }
        std::sort(points.begin(), points.end(), [](auto &a, auto &b) { return a.x < b.x; });
        int h = points.size();
        vector<double> score(h * h, -1e80), two(h * h, -1e80);
        vector<int> arg(h * h, -1), id(h * h, -1), ns(h);
        for (int i = 0; i < h; i++) {
            int t = i;
            while (t < h && points[t].x - points[i].x < U + points[t].r + points[i].r)
                t++;
            ns[i] = t;
            for (int k = t; k < h && points[k].x - points[i].x <= 6 * U; k++) {
                double z = (points[k].y - points[i].y) / double(H);
                score[i * h + k] = z * z * U / (points[k].x - points[i].x);
            }
        }
        for (int i = 0; i < h; i++)
            for (int j = ns[i]; j < h && points[j].x - points[i].x <= 5 * U; j++)
                for (int k = ns[j]; k < h && points[k].x - points[i].x <= 6 * U; k++) {
                    double s = score[i * h + j] + score[j * h + k];
                    if (s > two[i * h + k]) {
                        two[i * h + k] = s;
                        arg[i * h + k] = j;
                    }
                }
        auto get = [&](int i, int k) {
            int &a = id[i * h + k];
            if (a < 0) {
                a = graph.size();
                graph.push_back({i, arg[i * h + k], k, {}});
            }
            return a;
        };
        for (int i = 0; i < h; i++)
            for (int b = ns[i]; b < h && points[b].x - points[i].x <= 6 * U; b++) {
                if (points[b].x - points[i].x < 3 * U)
                    continue;
                double best = two[i * h + b];
                int k = -1;
                for (int x = ns[i]; x < b && ns[x] <= b; x++) {
                    double v = two[i * h + x] + score[x * h + b];
                    if (v > best) {
                        best = v;
                        k = x;
                    }
                }
                if (k < 0)
                    continue;
                int j = arg[i * h + k];
                if (j < 0 || arg[j * h + b] != k || points[j].x - points[i].x > 2 * U ||
                    points[k].x - points[j].x > 2 * U || points[b].x - points[k].x > 2 * U ||
                    points[j].x <= -4 * U || points[k].x >= 4 * U)
                    continue;
                int src = get(i, k), dst = get(j, b);
                graph[src].next.push_back(dst);
            }
        for (int i = 0; i < int(graph.size()); i++)
            order.push_back(i);
        std::sort(order.begin(), order.end(),
                  [&](int i, int j) { return graph[i].t < graph[j].t; });
        for (auto it = order.rbegin(); it != order.rend(); ++it) {
            auto &node = graph[*it];
            node.can = points[node.k].x >= 4 * U;
            for (int j : node.next)
                if (graph[j].can) {
                    node.can = true;
                    break;
                }
        }
    }
    // Find the cheapest complete chain of certified transitions.
    // All coordinates in consecutive boxes must respect both width limits.
    I verify(const Levels &grid, int old) {
        vector<Cut> box;
        for (auto &x : points)
            box.push_back(abs(x.x) >= 4 * U ? x : Cut(x.x, U / old, x.h, H / 256 + x.e));
        auto ok = [](const Cut &a, const Cut &b) {
            int w = b.x - a.x, r = a.r + b.r;
            return w - r >= U && w + r <= 2 * U;
        };
        auto &g = graph;
        constexpr I limit = missed;
        I best = limit;
        for (auto &v : g)
            v.best = limit;
        for (int id : order) {
            auto &u = g[id];
            if (!u.can)
                continue;
            auto &a = box[u.i], &b = box[u.t], &c = box[u.k];
            if (a.x <= -4 * U) {
                assert(a.x + a.r <= -4 * U);
                if (!ok(a, b) || !ok(b, c))
                    continue;
                u.best = uppercost(a, b) + uppercost(b, c);
            }
            if (u.best >= best)
                continue;
            if (c.x >= 4 * U) {
                assert(c.x - c.r >= 4 * U);
                best = u.best;
                continue;
            }
            for (int j : u.next) {
                auto &v = g[j];
                assert(u.t == v.i && u.k == v.t);
                if (!v.can)
                    continue;
                const auto &d = box[v.k];
                if (!ok(c, d))
                    continue;
                I next = u.best + uppercost(c, d);
                if (next >= min(v.best, best))
                    continue;
                if (!Verify(grid, a, b, c, d, points[u.t], points[u.k]).valid())
                    continue;
                v.best = next;
            }
        }
        return best;
    }
};
// Score lower bound on the fixed span [-6,6]. Use only genuine
// witness cuts and account for each shared endpoint error once.
I fixed_lower(const Path &p) {
    constexpr int m = 128;
    vector<Cut> x;
    for (int i = 0; i < 12 * m; ++i) {
        auto w = p.query(i * finest / m, (i + 1) * finest / m);
        x.push_back(p.bands[w.lo].low);
        x.push_back(p.bands[w.hi].high);
    }
    std::sort(x.begin(), x.end(), [](const Cut &a, const Cut &b) { return a.x < b.x; });
    x.insert(x.begin(), Cut(-6 * U));
    x.push_back(p.end);
    int h = int(x.size());
    vector<int> prev(h, -1);
    vector<double> score(h, -1.);
    score[0] = 0;
    for (int i = 1; i < h; ++i) {
        const auto &b = x[i];
        for (int k = i - 1; k >= 0; --k) {
            const auto &a = x[k];
            int w = b.x - a.x;
            if (w > 2 * U)
                break;
            if (w - a.r - b.r < U || score[k] < 0)
                continue;
            double z = b.y - a.y, val = score[k] + z * z / w;
            if (val > score[i]) {
                score[i] = val;
                prev[i] = k;
            }
        }
    }
    if (prev.back() < 0)
        return 0;
    int last = 0;
    I total = 0;
    for (int j = h - 1; j;) {
        int i = prev[j];
        assert(0 <= i && i < j && x[j].x - x[i].x - x[i].r - x[j].r >= U);
        Line line(x[i], x[j]);
        total += line.score - x[j].change(line.slope, last);
        last = line.slope;
        j = i;
    }
    total -= x[0].change(0, last);
    return max<I>(0, total) / (1 << 15); // round from scale 2^41 to 2^26
}

// z is the data minus the linear interpolation of the signal.
// best[k][t] bounds score + V / 2^k at height choice t, in units 2^-26.
struct Corner {
    int z[2], y[2];
    I best[6][2];
    void init(int x, int lo, int hi) {
        assert(-32 * H <= lo && lo <= hi && hi <= 32 * H);
        z[0] = lo;
        z[1] = hi;
        int q = int((__int128)signal * x * x / (I(1) << 44));
        y[0] = lo + q;
        y[1] = hi + q;
        for (auto &a : best)
            a[0] = a[1] = -missed;
    }
};
I fixed_upper(const Path &p, I lower) {
    constexpr int m = 256, step = U / m, n = 12 * m;
    constexpr int err = (3 * H + 8 * m * m - 1) / (8 * m * m);
    vector<Corner> v(n + 1);
    vector<I> bias(2 * m + 1);
    for (int j = m; j <= 2 * m; ++j) {
        I w = I(j) * step, den = 12000LL * (1LL << 25);
        __int128 num = __int128(6859) * w * (w * w - I(U) * U);
        bias[j] = I((num + den - 1) / den);
    }
    v[0].init(-6 * U, 0, 0);
    for (auto &z : v[0].best)
        z[0] = z[1] = 0;
    v[n].init(6 * U, p.end.h - p.end.e, p.end.h + p.end.e);
    auto prev = p.cell(0, m);
    for (int i = 1; i < n; ++i) {
        auto next = p.cell(i, m);
        v[i].init((i - 6 * m) * step, min(prev.h - prev.e, next.h - next.e) - err,
                  max(prev.h + prev.e, next.h + next.e));
        prev = next;
    }
    for (int i = m; i <= n; ++i) {
        int x = (i - 6 * m) * step;
        auto &b = v[i];
        for (int j = max(0, i - 2 * m); j <= i - m; ++j) {
            auto &a = v[j];
            if (a.best[0][0] < 0)
                continue;
            I w = I(i - j) * step, den = w - 2 * step;
            I overlap = max<I>(0, min(U, x + step) - max<I>(-U, x - w - step));
            overlap = min(overlap, den);
            for (int t = 0; t < 2; ++t)
                for (int u = 0; u < 2; ++u) {
                    I dy = abs(b.y[t] - a.y[u]) + 4;
                    I score = (8 * dy * dy + w - 1) / w;
                    I cost = 0;
                    if (overlap) {
                        I dz = abs(b.z[t] - a.z[u]) + err;
                        I full = bias[i - j] + (8 * dz * dz + w - 1) / w;
                        cost = (full * overlap + den - 1) / den;
                    }
                    for (int k = 0; k < 6; ++k) {
                        I val = a.best[k][u] + score + ((cost + (1 << k) - 1) >> k);
                        b.best[k][t] = max(b.best[k][t], val);
                    }
                }
        }
    }
    I value = missed;
    for (int j = 0; j < 6; ++j) {
        auto &q = v.back().best[j];
        I z = (max(q[0], q[1]) - lower) * (1 << j);
        assert(z >= 0 && z < missed);
        value = min(value, z);
    }
    return (value + 511) / 512; // round up from scale 2^26 to U
}

void checks() {
    // Equal thirds on noiseless data win strictly. A deep central
    // excursion instead gives a two-bin win on the same outer span.
    Path p;
    p.bands.resize(12 * finest);
    const int w = 9 * U / 16;
    Cut a(-3 * w), b(-w, U / 32), c(w, U / 32), d(3 * w), l(-w), r(w);
    assert(Verify(Levels(p), a, b, c, d, l, r).valid());
    for (int i = 6 * finest - 1; i <= 6 * finest; ++i)
        p.bands[i].bottom = -2 * H;
    assert(!Verify(Levels(p), a, b, c, d, l, r).valid());
    assert(uppercost(Cut(-U), Cut(U)) == 2 * ((6859LL * 3 * U + 11999) / 12000));
    // Affine noise B(t) = t + 6. The exact global winner consists
    // of twelve unit bins by Jensen. Its score is 12 + 143*T^2 and V=2.
    for (int i = 0; i < 12 * finest; ++i) {
        int t = i * (U / finest) - 6 * U;
        int z = i * (H / finest);
        p.bands[i] = {Cut(t, 0, z), Cut(t + U / finest, 0, z + H / finest), z, z + H / finest};
    }
    p.end = Cut(6 * U, 0, 12 * H);
    p.build();
    I lo = fixed_lower(p), hi = fixed_upper(p, lo);
    I exact = (12000LL + 143LL * 6859) * (1LL << 26);
    assert(1000 * lo <= exact && exact - 1000 * lo < (1LL << 26));
    assert(2 * U <= hi && hi < 3 * U);
}
// Return an upper bound on V in units of 1/U or -1 for an unusable path.
struct Result {
    I value = -1;
    bool local = false;
};
Result bound(const Seed &seed) {
    Path p;
    if (!range(p, seed))
        return {};
    Levels levels(p);
    Proposal path(p);
    I best = missed;
    for (int old : {128, 256, 512, 1024, 2048})
        best = min(best, path.verify(levels, old));
    if (best < missed)
        return {best, true};
    return {fixed_upper(p, fixed_lower(p)), false};
}
} // namespace upper
