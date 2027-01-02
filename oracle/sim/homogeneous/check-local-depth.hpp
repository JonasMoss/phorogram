// Two depths on each half path. See "A second threshold for shallow dips"
// in knot-noise.md. Use the same time steps and height walls as Endpoints.
struct Depth : Endpoints {
    static constexpr int C = Bank::grid;
    int c, B, twice, sub[D][3 * D]{};
    explicit Depth(int x) : Endpoints(x) {
        c = max<Z>(1, root(121 * x / 3000));
        if (c > 1 && 3000 * c * c > 121 * x)
            c--;
        Z y = x + 6859;
        twice = int(root(up(Big(4) * C * C * (x <= 6859 ? x : y * y),
                            x <= 6859 ? 12000 : 4LL * 6859 * 12000)));
        // The allowance B in units 1/12000 must cost at least c/96
        // in height. Round k(v) down and k(v-B/12000) up.
        constexpr Z scale = 10000000, R = D * D;
        auto low = [&](Z y) {
            Z a = y + 6859;
            Z n = y <= 6859 ? y : a * a;
            Z d = y <= 6859 ? 12000 : 4LL * 6859 * 12000;
            return root(up(Big(scale) * scale * n, d)) - 1;
        };
        B = 0;
        while (B < x && C * (low(x) - 1 - low(x - B)) < scale * c)
            B++;
        assert(B > 0 && B < x);
        for (int i = 0; i < D; i++)
            fill(begin(sub[i]), end(sub[i]), absent);
        copy(begin(prefix[0]), end(prefix[0]), begin(sub[0]));
        // Retain panel zero in full for time-one separation. On all
        // other panels cut off widths above H(B/w) and optimise
        // the tangent when the maximiser is at the new allowance.
        for (int i = 1; i < limit; i++) {
            Z b = D - i - 1;
            int end = min(2 * Z(D), root(up(Big(R) * (6859 * b + B * D), 6859 * b))) + i + 1;
            for (int t = D; t < 3 * D; t++) {
                int f = absent;
                if (t >= D + i && t < end) {
                    f = prefix[i][t];
                    for (Z m = 662; m <= 40000; m += (m < 2000 ? 4 : m / 100)) {
                        Z M = m * m;
                        if (4 * M * min(6859, x - B) < 12000000000LL)
                            continue;
                        bool inc = 6859 * M * b * b < 3000000000LL * D * D;
                        Z a = inc ? min(2 * D, t + 1 - i) : max(D, t - i - 1);
                        Big num = Big(M) * B * b * D * R + Big(3000000000LL) * a * a * D * D -
                                  Big(6859) * M * b * b * (a * a - R);
                        Big den = Big(12000000) * m * b * D * R;
                        f = min(f, int(num <= 0 ? num * C / den : up(num * C, den)) - c);
                    }
                    f = max(Bank::bottom, f);
                }
                sub[i][t] = max(sub[i - 1][t], f);
                assert(sub[i][t] <= prefix[i][t]);
            }
        }
    }
    template <int scale> Z scalarDepth(Transitions<scale> &k) const {
        constexpr int r = scale / 2;
        static_assert(scale == 2 || scale == 4 || scale == 6);
        using V = typename Transitions<scale>::Vec;
        auto put = [&](V &v, int t, Kind kind, int bar, bool init = false) {
            if (t > 8 && t % 8 && kind != Band && kind != Cross) {
                v = k.apply(v, t % 8, kind, bar * r);
                t = t / 8 * 8;
            }
            if (t > 0)
                v = k.apply(v, t, kind, bar * r, init, kind == Band ? c * r : 1);
        };

        struct Pair {
            int a, b;
            vector<array<int, 3>> walls;
        };
        vector<Pair> pairs;
        for (int b = -1; b < limit; b++)
            for (int a = -1; a <= b; a++) {
                Pair p{a, b, {}};
                for (int t = 3 * D - 1; t >= D; t--) {
                    int h =
                        max({late[t], a < 0 ? absent : prefix[a][t], b < 0 ? absent : sub[b][t]});
                    if (h == absent && p.walls.empty())
                        continue;
                    if (!p.walls.empty() && p.walls.back()[2] == h)
                        p.walls.back()[1] = t;
                    else
                        p.walls.push_back({t + 1, t, h});
                }
                pairs.push_back(move(p));
            }
        // Adjacent lists of barriers with the same final steps share
        // those backward products. Do not round an extra time at a join.
        sort(pairs.begin(), pairs.end(),
             [](const Pair &x, const Pair &y) { return x.walls < y.walls; });
        V total{};
        vector<V> memo(2 * D + 1);
        memo[0].fill(S);
        vector<array<int, 3>> previous;
        for (const auto &p : pairs) {
            int a = p.a, b = p.b;
            size_t i = 0;
            while (i < min(previous.size(), p.walls.size()) && previous[i] == p.walls[i])
                i++;
            for (; i < p.walls.size(); i++) {
                auto [hi, lo, h] = p.walls[i];
                memo[i + 1] = memo[i];
                put(memo[i + 1], hi - lo, Stay, max(h, Bank::bottom));
            }
            previous = p.walls;
            V v = memo[i];
            // Last dip below -c at a, last dip below zero at b.
            // -1 denotes no dip. The two can coincide.
            put(v, D - b - 1, Stay, 0, b < 0);
            if (a < b) {
                put(v, 1, Band, -c, b == 0);
                put(v, b - a - 1, Stay, -c, a < 0);
            }
            if (a >= 0)
                put(v, 1, Cross, -c, a == 0);
            put(v, a, Free, 0, true);

            add(total, v);
        }
        return convolution(total, r == 1 ? cap : r == 2 ? twice : fine);
    }
    // For an exact band [0,1) tighten the tests in order.
    // 0: far walls rise. a,b are the two last near dips.
    // 1: shallow near wall rises. a is the last deep dip and
    //    b the first shallow far failure.
    // 2: deep near wall rises. a is the first full far failure
    //    and b the last near dip below one.
    struct Mode {
        int type, a, b;
        Row row;
        vector<array<int, 4>> spans;
    };
    vector<Mode> events;
    int required = 0;
    void prepare(Bank &k, int gap) {
        required = gap;
        events.clear();
        for (int type = 0; type <= 2; type++) {
            for (int b = 0; b < min(56, limit + (type == 1)); b++) {
                for (int a = type == 2 ? 0 : -1; a <= b - (type == 1); a++) {
                    bool always = type == 1 && b == limit;
                    auto wall = [&](int x, int y, int t, int h) {
                        int ans = t < H ? late[t] + gap : absent;
                        if (x >= 0 && prefix[x][t] > absent)
                            ans = max(ans, prefix[x][t] + h);
                        if (y >= 0 && sub[y][t] > absent)
                            ans = max(ans, sub[y][t] + h);
                        return ans;
                    };
                    Mode mode{type, a, b, {}, {}};
                    mode.spans.reserve(128);
                    bool diff = always;
                    for (int t = 3 * D - 1; t >= D; t--) {
                        int L = wall(a - (type == 2), b - (type == 1), t, bool(type));
                        int H = always ? L : wall(a, b, t, 1);
                        if (H == absent && mode.spans.empty())
                            continue;
                        assert(L <= H);
                        L = max(L, Bank::bottom);
                        H = max(H, Bank::bottom);
                        diff |= L < H;
                        auto &v = mode.spans;
                        if (!v.empty() && v.back()[2] == L && v.back()[3] == H)
                            v.back()[1] = t;
                        else
                            v.push_back({t + 1, t, L, H});
                    }
                    if (diff)
                        events.push_back(move(mode));
                }
            }
        }
        sort(events.begin(), events.end(),
             [](const auto &a, const auto &b) { return a.spans < b.spans; });
        struct Pair {
            Row u, v;
            bool maybe;
        };
        vector<Pair> memo(2 * D + 1);
        memo[0].u.fill(S);
        vector<array<int, 4>> prev;

        for (auto &e : events) {
            auto &r = e.spans;

            int i = 0;
            while (i < int(min(r.size(), prev.size())) && r[i] == prev[i])
                i++;
            for (; i < int(r.size()); i++) {

                auto [hi, lo, x, y] = r[i];
                auto &left = memo[i + 1];
                auto &right = memo[i];
                int t = hi - lo;
                left.u = k.apply(right.u, t, Stay, x);
                left.maybe = right.maybe || x < y;
                if (right.maybe)
                    left.v = k.apply(right.v, t, Stay, y);
                else
                    left.v = {};
                if (x < y) {
                    int w = y - x;
                    if (w > 8)
                        w = 1 << (31 - __builtin_clz(w));
                    add(left.v, k.apply(right.u, t, Band, y - w, false, w));
                }
            }
            auto &m = memo[r.size()];
            e.row = e.type == 1 && e.b == limit ? m.u : m.v;
            prev = r;
        }
    }
    Row applyNear(Bank &k, Row v, int type, int a, int b, int stop) {
        int t = stop - b;
        if (type != 2) {
            if (type == 1)
                v = k.apply(v, t, Band, 0, b == 0);
            else {
                if (t > 1)
                    v = k.apply(v, t - 1, Stay, 0);
                if (b > a)
                    v = k.apply(v, 1, Band, -c, b == 0, c);
            }
            if (b > a + 1)
                v = k.apply(v, b - a - 1, Stay, -c, a < 0);
            if (a >= 0)
                v = k.apply(v, 1, Cross, -c, a == 0);
        } else {
            if (t > 1)
                v = k.apply(v, t - 1, Stay, 1);
            // The minimum in [-c,1-c) is on panel b, or occurs
            // before it and panel b has minimum in [1-c,1).
            Row w = k.apply(v, 1, Band, -c, b == 0);
            if (b > a) {
                w = k.apply(w, b - a, Stay, -c, a == 0);
                v = k.apply(v, 1, Band, 1 - c, false, c);
                add(w, k.apply(v, b - a, Band, -c, a == 0));
            }
            v = w;
        }
        if (a > 0)
            v = k.apply(v, a, Free, 0, true);
        return v;
    }
    // On the first four rows insert one more split between each pair
    // of adjacent splits. The lower events are nested, and the
    // complementary splits occur in the reverse order.
    Z early(Bank &k, int lo, int hi, bool intermediate) {
        assert(hi <= required && lo >= 2 && lo <= hi);
        constexpr int step = 8, m = D / step;
        int stride = intermediate ? 2 : 1;
        int last = 1 + stride * (m - 2);
        vector<Row> v(last + 1);
        for (const auto &event : events) {
            int type = event.type, a = event.a, b = event.b;
            if (*max_element(event.row.begin(), event.row.end()) == 0)
                continue;
            // Both witnesses must be before the high suffix.
            for (int i = b / step + 1; i < m; i++) {
                int stop = i * step, index = 1 + stride * (i - 1);
                auto x = k.apply(event.row, D - stop, Stay, hi);
                add(v[index], applyNear(k, x, type, a, b, stop));
                if (intermediate && b < stop - step) {
                    auto y = k.apply(x, step, Stay, (hi + 1) / 2);
                    add(v[index - 1], applyNear(k, y, type, a, b, stop - step));
                }
            }
        }
        for (int i = 1; i <= last; i++)
            for (int t = 0; t < Bank::count_h; t++)
                v[i][t] = max(v[i][t], v[i - 1][t]);
        Big r = 0;
        for (int i = 1; i <= last; i++) {
            Row u = v[i];
            for (int t = 0; t < Bank::count_h; t++)
                u[t] -= v[i - 1][t];
            r += joins(u, v[last + 1 - i], lo, hi);
        }
        return Z(2 * r / S);
    }
};

void check_depth_locations(int j, Bank &k) {
    Depth d(3000 * j);
    int lo = 1 + d.cap - (j <= 6 ? (d.fine - 2) / 3 : (d.twice - 1) / 2);
    assert(lo == 2);
    Z sum = 0;
    for (int hi : {7, 16, 27, 43, 64}) {
        // Reuse the stronger late requirement at 27 for the first
        // three groups on the less expensive rows.
        bool refine = j <= 4;
        if (refine || lo == 2 || hi > 27)
            d.prepare(k, refine ? hi : max(hi, 27));
        Z early = d.early(k, lo, hi, refine);
        Z late = j <= 3 ? d.addLate(k, lo, hi, far_sum(j, hi), 12, d.sub, d.c) : 0;
        sum += early + late;
        cout << "depth gap " << j << " " << lo << " " << hi << " " << early << " " << late
             << " " << sum << endl;
        lo = hi + 1;
    }
    cout << "depth-locations " << j << " in billionths " << sum << endl;
}

// Enumerate a four-panel model with a high late test. The full and
// shallow far minima decrease from 1 to 0 to -1, possibly skipping
// values. Compare both witness counts with the panel formula directly.
void check_depth_witnesses() {
    constexpr int n = 4;
    for (int c = 1; c <= 3; c++) {
        int m = c + 4, paths = m * m * m * m;
        for (int p = 0; p <= n; p++)
            for (int q = p; q <= n; q++)
                for (int r = p; r <= n; r++)
                    for (int s = max(q, r); s <= n; s++) {
                        auto full = [&](int i) { return i < p ? 1 : i < q ? 0 : -1; };
                        auto shallow = [&](int i) { return i < r ? 1 : i < s ? 0 : -1; };
                        for (int code = 0; code < paths; code++) {
                            int near[n], work = code, a = -1, b = -1, last = -1, val = 2;
                            for (int i = 0; i < n; i++) {
                                int h = near[i] = work % m - c - 1;
                                work /= m;
                                val = min({val, max(h, shallow(i)), max(h + c, full(i))});
                                if (h < -c)
                                    a = i;
                                if (h < 0)
                                    b = i;
                                if (h < 1)
                                    last = i;
                            }
                            bool scalar = a < q && b < s;
                            assert(scalar == (val >= 0));
                            bool far = scalar && (a >= p || b >= r);
                            bool light = a < p && b < r && last >= r;
                            bool deep = last >= p && last < r &&
                                        *min_element(near + p, near + last + 1) == -c;
                            assert(int(far) + int(light) + int(deep) == int(val == 0));
                            // A late split with target one, groups of two
                            // panels and a late minimum of zero or one.
                            for (int cut = 1; cut <= n; cut++) {
                                int high = 2;
                                for (int i = 0; i < cut; i++)
                                    high = min({high, max(near[i], shallow(i)),
                                                max(near[i] + c, full(i))});
                                // a is the last deep dip. On the second
                                // branch the first group can be shortened.
                                int start = cut, z = 0;
                                if (a >= cut) {
                                    start = z = min(n, 2 * (a / 2 + 1));
                                } else {
                                    for (int i = 0; i < cut; i++)
                                        if (near[i] < 1)
                                            z = min(cut, 2 * (i / 2 + 1));
                                }
                                if (z > p)
                                    continue;
                                int low = 2;
                                bool extra = false;
                                for (int i = start; i < n; i++) {
                                    assert(near[i] >= -c);
                                    low = min(low, max(near[i], shallow(i)));
                                    // The shallow test can miss a minimum
                                    // of zero attained by the other term.
                                    extra |= near[i] == -c && full(i) <= 0;
                                }
                                assert(high >= 1);
                                for (int late = 0; late <= 1; late++) {
                                    int witness = min(low, late);
                                    assert(min(val, late) == min(witness, extra ? 0 : 2));
                                }
                            }
                        }
                    }
    }
}
