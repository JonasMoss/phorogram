// Last-dip lower sums in knot-noise.md, "Charging the neighbour on
// each side" and "Where the two cheapest endpoints can lie".
using Bank = Transitions<2>;
using Row = Bank::Vec;
struct Endpoints {
    static constexpr int D = clock_rate, rate = clock_rate, unit = Bank::grid;
    static_assert(rate == 64 && unit == 96);
    static constexpr int absent = Bank::bottom - 1;
    // Before limit each panel has a far option. Beyond it only
    // direct survival remains. cap and fine use heights 1/96 and 1/288.
    int limit = D - 1, H, cap, fine;
    int prefix[D][3 * rate]{}, late[3 * rate]{};
    explicit Endpoints(int x) {
        static_assert(4 * 6859 * 662LL * 662 >= 12000000000LL);
        assert(x >= 1 && x <= 60000);
        constexpr Z R = rate * rate, scale = 10000000;
        Z v = x + 6859;
        Z num = x <= 6859 ? x : v * v, den = x <= 6859 ? 12000 : 4LL * 6859 * 12000;
        cap = int(root(up(Big(unit) * unit * num, den)));
        fine = int(root(up(Big(9) * unit * unit * num, den)));
        Z lower = root(up(Big(scale) * scale * num, den)) - 1;
        auto height = [&](Big a, Big b) {
            a = unit * (a * scale - b * lower);
            b *= scale;
            return max(Bank::bottom, int(a <= 0 ? a / b : up(a, b)));
        };
        auto horizon = [&](Z b) {
            return int(min<Z>(2 * rate, root(up(Big(R) * (6859 * b + x * D), 6859 * b))));
        };
        // The late test stops at the largest possible central width.
        H = horizon(D);
        for (int t = rate; t < 3 * rate; t++)
            late[t] = t < H ? 0 : absent;
        for (int i = 0; i < D; i++)
            fill(begin(prefix[i]), end(prefix[i]), absent);
        // prefix[i][t] is the largest far barrier from panels 0 to i.
        // Use the tangent with slope m/1000, substituting the worst
        // width in each time cell. All bounds are rounded upwards.
        for (int i = 0; i < D - 1; i++) {
            Z b = D - i - 1;
            int end = horizon(b) + (i + 1);
            fill(prefix[i] + rate + i, prefix[i] + end, Bank::top + 1);
            for (Z m = 662; m <= 40000; m += (m < 2000 ? 4 : m / 100)) {
                Z p = m * m * x + 3000000000LL;
                Z c = 6859 * m * m;
                if (i == 0)
                    for (Z t = rate; t < H; t++) {
                        Big num = Big(p) * R - Big(c - 3000000000LL) * (t * t - R);
                        late[t] = min(late[t], height(num, 12000000 * m * R));
                    }
                bool inc = c * b * b < 3000000000LL * D * D;
                for (int t = rate + i; t < end; t++) {
                    Z a = inc ? min(2 * rate, t + 1 - i) : max(rate, t - (i + 1));
                    Big num = Big(p) * b * D * R + Big(3000000000LL) * a * a * D * D -
                              Big(c) * b * b * (a * a - R);
                    prefix[i][t] = min(prefix[i][t], height(num, Big(12000000) * m * b * D * R));
                }
            }
            for (int t = rate; t < 3 * rate; t++) {
                if (i)
                    prefix[i][t] = max(prefix[i][t], prefix[i - 1][t]);
                if (prefix[i][t] >= Bank::top)
                    limit = min(limit, i);
            }
        }
    }
    template <int scale> Z scalar(Transitions<scale> &b) const {
        static_assert(scale == 2 || scale == 6);
        using Vector = typename Transitions<scale>::Vec;
        Vector total{};
        // i is the last near dip, or -1 for no dip. Every earlier
        // mark is covered by the prefix, so its status is immaterial.
        for (int i = -1; i < limit; i++) {
            Vector v;
            v.fill(S);
            int hi = 3 * rate;
            auto wall = [&](int t) { return max(late[t], i < 0 ? absent : prefix[i][t]); };
            while (hi > rate && wall(hi - 1) == absent)
                hi--;
            while (hi > rate) {
                int lo = hi - 1, h = wall(lo);
                while (lo > rate && wall(lo - 1) == h)
                    lo--;
                v = b.apply(v, hi - lo, Stay, max(h, Bank::bottom) * (scale / 2));
                hi = lo;
            }
            // Split long intervals to keep only a few matrix sizes.
            int tail = rate - (i + 1);
            if (tail > 8 && tail % 8)
                v = b.apply(v, tail % 8, Stay, 0);
            v = b.apply(v, tail <= 8 ? tail : tail / 8 * 8, Stay, 0, i < 0);
            if (i >= 0)
                v = b.apply(v, 1, Cross, 0, i == 0);
            if (i > 0) {
                if (i > 8 && i % 8)
                    v = b.apply(v, i % 8, Free, 0);
                v = b.apply(v, i <= 8 ? i : i / 8 * 8, Free, 0, true);
            }
            add(total, v);
        }
        return convolution(total, scale == 2 ? cap : fine);
    }
    Big rdot(const Row &x, const Row &y, int c) {
        Big result = 0;
        for (int a = Bank::bottom; a < Bank::top; a++)
            if (c - a >= Bank::bottom && c - a < Bank::top)
                result += Big(x[a - Bank::bottom]) * y[c - a - Bank::bottom];
        return result;
    }

    // From time one, stay above the low wall while failing the
    // higher one somewhere. If the first failure is forced at the
    // panel limit, only the low wall matters.
    // type 0 means the last near dip is i (a-1 if none), with
    // failure at the higher far or late wall. For type 1, i is
    // the first far failure at height one. Only panels in the
    // remaining range starting at a need the low threshold.
    // With a shallow suffix use the full barriers before the split
    // and the weaker barriers on the remaining near panels.
    using Walls = const int (*)[3 * D];
    Row far(Bank &k, int z, int b, int type, int i, bool early, int a = -1,
            Walls shallow = nullptr) {
        auto get = [&](Walls prefix, int t, int i, int v) {
            return i < 0 || prefix[i][t] == absent ? absent : prefix[i][t] + v;
        };
        Walls suffix = shallow ? shallow : prefix;
        bool always = type && i >= limit;
        auto bounds = [&](int t) {
            int low = max({get(prefix, t, z - 1, b), get(suffix, t, i - type < a ? -1 : i - type, type),
                           t < H ? late[t] + (early ? b : type) : absent});
            int high = always ? low
                              : max({get(prefix, t, z - 1, b), get(suffix, t, i < a ? -1 : i, 1),
                                     t < H ? late[t] + (early ? b : 1) : absent});
            return make_pair(low, high);
        };
        Row v{}, u;
        u.fill(S);
        int hi = 3 * rate;
        while (hi > rate && bounds(hi - 1).second == absent)
            hi--;
        bool found = false;
        while (hi > rate) {
            int lo = hi - 1;
            auto walls = bounds(lo);
            while (lo > rate && bounds(lo - 1) == walls)
                lo--;
            auto [x, y] = walls;
            assert(x <= y);
            x = max(x, Bank::bottom);
            y = max(y, Bank::bottom);
            int t = hi - lo;
            if (!always) {
                if (found)
                    v = k.apply(v, t, Stay, y);
                if (x < y) {
                    // discard some of the extra band to reuse kernels
                    int w = y - x;
                    if (w > 8)
                        w = 1 << (31 - __builtin_clz(w));
                    add(v, k.apply(u, t, Band, y - w, false, w));
                    found = true;
                }
            }
            u = k.apply(u, t, Stay, x);
            hi = lo;
        }
        if (always)
            v = u;
        return v;
    }
    Big joins(const Row &x, const Row &y, int lo, int hi) {
        Big v = 0;
        for (int i = lo; i <= hi; i++)
            v += rdot(x, y, i - cap);
        return v;
    }
    // A last near dip at i (type 0) or first far failure at i (type 1).
    // On [0,c), also require a dip below d on [x,c).
    Row first(Bank &k, Row v, int type, int i, int c, int x, int d) {
        if (type) {
            if (x <= i)
                v = k.apply(v, c - i, Band, 0, i == 0);
            else {
                Row w = k.apply(v, c - x, Band, 0);
                w = k.apply(w, x - i, Stay, 0, i == 0);
                if (d > 1) {
                    v = k.apply(v, c - x, Band, 1, false, d - 1);
                    add(w, k.apply(v, x - i, Band, 0, i == 0));
                }
                v = w;
            }
        } else {
            assert(i >= 0);
            if (x <= i) {
                if (c > i + 1)
                    v = k.apply(v, c - i - 1, Stay, 0);
            } else {
                v = k.apply(v, c - x, Band, 0, false, d);
                if (x > i + 1)
                    v = k.apply(v, x - i - 1, Stay, 0);
            }
            v = k.apply(v, 1, Cross, 0, i == 0);
        }
        if (i > 0)
            v = k.apply(v, i, Free, 0, true);
        return v;
    }
    // On X prescribe all last-dip groups exactly. On Y only require
    // the complementary upper bounds. Keep the same far rows on
    // every staircase, since the late threshold is always b.
    Z stair(Bank &k, int lo, int b, int m, int step) {
        assert(m >= 1 && b >= m);
        vector<int> r(m + 1), q(m + 1);
        for (int j = 1; j <= m; j++)
            q[j] = (j * b + m - 1) / m;
        assert(step > 0 && D % step == 0);
        vector<Row> saved[2];
        for (int type = 0; type < 2; type++)
            for (int i = 0; i < limit + type; i++)
                saved[type].push_back(far(k, 0, b, type, i, true));
        auto mass = [&](bool exact) {
            Row out{};
            int c = r[1];
            for (int type = 0; type < 2; type++) {
                for (int i = 0; i < min(limit + type, c); i++) {
                    Row v = saved[type][i];
                    int u = D;
                    for (int j = m; j >= 1; j--) {
                        int z = r[j];
                        if (u > z) {
                            int t = u - z;
                            if (exact && j < m) {
                                v = k.apply(v, step, Band, q[j], false, q[j + 1] - q[j]);
                                t -= step;
                            }
                            if (t)
                                v = k.apply(v, t, Stay, q[j]);
                        }
                        u = z;
                    }
                    add(out, first(k, v, type, i, c, exact ? c - step : 0, q[1]));
                }
            }
            return out;
        };
        Big total = 0;
        auto flip = [&]() {
            reverse(r.begin() + 1, r.begin() + m + 1);
            for (int j = 1; j <= m; j++)
                r[j] = D - r[j];
        };
        auto next = [&](auto &self, int j) -> void {
            if (j <= m) {
                for (r[j] = max(step, r[j - 1]); r[j] < D; r[j] += step)
                    self(self, j + 1);
            } else {
                auto v = mass(true);
                flip();
                auto w = mass(false);
                flip();
                total += joins(v, w, lo, b);
            }
        };
        next(next, 1);
        return Z(2 * total / S);
    }

    // Late low panels. Group the last near dip below b before a,
    // including the case z=0 of no dip. Require the far prefix up
    // to the end of that group at b. Share equal far calculations.
    // Before a, the full far prefix at b covers through panel z-1.
    // From a on, either use the original thresholds, or require
    // every near minimum at least -depth and use the shallow prefix.
    map<array<int, 4>, Row> memo;
    Row remaining(Bank &k, int a, int z, int b, Walls shallow, int depth) {
        Row temp{};
        for (int type = 0; type <= 1; type++) {
            int stop = type ? min(D, max(a, limit) + 1) : max(a, limit);
            for (int i = a - 1 + type; i < stop; i++) {
                auto key = array<int, 4>{z, type, i, i - type < a};
                auto [it, fresh] = memo.try_emplace(key);
                if (fresh)
                    it->second = far(k, z, b, type, i, false, a, shallow);
                Row v = it->second;
                if (type) {
                    v = k.apply(v, D - i, Band, 0);
                } else {
                    if (D - i - 1 > 0)
                        v = k.apply(v, D - i - 1, Stay, 0);
                    if (i >= a)
                        v = shallow ? k.apply(v, 1, Band, -depth, false, depth)
                                    : k.apply(v, 1, Cross, 0);
                }
                if (i > a)
                    v = shallow ? k.apply(v, i - a, Stay, -depth)
                                : k.apply(v, i - a, Free, 0);
                add(temp, v);
            }
        }
        return temp;
    }
    // Reuse the suffix after z for every split at or before
    // the last deep dip in its group.
    map<int, Row> after;
    Row latePart(Bank &k, int a, int b, int stride, Walls shallow, int depth) {
        Row out{};
        int prev = 0;
        for (int z = 0; z <= min(a, limit);) {
            Row temp = remaining(k, a, z, b, shallow, depth);
            if (a > z)
                temp = k.apply(temp, a - z, Stay, b, z == 0);
            if (z > prev)
                temp = k.apply(temp, z - prev, Cross, b, prev == 0);
            if (prev)
                temp = k.apply(temp, prev, Free, 0, true);
            add(out, temp);
            prev = z;
            if (z >= min(a, limit))
                break;
            z = min({a, limit, z + stride});
        }
        if (shallow && a < limit) {
            // At least one deep dip at or after the split. Use the
            // last such group and pay for all earlier panels at b.
            int left = a;
            while (left < limit) {
                int z = min(limit, stride * (1 + left / stride));
                auto [it, fresh] = after.try_emplace(z);
                if (fresh)
                    it->second = remaining(k, z, z, b, shallow, depth);
                Row v = k.apply(it->second, z - left, Cross, -depth);
                add(out, k.apply(v, left, Free, 0, true));
                left = z;
            }
        }
        return out;
    }
    Z addLate(Bank &k, int lo, int b, int sum, int stride, Walls shallow = nullptr, int depth = 0) {
        assert(shallow ? depth > 0 : depth == 0);
        memo.clear();
        after.clear();
        if (sum > D * 2)
            return 0;
        vector<int> a = {D, (sum + 1) / 2, sum / 2, sum - D};
        for (int i = 8; i <= (2 * D - sum) / 2; i += 8) {
            a.push_back(D - i);
            a.push_back(sum + i - D);
        }
        sort(a.rbegin(), a.rend());
        a.erase(unique(a.begin(), a.end()), a.end());
        int n = a.size();
        vector<Row> w(n + 1);
        for (int i = 1; i <= n; i++) {
            assert(a[i - 1] + a[n - i] == sum);
            w[i] = latePart(k, a[i - 1], b, stride, shallow, depth);
            for (int t = 0; t < Bank::count_h; t++)
                w[i][t] = max(w[i][t], w[i - 1][t]);
        }
        Big z = 0;
        for (int i = 1; i <= n; i++) {
            Row v = w[i];
            for (int t = 0; t < Bank::count_h; t++)
                v[t] -= w[i - 1][t];
            z += joins(v, w[n + 1 - i], lo, b);
        }
        return Z(2 * z / S);
    }
};
// First excluded sum of panel indices by the width charge or G(u).
// At u=r/64, z0=min(v,A*u^3). Use units 1/(12000*64^3) for loss.
int far_sum(int j, int gap) {
    for (Z r = 65; r <= 128; ++r) {
        constexpr Z D = 64, U = D * D * D, A = 6859 * U;
        Z h = r * (r * r - D * D), v = 3000 * j * U;
        if (6859 * h > v)
            return int(r);
        Z z = min(v, 6859 * r * r * r);
        // Round k(z0) down and sqrt(u*z0 - A*u^2*(u^2-1)) up.
        constexpr Z scale = 1000000;
        constexpr Big f = Big(scale) * scale, q = 12000 * U;
        Big k2 = z <= A ? z * f / q : f * (z + A) * (z + A) / (Big(4) * A * q);
        Z upper = root(up(f * r * (z - 6859 * h), D * q));
        if (Bank::grid * (root(k2) - 1 - upper) >= gap * scale)
            return int(r);
    }
    return 129;
}

void check_locations(int j) {
    assert(1 <= j && j <= 9);
    static Bank bank;
    Endpoints d(3000 * j);
    // Remainders mod 3 are at most two on each half.
    int lo = 1 + d.cap - (d.fine - 2) / 3;
    assert(lo == 2 || lo == 3);
    Z total = 0;
    for (int hi : {5, 10, 17, 27, 42, 64}) {
        Z a = d.stair(bank, lo, hi, 3, 8);
        Z b = d.addLate(bank, lo, hi, far_sum(j, hi), 12);
        total += a + b;
        cout << "level " << j << " gap " << lo << " " << hi << " " << a << " " << b << " "
             << total << endl;
        lo = hi + 1;
    }
    cout << "locations " << j << " in billionths " << total << endl;
}

// Enumerate a small model using integer minima, including equalities.
// Compare the definition with the sum of all the disjoint witnesses.
void check_witnesses() {
    constexpr int n = 5;
    for (int code = 0; code < 243; code++) {
        int x = code;
        int near[n], far[n];
        for (int &i : near) {
            i = x % 3 - 1;
            x /= 3;
        }
        for (int p = 0; p <= n; p++)
            for (int q = p; q <= n; q++) {
                for (int i = 0; i < n; i++)
                    far[i] = i < p ? 1 : i < q ? 0 : -1;
                for (int a = 0; a <= n; a++)
                    for (int late = -1; late <= 1; late++) {
                        int threshold = late, seen = 0;
                        for (int i = a; i < n; i++)
                            threshold = min(threshold, max(near[i], far[i]));
                        for (int i = a - 1; i < n; i++) {
                            int wall = i < a ? late : min(late, far[i]);
                            bool no_later_dip =
                                all_of(near + i + 1, near + n, [](int z) { return z >= 0; });
                            seen += wall == 0 && (i < a || near[i] < 0) && no_later_dip;
                        }
                        for (int f = a; f < n; f++) {
                            seen += late >= 1 && (f == a || far[f - 1] >= 1) && far[f] < 1 &&
                                    *min_element(near + f, near + n) == 0;
                        }
                        assert(seen == int(threshold == 0));
                    }
            }
    }
}

// Compare the rounded kernels, including wide bands and a free
// first step, with the corresponding midpoint reflection densities.
void check_weights() {
    check_witnesses();
    Bank bank;
    constexpr int n = Bank::count_h;
    for (int t : {1, 8, 47}) {
        long double var = (long double)t / clock_rate;
        auto phi = [=](long double z) {
            return exp(-z * z / (2 * var)) / (Bank::grid * sqrt(2 * acos(-1.L) * var));
        };
        for (bool init : {false, true}) {
            auto &stay = bank.kernel(t, Stay, 0, init);
            auto &free_step = bank.kernel(t, Free, 0, init);
            for (int width : {1, 7, 64, 256}) {
                auto &band = bank.kernel(t, Band, 0, init, width);
                for (int i = 0; i < n; i += 5)
                    for (int j = 0; j < n; j += 7) {
                        long double x = (i + (init ? 0.L : .5L)) / Bank::grid;
                        long double y = (j + .5L) / Bank::grid;
                        long double w = (long double)width / Bank::grid;
                        int off = i * n + j;
                        auto f = phi(x - y), s = f - phi(x + y);
                        auto d = min(x, y) <= w ? s : phi(x + y - 2 * w) - phi(x + y);
                        assert(stay.w[off] <= S * s + 1e-6L);
                        assert(free_step.w[off] <= S * f + 1e-6L);
                        assert(band.w[off] <= S * d + 1e-6L);
                    }
            }
        }
    }
}
