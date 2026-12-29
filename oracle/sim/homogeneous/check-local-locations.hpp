// A common lower measure needs a band boundary only at a threshold used
// by one of the two events. Sum the band weights BEFORE evaluating paths.
struct Weights {
    Kernels bank;
    const Matrix &operator()(int t, Kind k, bool init = false, int band = 1, int bar = 0) {
        return bank.kernel(t, k, bar, init, band);
    }
};
struct Step {
    static constexpr int n = count_h;
    // Lower survival matrices for the thresholds in this step.
    map<int, Matrix> stay, dip;
    Matrix &extend(map<int, Matrix> &tab, int h, const Matrix &m, int shift, const Matrix *add) {
        auto &out = tab.try_emplace(h, n).first->second;
        for (int i = 0; i < n; i++) {
            Z s = 0;
            for (int j = 0; j < n; j++) {
                uint32_t w = add ? add->w[i * n + j] : 0;
                if (i >= shift && j >= shift)
                    w += m.w[(i - shift) * n + j - shift];
                if (w) {
                    out.first[i] = min(out.first[i], j);
                    out.last[i] = j + 1;
                }
                s += w;
                out.w[i * n + j] = w;
            }
            assert(s <= S);
        }
        return out;
    }
    void build(Weights &b, vector<int> cuts, int t, bool near, bool init = false) {
        sort(cuts.begin(), cuts.end(), greater<int>());
        cuts.erase(unique(cuts.begin(), cuts.end()), cuts.end());
        const Matrix *p = nullptr;
        int prior = 0;
        assert(cuts.front() < top && cuts.back() >= bottom);
        for (int h : cuts) {
            auto &m = p ? b(t, Band, init, prior - h) : b(t, Stay, init);
            p = &extend(stay, h, m, h - bottom, p);
            prior = h;
        }
        if (near) {
            p = nullptr;
            for (auto i = cuts.rbegin(); i != cuts.rend(); ++i) {
                int h = *i;
                auto &m = p ? b(t, Band, init, h - prior) : b(t, Cross, init, 1, h);
                p = &extend(dip, h, m, p ? prior - bottom : 0, p);
                prior = h;
            }
        }
    }
    Vec apply(const Vec &p, int h, bool crossing = false) const {
        auto &m = (crossing ? dip : stay).at(h);
        Vec out{};
        int l = 0, r = n;
        while (l < r && !p[l])
            ++l;
        if (l == r)
            return out;
        while (!p[r - 1])
            --r;
        for (int i = 0; i < n; i++) {
            uint64_t v = 0;
            const auto *row = m.w.data() + i * n;
            int stop = min(r, m.last[i]);
            for (int j = max(l, m.first[i]); j < stop; j++)
                v += uint64_t(row[j]) * p[j];
            out[i] = uint32_t(v / S);
        }
        return out;
    }
};

// Check both partitions of each transition into dip and survival.
// Compare the matrices to reflection densities at the midpoint.
void check_weights() {
    Weights b;
    for (int t : {1, 4, 11})
        for (bool init : {false, true}) {
            Step step;
            vector<int> barriers = {-17, 0, 1, 12, 37};
            step.build(b, barriers, t, true, init);
            long double var = (long double)t / clock_rate;
            auto gaussian = [=](long double z) {
                return exp(-z * z / (2 * var)) / (grid * sqrt(2 * acos(-1.L) * var));
            };
            for (int i = 0; i < count_h; i += 3)
                for (int j = 0; j < count_h; j += 5) {
                    int k = i * count_h + j;
                    Z total = -1;
                    for (int h : barriers) {
                        auto a = step.stay.at(h).w[k], d = step.dip.at(h).w[k];
                        if (total < 0)
                            total = a + d;
                        assert(total == a + d);
                        long double x = (i + bottom - h + (init ? 0.L : .5L)) / grid;
                        long double y = (j + bottom - h + .5L) / grid;
                        auto free = gaussian(x - y);
                        auto dip = x > 0 && y > 0 ? gaussian(x + y) : free;
                        assert(a <= S * (free - dip) + 1e-6L && d <= S * dip + 1e-6L);
                    }
                }
        }
}

struct Locations {
    Dual d;
    Weights &b;
    vector<int> ticks;
    int f[used][3 * clock_rate]{};
    Locations(int j, Weights &b) : d(3000 * j), b(b) {
        // A marked panel enforces the maximum through its index
        // from its own start, even for earlier unmarked panels.
        for (int t = clock_rate; t < 3 * clock_rate; t++) {
            int u = bottom - 1;
            for (int i = 0; i < used; i++) {
                if (t < d.end[i] && t >= clock_rate + i * ds)
                    u = max(u, d.f[i][t]);
                f[i][t] = u;
            }
            if (t == clock_rate || t == d.H || t == clock_rate + used * ds ||
                (t < d.H && d.late[t] != d.late[t - 1]) ||
                (t < clock_rate + used * ds && t % ds == 0))
                ticks.push_back(t);
            else
                for (int i = 0; i < used; i++)
                    if (f[i][t] != f[i][t - 1]) {
                        ticks.push_back(t);
                        break;
                    }
        }
        assert(ticks.back() == d.end[used - 1]);
    }

    static constexpr int nm = 1 << used;
    // Relative threshold lo before the split, hi from the split on.
    // Include panel 16 (s>=1). Only the cheap group varies by a unit.
    Vec mass(int split, int lo, int hi, int at_one, bool early) {
        auto threshold = [=](int i) { return i < split ? lo : hi; };
        auto cut = [=](int i, int z) { return (i < split) == early ? z : threshold(i); };
        vector<Vec> v(1);
        v[0].fill(S);
        vector<int> ids(nm), walls(nm), idx(nm);
        for (int k = int(ticks.size()) - 2; k >= 0; k--) {
            int t = ticks[k], duration = ticks[k + 1] - t;
            // Equal (continuation, barrier) means the same mass vector.
            // Use an integer identifier for each distinct pair.
            map<pair<int, int>, int> seen;
            vector<Vec> next;
            walls[0] = t < d.H ? max(bottom, d.late[t]) + threshold(16) : bottom;
            int active = (1 << min(used, (t - clock_rate) / ds + 1)) - 1;
            // Same partition into bands at BOTH relative thresholds.
            vector<int> cuts{bottom};
            for (int z : {0, 1}) {
                if (t < d.H)
                    cuts.push_back(max(bottom, d.late[t]) + cut(16, z));
                for (int i = 0; i < used; ++i)
                    if (t >= clock_rate + i * ds && f[i][t] >= bottom)
                        cuts.push_back(f[i][t] + cut(i, z));
            }
            Step step;
            step.build(b, cuts, duration, false);
            for (int m = 0; m < nm; m++) {
                if (m && m <= active) {
                    int i = __builtin_ctz(m);
                    int h = f[i][t];
                    walls[m] = max(walls[m & (m - 1)], h < bottom ? bottom : h + threshold(i));
                }
                int h = walls[m & active];
                auto key = make_pair(ids[m], h);
                auto [it, fresh] = seen.try_emplace(key, next.size());
                if (fresh)
                    next.push_back(step.apply(v[ids[m]], h));
                idx[m] = it->second;
            }
            v.swap(next);
            ids.swap(idx);
        }
        // Join to the earlier panels. Cells at time one must also
        // keep the two orientations and the score additions disjoint.
        for (auto &row : v)
            for (int i = bottom; i < at_one; i++)
                row[i - bottom] = 0;
        for (int i = divs - 1; i >= 0; --i) {
            Step step;
            step.build(b, {cut(i, 0), cut(i, 1)}, ds, i < used, i == 0);
            if (i >= used) {
                for (auto &row : v)
                    row = step.apply(row, threshold(i));
                continue;
            }
            vector<Vec> next;
            map<pair<int, int>, int> seen;
            for (int mask = 0; mask < 1 << i; mask++) {
                int ia = ids[mask], ib = ids[mask + (1 << i)];
                auto [it, fresh] = seen.try_emplace({ia, ib}, next.size());
                if (fresh) {
                    next.push_back(step.apply(v[ia], threshold(i)));
                    add(next.back(), step.apply(v[ib], threshold(i), true));
                }
                ids[mask] = it->second;
            }
            v.swap(next);
        }
        return v[ids[0]];
    }
    Vec band(bool early, int split, int gap, int at_one) {
        auto compute = [&](int h) {
            return early ? mass(split, h, gap, at_one, early) : mass(split, gap, h, at_one, early);
        };
        auto low = compute(0), high = compute(1);
        // Fixed matrix weights define a common submeasure. Bound
        // rounding in the subtracted probability by one unit per
        // matrix multiplication along the deepest branch.
        Z err = ticks.size() + 2 * divs;
        for (int i = 0; i < count_h; i++)
            low[i] = max(Z(0), Z(low[i]) - high[i] - err);
        return low;
    }
};

// First excluded sum of panel indices by the width charge or G(u).
// At u=r/16, z0=min(v,A*u^3). Use units 1/(12000*16^3) for loss.
int far_sum(int j, int gap) {
    for (Z r = 17; r <= 32; ++r) {
        constexpr Z D = 16, U = D * D * D, A = 6859 * U;
        Z h = r * (r * r - D * D), v = 3000 * j * U;
        if (6859 * h > v)
            return int(r);
        Z z = min(v, 6859 * r * r * r);
        // Round k(z0) down and sqrt(u*z0 - A*u^2*(u^2-1)) up.
        constexpr Z scale = 1000000;
        constexpr Big f = Big(scale) * scale, q = 12000 * U;
        Big k2 = z <= A ? z * f / q : f * (z + A) * (z + A) / (4 * A * q);
        Z upper = root(up(f * r * (z - 6859 * h), D * q));
        if (grid * (root(k2) - 1 - upper) >= gap * scale)
            return int(r);
    }
    return 33;
}

Z extra(Locations &loc, int j, int start, int end, bool early) {
    int sum = early ? 16 : far_sum(j, end);
    if (sum > 32)
        return 0;
    int need = max(0, int(root(576 * j)) + end - loc.d.k);
    int gate = early ? 0 : (need + 1) / 2;
    vector<int> a;
    if (early)
        a = {2, 5, 8, 11, 14};
    else {
        // Include complementary splits, going from the strongest
        // restriction on the minimum to the weakest.
        for (int i : {16, 13, (sum + 1) / 2}) {
            a.push_back(i);
            a.push_back(sum - i);
        }
        sort(a.rbegin(), a.rend());
        a.erase(unique(a.begin(), a.end()), a.end());
    }
    int n = int(a.size());
    vector<Vec> tables(n + 1);
    for (int i = 1; i <= n; i++) {
        assert(a[i - 1] + a[n - i] == sum);
        tables[i] = loc.band(early, a[i - 1], end, gate);
        for (int r = 0; r < count_h; r++)
            tables[i][r] = max(tables[i][r], tables[i - 1][r]);
    }
    // Nested bounds give a lower distribution on the supported
    // splits. Pair each with its complementary split across the path.
    Big out = 0;
    for (int i = 1; i <= n; i++) {
        Vec step;
        for (int r = 0; r < count_h; r++)
            step[r] = tables[i][r] - tables[i - 1][r];
        for (int gap = start; gap <= end; gap++)
            out += dot(step, tables[n + 1 - i], gap - loc.d.k);
    }
    return Z(2 * out / S);
}

void check_locations(int j) {
    assert(1 <= j && j <= 9);
    Weights bank;
    Locations loc(j, bank);
    Z total = 0;
    // T_X+T_Y is at least ceil((fine_k - 8)/5) on fine successes.
    // Here fine_k >= 120, so this ceiling is (fine_k - 4)/5.
    int lo = loc.d.k - (loc.d.fine_k - 4)/5 + 1;
    assert(lo == 2 || lo == 3);
    for (int hi : {3, 7, 12, 20, 32}) {
        Z a = extra(loc, j, lo, hi, true);
        Z b = extra(loc, j, lo, hi, false);
        total += a + b;
        cout << "level " << j << " gap " << lo << " " << hi << " " << a << " " << b << " " << total
             << endl;
        lo = hi + 1;
    }
    cout << "locations " << j << " in billionths " << total << endl;
}
