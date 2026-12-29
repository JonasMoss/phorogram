// Independent of the confidence calculations. Replay only through m=32.
// Give the search the range in each cell, with no location information.
// For one comparison, nominate challengers at the grid endpoints instead.
struct Comparison {
    int count[6] = {};
};

Path compress(const Path &p, int step, const vector<double> *w = nullptr, int err = 0) {
    constexpr int m = 32, group = finest / m;
    assert(p.samples() == finest && (!w || step == 0));
    Path out;
    auto down = [step](int h) {
        if (!step)
            return h;
        return (h / step - (h % step < 0)) * step;
    };
    auto witness = [&](int mid, int radius, int lo, int hi) {
        assert(lo <= hi);
        lo = down(lo);
        hi = -down(-hi);
        return Cut(mid, radius, (lo + hi) / 2, (hi - lo + 1) / 2);
    };
    for (int i = 0; i < 12 * m; ++i) {
        int lo = 32 * H, cap = 32 * H, base = -32 * H, hi = -32 * H;
        for (int j = i * group; j < (i + 1) * group; ++j) {
            const auto &z = p.bands[j];
            lo = min(lo, z.bottom);
            cap = min(cap, z.low.h + z.low.e);
            base = max(base, z.high.h - z.high.e);
            hi = max(hi, z.top);
        }
        int x = i * (U / m) - 6 * U, rad = U / (2 * m);
        Cut low = witness(x + rad, rad, lo, cap);
        Cut high = witness(x + rad, rad, base, hi);
        if (w) {
            low = Cut(x, 0, int(H * w->at(i * (n / m))), err);
            high = Cut(x + 2 * rad, 0, int(H * w->at((i + 1) * (n / m))), err);
            if (low.h > high.h)
                std::swap(low, high);
        }
        out.bands.push_back({low, high, down(lo), -down(-hi)});
    }
    // The last endpoint needs no separate observation.
    auto &last = out.bands.back();
    out.end = witness(6 * U, 0, last.bottom, last.top);
    out.build();
    return out;
}

Comparison coarse(const Seed &seed, bool check) {
    Path p;
    Comparison row;
    if (!range(p, seed))
        return row;
    auto run = [&](const Path &path) {
        if (check) {
            Graph empty;
            Test first(8, path), second(16, path);
            first.go(empty);
            second.go(first.result);
            assert(direct(first, nullptr) == first.result.value);
            assert(direct(second, &first) == second.result.value);
        }
        return solve(path, 32).count[2];
    };
    row.count[0] = run(p);
    vector<double> w(cells + 1);
    int err;
    assert(gaussian_grid(p, seed, w, err));
    row.count[1] = run(compress(p, 0, &w, err));
    int i = 2;
    for (int step : {0, H / 64, H / 32, H / 16})
        row.count[i++] = run(compress(p, step));
    return row;
}
