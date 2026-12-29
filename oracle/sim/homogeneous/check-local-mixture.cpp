// Three or four unit lattices. See "How high the score tests must reach".
// The Python driver supplies determinant coefficients and lower gamma CDFs.
#ifdef NDEBUG
#error "assertions required"
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using I = int64_t;
using Z = __int128_t;
constexpr I mass = 10000000000000000LL, unit = 100000;
constexpr Z den = Z(mass) * unit * unit * unit * unit;
struct Term {
    int i, j, k, l, degree, offset;
    I coeff;
};
using Shape = array<int, 4>;
using Counts = array<Z, 32>;
constexpr int limit = 220;
I prob[4][limit][32];

// Compute one intersection in inclusion-exclusion. Keep only three
// successive planes since the degree in the first argument is two.
void intersection(int mask, const Shape &sizes, Counts &result) {
    bool upper = __builtin_popcount(mask) % 2 == 0;
    I div, start, p;
    cin >> div >> start >> p;
    assert(cin && div > 0 && div <= 40000000 && start > 0 && p > 0 && p < 130000000000LL);
    Shape len, degree;
    for (int r = 0; r < 4; r++) {
        len[r] = mask >> r & 1 ? sizes[r] : 1;
        degree[r] = mask >> r & 1 ? (r ? 3 : 2) : 0;
    }
    auto [A, B, C, D] = len;
    int plane = B * C * D;
    vector<I> w(3 * plane);
    vector<Term> terms;
    for (int i = 0; i <= degree[0]; i++)
        for (int j = 0; j <= degree[1]; j++)
            for (int k = 0; k <= degree[2]; k++)
                for (int l = 0; l <= degree[3]; l++) {
                    if (i + j + k + l == 0) continue;
                    I t;
                    cin >> t;
                    assert(cin && -2000000000000LL <= t && t <= 2000000000000LL);
                    terms.push_back({i, j, k, l, i+j+k+l, ((i*B+j)*C+k)*D+l, t});
                }

    Counts total{};
    I sum = 0;
    for (int i = 0; i < A; i++)
        for (int j = 0; j < B; j++)
            for (int k = 0; k < C; k++) {
                Z val[limit]{};
                int idx = (((i % 3) * B + j) * C + k) * D;
                int d = i + j + k;
                // First all terms depending only on earlier rows.
                for (const auto &t : terms) {
                    if (t.i > i || t.j > j || t.k > k || t.offset < D) continue;
                    int off = idx - t.offset;
                    if (off + t.l < 0) off += 3 * plane;
                    assert(off + t.l >= 0 && off + D <= 3 * plane);
                    for (int l = t.l; l < D; l++)
                        val[l] -= Z((2*(d+l) - t.degree) * t.coeff) * w[off+l];
                }
                I row[limit];
                for (int l = 0; l < D; l++) {
                    // Now the first few terms, within the current row.
                    Z x = val[l];
                    for (int m = 1; m <= min(l, degree[3]); m++)
                        x -= Z((2*(d+l) - m) * terms[m-1].coeff) * w[idx+l-m];
                    I t = 2 * (d+l) * p;
                    assert(x >= 0);
                    Z v = t ? (x + (upper ? t-1 : 0)) / t : start;
                    assert(0 <= v && v <= 8000000000000000000LL);
                    w[idx+l] = I(v);
                    row[l] = (I(v) + (upper ? div-1 : 0)) / div;
                    assert(row[l] <= 2 * mass - sum);
                    sum += row[l];
                }
                for (int r = 0; r < 32; r++) {
                    I a = mask & 1 ? prob[0][i][r] : unit;
                    I b = mask & 2 ? prob[1][j][r] : unit;
                    I c = mask & 4 ? prob[2][k][r] : unit;
                    if (!a || !b || !c) continue;
                    Z part = 0;
                    for (int l = 0; l < D; l++)
                        part += Z(row[l]) * (mask & 8 ? prob[3][l][r] : unit);
                    total[r] += part * (a*b*c);
                }
            }
    for (int r = 0; r < 32; r++)
        result[r] += upper ? total[r] : -total[r];
}

int main() {
    int n;
    Shape sizes;
    cin >> n;
    assert(cin && (n == 3 || n == 4));
    for (auto &s : sizes) {
        cin >> s;
        assert(cin && s > 0 && s <= limit);
    }
    for (int j = 0; j < 32; j++)
        for (int i = 0; i < 4; i++)
            for (int m = 0; m < sizes[i]; m++) {
                I &x = prob[i][m][j];
                cin >> x;
                assert(cin && x >= 0 && x <= unit);
                if (m) assert(x <= prob[i][m-1][j]);
                if (j) assert(x >= prob[i][m][j-1]);
            }
    Counts result;
    result.fill(den);
    for (int mask = 1; mask < (1 << n); mask++)
        intersection(mask, sizes, result);
    cin >> ws;
    assert(cin.eof());
    for (Z x : result) {
        assert(x >= 0);
        constexpr Z cell = den / 1000000000;
        cout << I((x + cell - 1) / cell) << '\n';
    }
}
