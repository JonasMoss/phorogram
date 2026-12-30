// Mesh diagnostic for cart-signed §§7–8. Every method visits the same signed tree.
// Usage: short R sites_per_unit repetitions [images]
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <random>
#include <vector>
#include <string>
#include "short_images.h"

using namespace std;
using Results = array<double, 6>;
int mesh;
vector<double> path;

bool images;
void visit(int a, int n, Results& sums, double hl = INFINITY, double hr = INFINITY) {
    const double l = double(n)/mesh;
    const double b = l*l*l/12;
    if (l < 1.5) {
        for (auto& x : sums) x += b*(1-.063*pow(l/1.5, 10));
        return;
    }
    auto noise = [&](int i) {
        const double p = double(i)/n;
        return (path[a+i]-path[a]-p*(path[a+n]-path[a]))/sqrt(l*p*(1-p));
    };
    auto signal = [&](int i) {
        const double p = double(i)/n;
        return .5*l*sqrt(l*p*(1-p));
    };
    const int start = (n+3)/4;
    double m = -INFINITY, v = -INFINITY;
    int j = start;
    for (int i = start; i <= n-start; i++) {
        const double d = noise(i)+signal(i);
        if (d > m) {
            m = d;
            j = i;
        }
        v = max(v, -d);
    }
    const double g = signal(j)*signal(j), z = noise(j);
    const double low = sqrt(.75)*l*sqrt(l)/4, y = max(m, sqrt(b)-low);
    const double base = min({g, z*z, g-max(0., b-pow(low+abs(m), 2))});
    sums[0] += base;
    if (images) {
        const double p = double(j)/n, q = 1-p, A = l*sqrt(l)/4;
        for (int k = 0; k < 4; k++) {
            double pay = base;
            if (l < 5) {
                const double prob = wedge::arm(p, A, m, z, y, hl, k)*wedge::arm(q, A, m, z, y, hr, k);
                pay += (g-base)*(1-prob);
            }
            sums[k+1] += pay;
        }
        sums[5] += l < 5 && v > y ? g : base;
        visit(a, j, sums, sqrt(p)*hl-.5*z*sqrt(q), wedge::line(p, m, A));
        visit(a+j, n-j, sums, wedge::line(q, m, A), sqrt(q)*hr-.5*z*sqrt(p));
        return;
    }
    for (int k = 1; k <= 3; k++) {
        bool crossed = false;
        if (l < 5) {
            const int steps = k == 1 ? 2 : k == 2 ? 8 : 16;
            for (int h = 0; h <= steps; h++) {
                const int i = start + ((n-2*start)*h+steps/2)/steps;
                if (-noise(i)-signal(i) > y) crossed = true;
            }
        }
        sums[k] += crossed ? g : base;
    }
    sums[4] += l < 5 && v > y ? g : base;
    sums[5] += v > y ? g : base;
    visit(a, j, sums);
    visit(a+j, n-j, sums);
}

int main(int argc, char** argv) {
    images = argc == 5 && string(argv[4]) == "images";
    if (argc != 4 && !images) return 1;
    const int root = atoi(argv[1]), reps = atoi(argv[3]);
    mesh = atoi(argv[2]);
    if (mesh < 16 || root < 1 || reps < 2 || root > 100000000/mesh) return 1;
    path.resize(root*mesh+1);
    mt19937_64 gen(388949);
    normal_distribution<double> norm(0, 1/sqrt(mesh));
    Results mean{}, var{};
    for (int r = 1; r <= reps; r++) {
        for (size_t i = 1; i < path.size(); i++) path[i] = path[i-1]+norm(gen);
        Results sums{};
        visit(0, root*mesh, sums);
        for (size_t k = 0; k < sums.size(); k++) {
            const double x = (1+sums[k])*cbrt(48.)/root;
            const double d = x-mean[k];
            mean[k] += d/r;
            var[k] += d*(x-mean[k]);
        }
    }
    cout << fixed << setprecision(5) << root << " " << mesh << " " << reps << "\n";
    for (size_t k = 0; k < mean.size(); k++)
        cout << k << " " << mean[k] << " " << sqrt(var[k]/reps/(reps-1)) << "\n";
}
