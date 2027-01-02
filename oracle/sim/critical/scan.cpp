// Brownian histogram simulation. Compile with C++17 and OpenMP.
#include <algorithm>
#include <cassert>
#include <cmath>
#include <iomanip>
#include <iostream>
#include <random>
#include <sstream>
#include <vector>

using namespace std;
struct Candidate { int i; double lo, hi, holeLo, holeHi; };
struct Fit { double score, bias, noise; int bins, shortBins; };

Fit optimize(const vector<double>& W, double dt, int m, double p, bool prune) {
    int n = W.size()-1;
    double drift = pow(dt,1.5);
    vector<double> Y(n+1), F(n+1,-INFINITY);
    vector<int> parent(n+1,-1);
    F[0] = 0;
    vector<Candidate> active;
    for (int j=1; j<=n; ++j) {
        Y[j] = W[j] + 0.5*j*j*drift;
        int k = j-m;
        if (k<0) continue;
        bool add = isfinite(F[k]);
        double best = -INFINITY;
        auto consider = [&](int i) {
            double d = Y[j]-Y[i], value = F[i]+d*d/(j-i);
            if (value>best) { best=value; parent[j]=i; }
        };
        // Track a single connected interval of slopes where k is dominated.
        double left = k*drift, right = left;
        int kept = 0;
        for (auto c: active) {
            if (add && prune) {
                double u = 1./(k-c.i), mu = (Y[k]-Y[c.i])*u;
                double s = mu*mu+(F[c.i]-F[k])*u;
                // c beats k only for slopes in [mu-sqrt(s), mu+sqrt(s)].
                constexpr double eps = 1e-9;
                if (s < -eps) continue;
                double outer = sqrt(s+eps);
                c.lo = max(c.lo,mu-outer);
                c.hi = min(c.hi,mu+outer);
                if (c.lo>c.hi || (c.lo>=c.holeLo && c.hi<=c.holeHi)) continue;
                if (s>eps) {
                    double inner = sqrt(s-eps);
                    if (mu-inner<right && mu+inner>left) {
                        left = min(left,mu-inner);
                        right = max(right,mu+inner);
                    }
                }
            }
            active[kept++] = c;
            consider(c.i);
        }
        active.resize(kept);
        if (add) {
            active.push_back({k,-INFINITY,INFINITY,left<right?left:INFINITY,right});
            consider(k);
        }
        F[j] = best-p;
    }
    Fit result{F[n],0,0,0,0};
    for (int j=n; j>0; j=parent[j]) {
        int i = parent[j];
        assert(i>=0 && j-i>=m);
        double length = dt*(j-i), d = W[j]-W[i];
        result.bias += length*length*length/12;
        result.noise += d*d/(j-i);
        ++result.bins;
        result.shortBins += j-i<=4*m;
    }
    return result;
}

vector<double> path(int n, int seed) {
    mt19937_64 rng(seed);
    normal_distribution<double> normal;
    vector<double> W(n+1);
    for (int j=1; j<=n; ++j) W[j]=W[j-1]+normal(rng);
    return W;
}

void check() {
    for (int seed=1; seed<=120; ++seed) {
        auto W = path(200+seed,seed);
        for (int m: {1,4,16}) for (double p: {0.1,4.,12.,22.}) {
            double dt = exp(-0.5*(seed%13))/m;
            auto a = optimize(W,dt,m,p,true), b = optimize(W,dt,m,p,false);
            assert(a.score==b.score && a.bias==b.bias && a.noise==b.noise);
        }
    }
    cerr<<"1440 pruned and exhaustive fits agree\n";
}

string run(int L, int rep) {
    constexpr int finest = 16;
    double w = exp(-0.5*L), h = cbrt(6*L);
    int units = round(12*h/w);
    auto W = path(units*finest,1000000+10000*L+rep);
    ostringstream out;
    out<<setprecision(12);
    for (int m: {1,4,16}) {
        int factor = finest/m;
        vector<double> V(units*m+1);
        for (int i=0; i<=units*m; ++i) V[i]=W[i*factor]/sqrt(factor);
        double T = units*w, scale = T*h*h/12;
        for (int delta=-4; delta<=10; delta+=2) {
            Fit f = optimize(V,w/m,m,L+delta,true);
            out<<L<<','<<rep<<','<<m<<','<<T<<','<<delta<<','<<f.bins<<','
               <<f.shortBins<<','<<f.bias/scale<<','<<f.noise/scale<<'\n';
        }
    }
    return out.str();
}

int main(int argc, char** argv) {
    check();
    int reps = argc>1?stoi(argv[1]):48;
    cout<<"L,rep,m,T,delta,bins,short,bias,noise\n";
    #pragma omp parallel for ordered schedule(dynamic)
    for (int i=0; i<5*reps; ++i) {
        string rows = run(6+2*(i%5),i/5);
        #pragma omp ordered
        { cout<<rows<<flush; }
    }
}
