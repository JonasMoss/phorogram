// Pure noise scan on an h/L neighbourhood, using nested Brownian samples.
#include <algorithm>
#include <cmath>
#include <iomanip>
#include <iostream>
#include <random>
#include <vector>
using namespace std;

int main() {
    cout<<"L,rep,m,units,excess\n"<<setprecision(12);
    constexpr int finest=64;
    for (int L=6; L<=18; L+=2) {
        int units = round(cbrt(6*L)/L*exp(L*0.5));
        for (int rep=0; rep<256; ++rep) {
            mt19937_64 rng(2000000+10000*L+rep);
            normal_distribution<double> normal;
            vector<double> W(units*finest+1);
            for (int j=1; j<=units*finest; ++j) W[j]=W[j-1]+normal(rng);
            for (int m: {1,4,16,64}) {
                int stride=finest/m;
                double best=0;
                for (int length=finest; length<=4*finest; length+=stride) {
                    double peak=0;
                    for (int j=length; j<=units*finest; j+=stride) {
                        double d=W[j]-W[j-length];
                        peak=max(peak,d*d);
                    }
                    best=max(best,peak/length);
                }
                cout<<L<<','<<rep<<','<<m<<','<<units<<','<<best-L<<'\n';
            }
        }
    }
}
