#pragma once
#include <array>
#include <cerrno>
#include <cmath>
#include <cstdint>
#include <stdexcept>
#include <sys/random.h>

// Linux random words for the anchor experiment. The probability statement
// assumes independent fair bits. Do not silently substitute a seeded stream.
struct Words {
    std::array<uint64_t,4096> buf;
    size_t pos=buf.size();
    uint64_t operator()() {
        if (pos==buf.size()) {
            size_t n=0;
            while (n<sizeof(buf)) {
                ssize_t k=getrandom(reinterpret_cast<char*>(buf.data())+n,sizeof(buf)-n,0);
                if (k<0 && errno==EINTR) continue;
                if (k<=0) throw std::runtime_error("getrandom failed");
                n+=size_t(k);
            }
            pos=0;
        }
        return buf[pos++];
    }
};

struct Ambiguous {};
struct NormalCoins {
    // e^(-x²/2), |x|<=8. Taylor on [-1/2,0] followed by six squares.
    static double density(double x) {
        double y=-x*x/128, p=1;
        for (int i=16;i>0;--i) p=1+y*p/i;
        for (int i=0;i<6;++i) p*=p;
        return p;
    }
    std::array<double,2049> f;
    NormalCoins() {
        for (int i=0;i<=2048;++i) f[i]=density(i/256.);
    }
    double operator()(Words& words) const {
        for (;;) {
            uint64_t r=words();
            // Left edge of a box in [-8,8) by [0,1).
            double x=double(r>>16)*0x1p-44-8;
            double y=double(r&65535)*0x1p-16;
            int k=int(std::abs(x)*256);
            // Bound the density at the horizontal left edge by monotonicity.
            // The tolerance covers approximation and the whole horizontal box.
            if (k<2048 && y+0x1p-16 < f[k+1]-1e-11) return x;
            if (y > f[k]+1e-11) continue;
            y+=double(words()>>32)*0x1p-48;
            double v=density(x);
            if (y+0x1p-48 < v-1e-11) return x;
            if (y > v+1e-11) continue;
            throw Ambiguous{};
        }
    }
};
