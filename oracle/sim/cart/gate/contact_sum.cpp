// Directed integer summation. See notes/cart-contact-sign.md and cart-knot-error.md.
#include <algorithm>
#include <array>
#include <cassert>
#ifdef NDEBUG
#error Enable assertions for contact summation
#endif
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using U = std::uint64_t;
using I = std::int64_t;
using Wide = __uint128_t;
constexpr U Q = U(1)<<54;
constexpr Wide square = Wide(Q)*Q;
std::array<U,6144> table;

struct Node {
    I x;                  // true node in [x,x+1], units 1/Q
    U weight, mass;       // weight rounded down, mass rounded as requested
};

template<bool up>
Wide divide(Wide a, Wide b) { return (a+(up ? b-1 : 0))/b; }

template<bool up>
Wide mul(Wide a, Wide b) { return divide<up>(a*b,Q); }

// Bound exp(-d*q/(2*p*Q^2)). The table entries underestimate by
// at most two units. Products lose five more. Truncating the exponent
// costs one unit in the opposite direction.
template<bool up>
U exponential(Wide d, U p, U q) {
    if (d >= 80*p*square/q+1) return up ? 1 : 0;
    U index = (d*q)/(2*Wide(p)*Q);
    U value = table[index&1023];
    for (int i=1;i<6;++i) {
        index >>= 10;
        value = (Wide(value)*table[i*1024+(index&1023)])/Q;
    }
    if (up) return std::min(Q,value+17);
    return value ? value-1 : 0;
}

// Mode 0: continuous polygon. Mode 1: grid. Mode 2: continuous polygon
// with a lower limit at each knot (after n), and optional free segments.
// The caller maps its rule to the truncated interval *before* sending nodes.
template<bool up>
U sum(int count,int mode) {
    const bool knots=mode==2;
    const I limit=knots ? 11*I(Q) : I(Q);
    const U full=knots ? 22*Q : 8*Q;
    std::vector<Node> prev{{0,Q,Q}};
    I prevBottom=0,prevTop=0;
    U total = Q;
    for (int i=0;i<count;++i) {
        const bool first=i==0, last=i==count-1;
        U p,q,norm,band,n;
        I l,r,bottom=knots ? -limit : -7*I(Q);
        std::cin>>p>>q>>l>>r>>norm>>band>>n;
        if (knots) std::cin>>bottom;
        assert(std::cin && p>0 && p<=2048 && q>0 && q<=(1<<20) && q<=2048*p);
        assert(norm<=20*Q && n<=20000 && band<=full && Wide(band)*band>80*p*square/q);
        assert(-limit<=l && l<=limit && -limit<=r && r<=limit);
        const bool freeStep=mode==1 || (knots && l==limit && r==limit);
        if (knots) {
            assert(q>=4*p && -limit<=bottom && bottom<=limit);
            assert(Wide(std::abs(l-r))*std::abs(l-r)<=p*square/q);
            if (first || last) {
                assert((first ? l : r)==0 && q<=512*p && band==full);
            }
            if (last) assert(n==1 && bottom==-limit);
            if (!first) {
                assert(prev.empty()==(prevBottom>=std::min(prevTop,l)));
                assert(prev.empty() || prev.back().x<l);
            }
        } else assert(n>0);
        std::vector<Node> next(n);
        Wide nextTotal=0;
        size_t start=0;
        I previous=bottom-1;
        for (Node& y:next) {
            std::cin>>y.x>>y.weight;
            assert(std::cin && previous<y.x && y.x<=r && y.weight<=Q);
            if (last) assert(y.x==0 && y.weight==Q);
            else if (knots) assert(y.x<r);
            previous=y.x;
            // Omitting terms beyond the band costs at most one unit of
            // free exponential times the previous total on interior steps.
            while (start<prev.size() && prev[start].x<y.x-I(band)) ++start;
            Wide dot=0;
            for (size_t k=start;k<prev.size() && prev[k].x<=y.x+I(band);++k) {
                const Node& x=prev[k];
                if (!x.mass) continue;
                const I dist=std::abs(y.x-x.x);
                const U delta=up ? std::max<I>(0,dist-1) : dist+1;
                const U free=exponential<up>(Wide(delta)*delta,p,q);
                const U a=std::max<I>(0,l-x.x-(up ? 0 : 1));
                const U b=std::max<I>(0,r-y.x-(up ? 0 : 1));
                Wide kernel=free;
                if (!freeStep) {
                    if (first || last) {
                        // Full band at both contacts. One pin derivative.
                        assert(band==full);
                        kernel=divide<up>(mul<up>(free,first ? b : a)*2*q,p);
                    } else {
                        const U reflected=exponential<!up>(4*Wide(a)*b,p,q);
                        kernel=mul<up>(free,Q-reflected);
                    }
                }
                assert(kernel<1024*Wide(Q));
                dot+=kernel*x.mass;
            }
            if (up && band<full) dot+=total;
            assert(dot<16384*square);
            Wide density=mul<up>(divide<up>(dot,Q),norm);
            assert(density<1024*Wide(Q));
            Wide value=mul<up>(density,y.weight+(up && !last));
            nextTotal+=value;
            assert(nextTotal<256*Wide(Q));
            y.mass=U(value);
        }
        prev.swap(next);
        prevBottom=bottom;
        prevTop=r;
        total=U(nextTotal);
    }
    return total;
}

int main() {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    for (U& t:table) { std::cin>>t; assert(t<=Q); }
    int n,mode,up;
    while (std::cin>>n>>mode>>up) {
        assert(n>=3 && n<=300);
        assert(0<=mode && mode<=2 && (up==0 || up==1));
        std::cout<<(up ? sum<true>(n,mode) : sum<false>(n,mode))<<'\n';
    }
}
