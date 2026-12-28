// Lower sums for "Two increments at a common cut" in knot-noise.md.
// Optional arguments select an inclusive range of levels for spot checks.
// Build with assertions. Requires __int128.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cmath>
#include <cstdlib>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using Z=int64_t;
using Big=__int128_t;
constexpr int grid=96, clock_rate=64, panels=4, step=clock_rate/(2*panels);
constexpr int bottom=-2*grid, top=6*grid, count_h=top-bottom;
constexpr Z S=1000000000;
static_assert(2*step*panels==clock_rate);

Z up(Big x, Big y) {
    assert(x>=0 && y>0 && x/y<=S*S);
    return Z(x/y)+(x%y!=0);
}
Z root(Big x) {
    // The floating point estimate affects only the number of iterations.
    assert(x>=0 && x<=Big(S)*S);
    Z n=Z(sqrt(double(x)));
    while(Big(n)*n<x) ++n;
    while(n && Big(n-1)*(n-1)>=x) --n;
    return n;
}

// Thresholds in units 1/grid, time in units 1/clock_rate.
struct Limits {
    int k,H;
    int far[panels][3*clock_rate]{},end[panels];
    Limits(int j) {
        // v/A = 3000*j/6859. w = b/(2*panels).
        constexpr Z d=2*panels;
        auto width=[&](Z b) {
            return int(min(Z(2*clock_rate),root(up(Big(clock_rate)*clock_rate*
                  (6859*b+3000*j*d),6859*b))));
        };
        auto height=[&](Z b,Z l) {
            // Maximise (1+1/w+e/w^2)(v-Ae) for e >= w*((l/rate)^2-1).
            // Complete the square. diff charges for passing the vertex.
            Z a=3000*j*d*d, c=6859*b*(b+d);
            constexpr Z f=clock_rate*clock_rate;
            Z charge=2*6859*b*d*(l*l-f);
            Z diff=max(Z(0),charge-(a-c)*f);
            auto sq=[](Big x) {return x*x;};
            Big num=max(Big(0),sq((a+c)*f)-sq(diff));
            Big den=Big(4)*12000*6859*b*b*d*d*f*f;
            return int(root(up(num*grid*grid,den)));
        };
        H=width(d);
        Z x=3000*j, diff=max(Z(0),x-6859);
        k=int(root(up(Big(grid)*grid*(4*6859*x+diff*diff),4*12000*6859)));
        for(int i=0;i<panels;++i) {
            Z b=d-i-1;
            end[i]=width(b)+(i+1)*step;
            // Round the least possible width down to a multiple of 1/8.
            for(int t=clock_rate+i*step;t<end[i];++t) {
                int len=max(clock_rate,(t/step-i-1)*step);
                far[i][t]=max(k,height(b,len));
            }
        }
    }
};

// Cell width times the Gaussian density at a midpoint difference of
// i half steps. Enclose the exponential by repeated squaring.
struct Bounds {Z lo,hi;};
Bounds density(int time, int i) {
    constexpr Z pi_lo=3141592653589, pi_hi=pi_lo+1;
    constexpr Z unit=S*S, N=Z(1)<<28;
    Big den=Big(time)*8*grid*grid*N;
    Big num=Big(i)*i*clock_rate;
    Big pref=Big(unit)*clock_rate*1000000000000LL;
    Z a=root(pref/(Big(2)*pi_hi*time*grid*grid))-1;
    Z b=root(pref/(Big(2)*pi_lo*time*grid*grid))+1;
    Z lo=unit-up(unit*num,den), hi=up(unit*den,den+num);
    assert(lo>=0);
    for(int j=0;j<28;++j) {
        lo=Z(Big(lo)*lo/unit);
        hi=up(Big(hi)*hi,unit);
    }
    return {Z(Big(a)*lo/unit),up(Big(b)*hi,unit)};
}

enum Kind { Stay, Cross, Band, Free };
using Vec=array<uint32_t,count_h>;
struct Matrix {
    int n;
    vector<uint32_t> w;
    vector<int> first,last;
    Matrix(int size):n(size),w(size*size),first(size,size),last(size) {}
};
struct Kernels {
    int k;
    map<int,vector<Bounds>> phi;
    map<array<int,3>,Matrix> cache;
    Kernels(int bar):k(bar) {}
    // Penalty for log of a positive distance in a uniform cell.
    Z penalty(int x) {
        assert(x>0);
        if(x==1) return 735000000;
        return S-up(S,6*(x*x-1));
    }
    // Apply lower weights for the geometric mean on each box.
    // The first height is a point for the initial step only.
    Vec apply(const Vec &p,int time,Kind kind,int bar,bool initial=false) {
        int base=(kind==Cross || kind==Free) ? bottom : bar;
        if(base>=top) return Vec{};
        if(kind==Cross || initial) assert(bar==k);
        assert(time>0 && (!initial || kind==Stay || kind==Cross));
        int size=top-base;
        // Store a single translation-invariant kernel for noninitial
        // steps above a lower barrier, shifting the active submatrix.
        int keybase=(kind==Cross || kind==Free) ? bottom : k;
        int dim=top-keybase;
        auto key=array<int,3>{time,int(kind),initial};
        auto [it,fresh]=cache.try_emplace(key,dim);
        Matrix &m=it->second;
        if(fresh) {
            auto &g=phi[time];
            if(g.empty()) for(int i=0;i<=4*count_h;++i) g.push_back(density(time,i));
            for(int i=0;i<dim;++i) {
                Z row_sum=0;
                for(int j=0;j<dim;++j) {
                    int off=kind==Cross ? 2*(bottom-k) : 0;
                    // Signed distances to the barrier in half cells.
                    int x=2*i+off+int(!initial), y=2*j+off+1;
                    Z mass=0;
                    if(kind==Free) mass=g[abs(x-y)].lo;
                    else if(kind==Cross) {
                        mass=g[x>0 && y>0 ? x+y : abs(x-y)].lo;
                    } else if(x>0 && y>0) {
                        if(kind==Band && x>2 && y>2) {
                            mass=max(Z(0),g[x+y-4].lo-g[x+y].hi);
                            int d=x+y-2;
                            mass=mass*(S-up(S,3*(d*d-4)))/S;
                        } else {
                            mass=max(Z(0),g[abs(x-y)].lo-g[x+y].hi);
                            if(!initial) mass=mass*penalty(x)/S;
                            mass=mass*penalty(y)/S;
                        }
                    }
                    mass=mass*(S-up(clock_rate*S,12*time*grid*grid))/S;
                    if(mass>0) {
                        m.first[i]=min(m.first[i],j);
                        m.last[i]=j+1;
                        m.w[i*dim+j]=uint32_t(mass);
                    }
                    row_sum+=mass;
                }
                assert(row_sum<=S);
            }
        }
        assert(size<=m.n && size>=0);
        // Each row sums to at most S, hence the dot product fits in S^2.
        Vec ans{};
        for(int i=0;i<size;++i) {
            auto row=&m.w[i*m.n];
            uint64_t z=0;
            int end=min(size,m.last[i]);
            const auto *data=p.data()+(base-bottom);
            for(int j=m.first[i];j<end;++j) z+=uint64_t(row[j])*data[j];
            ans[base-bottom+i]=uint32_t(z/S);
        }
        return ans;
    }
};

void add(Vec &a,const Vec &b) {
    for(int i=0;i<count_h;++i) {
        a[i]+=b[i];
        assert(a[i]<=S);
    }
}

struct Interval {int x,y,bar;};
// Each set bit imposes a far barrier. Split also at the long horizon H.
vector<Interval> intervals(const Limits &l,int mask) {
    const int mid=clock_rate/2;
    vector<Interval> spans;
    for(int t=mid; t<3*clock_rate; ++t) {
        int z=0;
        for(int i=0;i<panels;++i)
            if((mask>>i&1) && clock_rate+i*step<=t && t<l.end[i]) z=max(z,l.far[i][t]);
        if(t==mid || t==l.H || z!=spans.back().bar) spans.push_back({t,t+1,z});
        else spans.back().y=t+1;
    }
    if(spans.back().bar==0) spans.pop_back();
    reverse(spans.begin(),spans.end());
    return spans;
}

// b is the other side's rounded minimum. After shifting by b,
// the minimum on the present side has to lie in [c,c+1).
Vec one_side(const Limits &l,int c,Kernels &bank) {
    array<Vec,1<<panels> prefix;
    for(int mask=0;mask<(1<<panels);++mask) {
        // all imposes the lower barriers. hit also needs a dip below
        // c+1 somewhere in the long interval already processed.
        Vec all,hit{};
        all.fill(S);
        for(auto [x,y,bar]:intervals(l,mask)) {
            int t=y-x;
            if(x>=l.H) {
                all=bank.apply(all,t,bar==0 ? Free : Stay,bar);
            } else if(bar>c) {
                all=bank.apply(all,t,Stay,bar);
                hit=bank.apply(hit,t,Stay,bar);
            } else {
                hit=bank.apply(hit,t,Stay,c+1);
                add(hit,bank.apply(all,t,Band,c));
                all=bank.apply(all,t,Stay,c);
            }
        }
        prefix[mask]=hit;
    }
    // Bit i means that the minimum on short panel i is below k.
    for(int i=panels-1;i>=0;--i)
        for(int mask=0;mask<(1<<i);++mask) {
            prefix[mask]=bank.apply(prefix[mask],step,Stay,l.k,i==0);
            add(prefix[mask],bank.apply(prefix[mask+(1<<i)],step,Cross,l.k,i==0));
        }
    return prefix[0];
}

int main(int argc,char **argv) {
    assert(argc==1 || argc==3);
    int first=argc==1 ? 1 : atoi(argv[1]), last=argc==1 ? 32 : atoi(argv[2]);
    assert(1<=first && first<=last && last<=32);
    constexpr Z lower[]={
        81587316,41415215,22441892,12043821,6322613,3229881,1601781,769931,
        355358,154569,64282,24567,8445,2626,710,153,26,3
    };
    Z sum=0;
    for(int j=first;j<=last;++j) {
        Limits l(j);
        Kernels bank(l.k);
        Big total=0;
        for(int c=l.k;c<top-2;++c) {
            Vec x=one_side(l,c,bank);
            for(int a=bottom;a<top;++a)
                if(c-a>=bottom && c-a<top)
                    total+=Big(x[a-bottom])*x[c-a-bottom];
        }
        Z billionths=Z(2*total/S); // both signs
        assert(billionths<=S && (j>18 || billionths>=lower[j-1]));
        cout << "level " << j << " in billionths " << billionths << endl;
        sum+=billionths;
    }
    if(argc==1) assert(sum>=170023189);
    cout << "sum in billionths " << sum << endl;
    return 0;
}
