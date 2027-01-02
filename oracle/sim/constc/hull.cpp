// Lower credits for the supporting-slope integral in brownian-constant.md.
// Compile through hull.py. The seed words, not the offsets, carry randomness.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <limits>
#include <vector>
using std::min;
using std::max;

static_assert(std::numeric_limits<double>::is_iec559 && sizeof(double) == 8);
constexpr int n = 64, words = 6*n-8;
constexpr int bits = 13, grid = 1 << bits;
constexpr int strata[] = {1,3,6,10,15,21,25,28,29,28,26,22,17,12,8,5};
constexpr double dt = 1.0/n, eps = 0x1p-50, tiny = 0x1p-900;
constexpr double pi = 3.141592653589794;  // upper bound checked by hull.py
using Seed = std::array<uint32_t,words>;
std::array<double,29*grid+1> quantile;
std::array<double,16*512+1> mills;

double dn(double x) { return x-(std::abs(x)*eps+tiny); }
double up(double x) { return x+(std::abs(x)*eps+tiny); }
double root(double x) { return up(std::sqrt(x)); }
double lower_root(double x) { return max(0.,dn(std::sqrt(max(x,0.)))); }
struct I {
    double l,h;
    I(double x=0):l(x),h(x){}
    I(double x,double y):l(x),h(y){}
    double mid() const { return (l+h)/2; }
};
I operator+(I a,I b) { return {dn(a.l+b.l),up(a.h+b.h)}; }
I operator-(I a,I b) { return {dn(a.l-b.h),up(a.h-b.l)}; }
I operator*(I a,I b) {
    if (a.l>=0 && b.l>=0) return {dn(a.l*b.l),up(a.h*b.h)};
    double x=a.l*b.l,y=a.l*b.h,z=a.h*b.l,w=a.h*b.h;
    return {dn(min(min(x,y),min(z,w))),up(max(max(x,y),max(z,w)))};
}
struct Drop {};
I operator/(I a,I b) {
    if (!(b.l>0)) throw Drop{};
    return a*I(dn(1/b.h),up(1/b.l));
}
I sr(I a) { return {lower_root(a.l),root(a.h)}; }
I square(I x) {
    double a=x.l*x.l,b=x.h*x.h;
    return {x.l<=0 && x.h>=0 ? 0. : dn(min(a,b)),up(max(a,b))};
}

// Enclose exp(-x) by Taylor expansion on [-1/4,1/4] and eight squarings.
I decay(double x) {
    if (x>64) return {0,0x1p-90};
    if (!(x>=-4)) throw Drop{};
    I a=1;
    for (int k=12;k>=1;--k) a=1-a*(I(x/256)/k);
    a=a+I(-0x1p-56,0x1p-56);
    for(int j=0;j<8;j++) a=a*a;
    return a;
}
I neglog(double x) {
    if (!(x>0 && x<=2)) throw Drop{};
    int power=0;
    double f=std::frexp(x,&power);
    I z=(I(1)-f)/(I(1)+f), zz=z*z, a=0;
    for(int k=33;k>=1;k-=2) a=zz*a+I(2)/k;
    return z*a+I(0,0x1p-55)-I(0.6931471805599452,0.6931471805599454)*power;
}

struct Input {
    const Seed &seed;
    const Seed &offset;
    int i=0;
    uint32_t word() { int j=i++; return seed.at(j)^offset.at(j); }
    I uniform() {
        double x=word();
        return {x*0x1p-32,(x+1)*0x1p-32};
    }
    I normal() {
        uint32_t w=word();
        bool neg=w<0x80000000u;
        uint32_t u=neg?w:~w;
        if (u<4) throw Drop{};
        // p in [u,u+1] / 2^32. Interpolate Phi^-1(1-p).
        int k=__builtin_clz(u)+1;
        double z=std::ldexp(1.,k-32+bits);
        double r=u*z;
        auto chord=[&](double s) {
            int j=int(s), index=(30-k)*grid+j-grid;
            if(index==29*grid) return 0.;
            double a=quantile.at(index), b=quantile.at(index+1);
            return a+(s-j)*(b-a);
        };
        I x(dn(chord(r+z)-0x1p-40-0.25/(grid*grid)),up(chord(r)+0x1p-40));
        return neg ? I(-x.h,-x.l) : x;
    }
};

struct Knot { I x, height, left, right, value, obstacle; };
struct Gap {
    int count=0;
    Knot knots[2*n+1];
    I t, X=0,Y=0,quadratic=0,V=0,variance=0;
    void mark(I x,I height) {
        knots[count++]={x,height,X,0,0,0};
    }
    void piece(I start,I end,I low,I rise,bool reversed) {
        I d=end-start;
        if (!(d.l>1e-15 && rise.l>=0)) throw Drop{};
        I z=sr(d);
        // Conditional moments of the radial bridge, in its own direction.
        I c=rise/z;
        auto secant=[](double x) {
            double u=x*512;
            int j=int(u);
            if(j==8192) return mills.at(j);
            return mills.at(j)+(u-j)*(mills.at(j+1)-mills.at(j));
        };
        double top=up(secant(min(16.,max(0.,c.l)))+0x1p-44);
        I M=(c.h>16 ? I(0,top) : I(dn(secant(c.h)-0x1p-20),top));
        I mass=d*(low+(rise+z*M)/2);
        I excess=(c.h>16 ? I(0,top/2) : ((square(c)+3)*M-c)/12);
        I first=d*d*(low/2+rise/3+z*excess);
        I x=(reversed?end:start)*mass+(reversed?I(0)-first:first);
        I y=mass-x;
        I left=2*mass+t*x,right=2*mass+t*y;
        quadratic=quadratic+right*(2*(2*(X+Y)+t*X)+left);
        X=X+x; Y=Y+y;
        V=V+d*(low*low+low*(rise+z*M)+rise*rise/3+d/2);
        variance=variance+d*d*d/6;
        knots[count-1].right=y;
    }
    double evaluate(Input &in,int stratum) {
        t=(stratum+in.uniform())/4;
        if (t.l<1e-9) return 0;
        I h=I(9)/5, L=t*h, k=L*sr(L);
        std::array<I,n+1> e{};
        I bridge[3]={};
        for(int j=1;j<n;j++) {
            I r=I(n-j)/(n-j+1), sd=sr(dt*r), s=0;
            for(auto &x:bridge) {
                x=x*r+sd*in.normal();
                s=s+square(x);
            }
            e[j]=sr(s);
        }
        mark(0,0);
        piece(0,dt,0,e[1],false);
        mark(dt,e[1]);
        for(int j=1;j<n-1;j++) {
            I x=e[j], y=e[j+1], u=in.uniform();
            I a=2*n*x*y;
            I v=u+(1-u)*I(decay(a.h).l,decay(a.l).h);
            I d=sr(square(x-y)+2*dt*I(neglog(v.h).l,neglog(v.l).h));
            I low=(x+y-d)/2, b=x-low,c=y-low;
            if (!(low.l>=0 && b.l>1e-12 && c.l>1e-12)) throw Drop{};
            I p=dt*square(in.normal())/(4*b*c);
            I s=square(sr(p+1)+sr(p));
            I small=(c*s+b)/((b+c)*(s+1));
            I coin=in.uniform(), ratio;
            if(coin.h<=small.l) ratio=b/(c*s);
            else if(coin.l>=small.h) ratio=b*s/c;
            else throw Drop{};
            I loc=j*dt+dt*I(dn(ratio.l/up(1+ratio.l)),up(ratio.h/dn(1+ratio.h)));
            piece(j*dt,loc,low,b,true);
            mark(loc,low);
            piece(loc,(j+1)*dt,low,c,false);
            mark((j+1)*dt,y);
        }
        piece(1-dt,1,0,e[n-1],true);
        mark(1,0);
        if(in.i!=words) std::abort();

        I tail=0;
        for(int j=count-2;j>0;--j) {
            auto &q=knots[j];
            tail=tail+q.right;
            q.value=q.height+t*t*((1-q.x)*q.left+q.x*tail);
            q.obstacle=q.value-k*q.x*(1-q.x)/2;
        }
        // Any increasing subset is admissible. Midpoints propose contacts.
        int hull[2*n+1]={}, m=1;
        for(int j=1;j<count;j++) {
            auto &q=knots[j];
            if(q.obstacle.mid()>0) continue;
            while(m>=2) {
                auto &a=knots[hull[m-2]],&b=knots[hull[m-1]];
                if((q.obstacle.mid()-b.obstacle.mid())*(b.x.mid()-a.x.mid()) >
                   (b.obstacle.mid()-a.obstacle.mid())*(q.x.mid()-b.x.mid())) break;
                --m;
            }
            hull[m++]=j;
        }
        if(m<=2) return 0;
        // The slope identity also holds for signed jumps on the proposed polygon.
        I previous=0, saving=0, direct=L*L*L/12;
        for(int i=1;i<m;i++) {
            auto &p=knots[hull[i-1]],&q=knots[hull[i]];
            I width=q.x-p.x;
            I slope=(q.obstacle-p.obstacle)/width;
            I length=L*width;
            direct=direct-length*length*length/12-square(q.value-p.value)/width;
            if(i>1) saving=saving+(2*p.value-p.obstacle)*(slope-previous);
            previous=slope;
        }
        // The two interval evaluations must contain the same signed saving.
        if (!(direct.l<=saving.h && saving.l<=direct.h)) std::abort();
        saving=saving-t*t*t*t*variance/4;
        if(!(saving.l>0)) return 0;
        I exponent=t*t*V+t*t*t/2*(quadratic/(4+t)+(4+t)*variance/4)-t;
        I credit=saving*decay(exponent.h)/(pi*sr(t)*L*sr(1+t/4));
        if(!(credit.l>0 && credit.l<100)) return 0;
        return credit.l;
    }
};

uint64_t mix(uint64_t x) {
    x=(x^(x>>30))*UINT64_C(0xbf58476d1ce4e5b9);
    x=(x^(x>>27))*UINT64_C(0x94d049bb133111eb);
    return x^(x>>31);
}
int main(int argc,char**argv) {
    if(argc!=2) return 1;
    int groups=std::atoi(argv[1]);
    if (groups<1 || groups>4096) return 1;
    std::vector<Seed> seed(groups);
    if(std::fread(quantile.data(),sizeof(double),quantile.size(),stdin)!=quantile.size() ||
       std::fread(mills.data(),sizeof(double),mills.size(),stdin)!=mills.size() ||
       std::fread(seed.data(),sizeof(Seed),groups,stdin)!=size_t(groups) ||
       std::getchar()!=EOF) return 2;
    Seed offsets[256];
    for(int j=0;j<256;j++) for(int k=0;k<words;k++)
        offsets[j][k]=uint32_t(mix(1+j*words+k));
    std::vector<std::array<uint64_t,16>> totals(groups);
    int discarded=0;
    #pragma omp parallel for reduction(+:discarded) schedule(static)
    for(int i=0;i<groups;i++) {
        int j=0;
        for(int b=0;b<16;b++) for(int k=0;k<strata[b];k++,j++){
            Input in{seed[i],offsets[j]};
            try {
                Gap g;
                double x=g.evaluate(in,b);
                totals[i][b]+=uint64_t(x*0x1p40);
            } catch(const Drop&) { ++discarded; }
        }
    }
    for(auto &row:totals) {
        for(auto n:row) std::printf("%llu ",(unsigned long long)n);
        std::puts("");
    }
    std::fprintf(stderr,"Dropped %d of %d paths for unresolved sampling decisions\n",discarded,groups*256);
}
