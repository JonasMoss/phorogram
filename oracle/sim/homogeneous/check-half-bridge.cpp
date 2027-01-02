// Two half-window bridge bound in homogeneous-gap.md, §10.
// Input supplied by check-half-bridge.py. Use the UBSan flags in the driver.
// Both interval values and probability masses have denominator S.
// Signed overflow traps, including in products accumulated in __int128.
#ifdef NDEBUG
#error "assertions required"
#endif
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <utility>
#include <vector>
using namespace std;

using Z = int64_t;
using Big = __int128_t;
constexpr Z S = 100000000000LL;
constexpr int rate = 8, n = 5 * rate;

Z down(Big a, Big b = S) {
    assert(b > 0);
    Big q = a/b - (a%b < 0);
    assert(q >= numeric_limits<Z>::min() && q <= numeric_limits<Z>::max());
    return Z(q);
}

struct I {
    Z lo, hi;
    I(Z a = 0) : lo(a*S), hi(a*S) {}
    I(Z a, Z b) : lo(a), hi(b) { assert(a <= b); }
    friend I operator+(I x, I y) { return {x.lo+y.lo,x.hi+y.hi}; }
    friend I operator-(I x) { return {-x.hi,-x.lo}; }
    friend I operator-(I x,I y) { return x+(-y); }
    friend I operator*(I x,I y) {
        Big a = Big(x.lo)*y.lo, b = Big(x.lo)*y.hi;
        Big c = Big(x.hi)*y.lo, d = Big(x.hi)*y.hi;
        return {down(min({a,b,c,d})), -down(-max({a,b,c,d}))};
    }
    friend I operator/(I x,I y) {
        assert(y.lo > 0);
        return x*I(down(Big(S)*S,y.hi),-down(-Big(S)*S,y.lo));
    }
};

I atom(Z x) { return {x,x}; }
I readI() {
    Z x,y;
    cin >> x >> y;
    return {x,y};
}
const I half = atom(S/2);
I root, t, alpha, theta;

struct Node { Z g,p; };
struct Cell {
    Z mass;
    I low,m,p,vm,vu,mu;
    Z sigma[2];
};
struct Tilt {
    I b;
    vector<Cell> cells;
};
vector<Node> normal;
vector<Tilt> tilts;
Z w[2*n+1], slopes[2*n];

// A supporting line of the linear part at each contracted normal atom.
// Rounded locations are nondecreasing in g. Pay the location error once.
pair<I,I> continuation(I q,Z sigma) {
    Big value = 0, beta = 0;
    for (auto [g,p] : normal) {
        Z loc = q.lo+down(Big(sigma)*g)+5*S;
        int i = int(clamp<Z>(loc/(S/rate), 0, 2*n-1));
        value += Big(p)*(Big(w[i])*S+Big(loc-i*(S/rate))*slopes[i]);
        beta += Big(p)*slopes[i];
    }
    return {atom(down(value, Big(S)*S)-20*(1+q.hi-q.lo)),
            I(down(beta),-down(-beta))};
}

struct Poly {
    Z a,b,c;
    Z eval(int j) const {
        Z k = 2*j+1;
        return (a*k+2*rate*b)*k+4*rate*rate*c;
    }
};
Poly lower(I a,I b,I c) {
    Z e = b.hi-b.lo;
    return {a.lo-e,b.lo,c.lo-e};
}
struct Choice {
    Z key,p;
    Poly f;
};
using Draw = vector<Choice>;
struct Action { Z cutoff,p; Poly f; };
using Actions = vector<vector<Action>>;

Actions offers(I z, int s, int side, I start, I delta) {
    Actions rows;
    I r = side*half;
    for (const auto& tilt : tilts) {
        I v = delta-s*root*tilt.b;
        rows.emplace_back();
        for (const auto& cell : tilt.cells) {
            I x = start+s*root*cell.m+v*cell.p;
            I vx = half*cell.vm+v*v*cell.vu+2*s*root*v*cell.mu;
            I xu = half*(s*root*cell.mu+v*cell.vu);
            I p = r+half*cell.p, vu = half*half*cell.vu;
            I h = 1+p, inv = 1/h;
            auto [cost,beta] = continuation(z-x,cell.sigma[side]);
            I a = inv+vu*inv*inv*half;
            I d = 2*a*x-xu*inv+t*h;
            I f = a*x*x-xu*x*inv+(half+theta)*vx+theta*((z-x)*(z-x)+p);
            f = f+cost+t*(2*p*z-h*x-xu)-t*t*(h*h*h+(3+2*p+r+half)*vu)/12-alpha*h;
            auto threshold = [&](I u,I loc) {
                return (s*(2*theta*z+t*(1+u)+beta-x*inv*(1-u)-(1+2*theta)*loc)
                        -root*cell.low*(half+theta))/(1+inv*(1-u));
            };
            Z cutoff = max(threshold(r,start).hi,threshold(r+half,start+v).hi);
            rows.back().push_back({cutoff,cell.mass,lower(a-theta,d,f)});
        }
    }
    return rows;
}

Draw choose(const Actions& rows, int j, int s, Choice base) {
    Big best = 0;
    Draw ret{base},trial;
    if ((s>0 && j==-n) || (s<0 && j==n-1)) return ret;
    Z limit = (s>0? j : -j-1)*(S/rate);
    for (const auto& row : rows) {
        trial.clear();
        Big gain = 0;
        Z mass = 0;
        for (const auto& item : row) {
            if (item.cutoff>limit) continue;
            Z key = item.f.eval(j);
            if (key<=base.key) continue;
            trial.push_back({key,item.p,item.f});
            gain += Big(item.p)*(key-base.key);
            mass += item.p;
        }
        if (gain>best) {
            assert(mass<=S);
            best = gain;
            ret = trial;
            ret.push_back({base.key,S-mass,base.f});
        }
    }
    sort(ret.begin(),ret.end(),[](const Choice& a,const Choice& b){return a.key<b.key;});
    return ret;
}

// Midpoint decisions on two independent distributions. Ties go to
// the first distribution. Thin winner masses down to multiples
// of 1/S. On discarded mass a deterministic endpoint is available.
Draw combine(const Draw& a,const Draw& b,Choice base) {
    size_t j = 0;
    Z left = 0, right = 0, mass = 0;
    Draw out{base};
    auto append = [&](Choice c,Z sum) {
        c.p = down(Big(c.p)*sum);
        if (c.p>0) out.push_back(c);
        mass += c.p;
    };
    for (auto x : a) {
        while (j<b.size() && b[j].key<=x.key) {
            append(b[j],left);
            right += b[j++].p;
        }
        append(x,right);
        left += x.p;
    }
    while (j<b.size()) append(b[j++],left);
    assert(left==S && mass<=S);
    out[0].p = S-mass;
    return out;
}

struct Sum {
    Big a=0,b=0,c=0;
    void add(Big mass,Poly f) {
        a += mass*f.a;
        b += mass*f.b;
        c += mass*f.c;
    }
    Poly mean(Big denom) const {
        // Charge both possible signs of the linear rounding error.
        return {down(a,denom)-1,down(b,denom),down(c,denom)-1};
    }
};

void certify() {
    Sum total[2*n];
    I tail = continuation(0,S).first;
    for (auto [zz,pz] : normal) for (auto [gg,pg] : normal) {
        I z = atom(zz), x = (z+atom(gg))*half;
        auto p = offers(z, 1,0,0,x), m = offers(z,-1,0,0,x);
        auto u = offers(z, 1,1,x,z-x), v = offers(z,-1,1,x,z-x);
        I start = continuation(z,0).first;
        I middle = continuation(z-x,root.lo).first;
        Poly l = lower(1-theta,t,theta*z*z+start-t*t/12-alpha);
        Poly r = lower(half-theta,z+2*t,half*z*z+tail+theta-2*t*t/3-2*alpha);
        I h = 1+half;
        Poly center = lower(1/h-theta,2*x/h+t*h,
            x*x/h+t*(z-h*x)-t*t*h*h*h/12-alpha*h+theta*((z-x)*(z-x)+half)+middle);
        for (int j=-n;j<n;j++) {
            Choice base{l.eval(j),S,l};
            for (auto f : {r,center}) if (f.eval(j)>base.key) base = {f.eval(j),S,f};
            auto a = combine(choose(p,j,1,base),choose(m,j,-1,base),base);
            auto b = combine(choose(u,j,1,base),choose(v,j,-1,base),base);
            Sum local;
            for (const auto& c : combine(a,b,base)) local.add(c.p,c.f);
            total[j+n].add(Big(pz)*pg,local.mean(S));
        }
    }
    for (const auto& row : total) {
        auto f = row.mean(Big(S)*S);
        cout << f.a << ' ' << f.b << ' ' << f.c << '\n';
    }
}

int main() {
    cin.exceptions(ios::failbit | ios::badbit);
    int m,k;
    Z scale;
    cin >> scale >> m >> k;
    assert(scale==S);
    normal.resize(m);
    tilts.resize(k);
    for (auto& v : normal) cin >> v.g >> v.p;
    for (auto& tilt : tilts) {
        tilt.b = readI();
        int count;
        cin >> count;
        tilt.cells.resize(count);
        for (auto& c : tilt.cells) {
            cin >> c.mass;
            c.low=readI(); c.m=readI(); c.p=readI();
            c.vm=readI(); c.vu=readI(); c.mu=readI();
            cin >> c.sigma[0] >> c.sigma[1];
        }
    }
    root=readI(); t=readI(); alpha=readI(); theta=readI();
    for (auto& v : w) cin >> v;
    for (int i=0;i<2*n;i++) slopes[i]=(w[i+1]-w[i])*rate;
    assert(is_sorted(slopes,slopes+2*n));
    assert(slopes[0]>=-20*S && slopes[2*n-1]<=20*S);
    certify();
}
