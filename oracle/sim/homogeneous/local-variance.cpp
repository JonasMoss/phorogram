// Sample the complete upper score and the radial control on the same cells.
// c++ -std=c++17 -O3 local-variance.cpp -o local-variance
// ./local-variance --check
// ./local-variance
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <limits>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
constexpr double h = 19.0 / 160;
constexpr int m = 16;
constexpr double inf = std::numeric_limits<double>::infinity();
constexpr std::array<int,4> horizons{256,1024,4096,16384};
struct Observation { double g, r, cost, bins; };
using Samples = std::array<std::vector<Observation>,horizons.size()>;
struct Random {
    std::mt19937_64 rng{1732050808};
    double uniform() {return ((rng()>>12)+0.5)/4503599627370496.;}
};
double cost(int q) { const double d=q*h; return d*d*d/6; }
void require(bool b) { if(!b) throw std::runtime_error("block variance check failed"); }

void path(Random& rng, Samples& out, bool check) {
    const int n = check ? horizons.front() : horizons.back();
    std::array<double,2*m+1> heights{},best{},cubic{},bins{};
    best.fill(-inf);
    std::vector<double> drops, rises, direct;
    double level=0, shift=0, radial=0;
    size_t index=0;
    for(int j=0; j<=n; ++j) {
        // Z standard normal and L^2-Z^2 independent chi-square with two degrees.
        const double z = std::sqrt(-2*std::log(rng.uniform())) *
                         std::cos(2*std::acos(-1.)*rng.uniform());
        const double l = std::sqrt(z*z-2*std::log(rng.uniform()));
        const double drop = std::sqrt(h)*(l-z)/2;
        const double rise = std::sqrt(h)*(l+z)/2;
        const int cur=j%(2*m+1);
        heights[cur]=level-drop;
        best[cur]=j ? -inf : 0;
        if(j) shift+=2*h*level;
        for(int q=m; q<=std::min(j,2*m); ++q) {
            const int prev=(j-q)%(2*m+1);
            const double candidate=best[prev]-q*h*(heights[cur]+heights[prev])-cost(q);
            if(candidate>best[cur]) {
                best[cur]=candidate;
                cubic[cur]=cubic[prev]+cost(q);
                bins[cur]=bins[prev]+1;
            }
        }
        if(check) {
            drops.push_back(drop);
            rises.push_back(rise);
            double x = j ? -inf : 0;
            for(int q=m; q<=std::min(j,2*m); ++q) {
                double y=direct[j-q]-cost(q)+h*q*(rises[j-q]+drops[j]);
                for(int a=1; a<q; ++a)
                    y+=h*(q-2*a)*(rises[j-q+a]-drops[j-q+a]);
                x=std::max(x,y);
            }
            direct.push_back(x);
            require((x==-inf && best[cur]==-inf) || std::abs(x-best[cur]-shift)<1e-8);
        }
        if(j==horizons[index]) {
            out[index].push_back({best[cur]+shift,radial,cubic[cur],bins[cur]});
            ++index;
        }
        level+=rise-drop;
        radial+=(3-l*l)/2;
    }
}

// Paired differences in the optimal count. Use one stream for all charges.
void response(bool check) {
    constexpr std::array<double,6> prices{-.2,-.05,-.01,.01,.05,.2};
    Random rng;
    rng.rng.seed(731249573);
    struct Acc { double x=0, xx=0; };
    std::array<std::array<Acc,3>,horizons.size()> obs{};
    const int trials=check?12:4096;
    for(int trial=0;trial<trials;trial++){
        std::array<double,33> heights{};
        std::array<std::array<double,6>,33> best{};
        std::array<std::array<int,6>,33> count{};
        double w=0;
        size_t at=0;
        for(int j=0;j<=(check?horizons.front():horizons.back());j++){
            const double z=std::sqrt(-2*std::log(rng.uniform())) *
                           std::cos(2*std::acos(-1.)*rng.uniform());
            const double l=std::sqrt(z*z-2*std::log(rng.uniform()));
            int here=j%33;
            heights[here]=w-std::sqrt(h)*(l-z)/2;
            w+=std::sqrt(h)*z;
            if(!j)continue;
            best[here].fill(-inf);
            for(int q=16;q<=std::min(j,32);q++){
                int prev=(j-q)%33;
                double term=-q*h*(heights[prev]+heights[here])-cost(q);
                for(size_t i=0;i<prices.size();i++){
                    double v=best[prev][i]+term-prices[i];
                    if(v>best[here][i]){
                        best[here][i]=v;
                        count[here][i]=count[prev][i]+1;
                    }
                }
            }
            if(j!=horizons[at])continue;
            for(int i=0;i<5;i++)require(count[here][i]>=count[here][i+1]);
            for(int i=0;i<3;i++){
                double slope=(count[here][i]-count[here][5-i])/(-2*j*prices[i]);
                obs[at][i].x+=slope;
                obs[at][i].xx+=slope*slope;
            }
            ++at;
        }
    }
    if(check)return;
    std::puts("sites,step,trials,count_response,se");
    for(size_t j=0;j<horizons.size();j++)for(int i=0;i<3;i++){
        auto v=obs[j][i];
        const double mean=v.x/trials;
        const double se=std::sqrt((v.xx/trials-mean*mean)/(trials-1));
        std::printf("%d,%.2f,%d,%.8f,%.8f\n",horizons[j],-prices[i],trials,mean,se);
    }
}

void report(int n,const std::vector<Observation>& x) {
    const double count=x.size();
    double g=0,r=0,c=0,mass=0;
    for(auto item:x) {g+=item.g; r+=item.r; c+=item.cost; mass+=item.bins;}
    g/=count; r/=count; c/=count;
    const double nu=mass/(count*n);
    double vg=0,vr=0,cov=0;
    for(auto item:x) {
        vg+=(item.g-g)*(item.g-g);
        vr+=(item.r-r)*(item.r-r);
        cov+=(item.g-g)*(item.r-r);
    }
    const double scale=(count-1)*n;
    vg/=scale; vr/=scale; cov/=scale;
    const double residual=vg-cov*cov/vr;
    const double coefficient=std::sqrt(2*std::log(408.)*residual)/h;
    double spread=0, spread_count=0;
    for(auto item:x) {
        const double a=(item.g-g)-cov/vr*(item.r-r);
        spread+=std::pow(a*a/n-residual,2);
        spread_count+=std::pow((a*a/n-residual)/residual+(item.bins/n-nu)/nu,2);
    }
    const double se=coefficient*std::sqrt(spread)/(2*residual*count);
    const double leading=std::sqrt(1.5*nu*residual)/h;
    const double se_count=leading*std::sqrt(spread_count)/(2*count);
    std::printf("%d,%zu,%.7f,%.7f,%.7f,%.7f,%.7f,%.7f,%.7f,%.7f,%.7f,%.7f,%.7f,%.7f,%.7f\n",
                n,x.size(),g/(n*h),std::sqrt(vg/(count*n))/h,vg,vr,cov,
                -(g+c)/(2*n),residual,coefficient,se,nu,
                std::sqrt(2*std::log(32.)*residual)/h,leading,se_count);
}
}

int main(int argc,char** argv) {
    Random rng;
    Samples data;
    const bool check=argc==2 && std::string(argv[1])=="--check";
    require(argc==1||check);
    for(int i=0; i<(check?100:32768); ++i) path(rng,data,check);
    if(check) { response(true); std::puts("Block variance checks passed"); return 0; }
    std::puts("n,paths,score_per_length,se,v_score,v_radial,cov,cov_check,residual,coefficient,se,count_per_site,overshoot,fixed_count,se");
    for(size_t j=0;j<horizons.size();++j) report(horizons[j],data[j]);
    response(false);
}
