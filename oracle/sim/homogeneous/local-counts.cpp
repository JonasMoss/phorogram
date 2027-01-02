// Simulated bounds on the fixed-count matrix and span sum at z=.872. See knot-noise.md.
// g++ -O3 -std=c++17 local-counts.cpp -o local-counts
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
using std::array;
using std::min;
using std::max;
using std::exp;
using std::log;
using std::vector;
constexpr double h=19./160, z=.872, inf=std::numeric_limits<double>::infinity();
constexpr int prices=9, mid=prices/2, spanStep=64, gaps=48;
constexpr double spacing=.15625;
double reward(int j){return (j-mid)*spacing;}
double cost(int q){return q*q*q*h*h*h/6;}
void require(bool b){if(!b)throw std::runtime_error("count simulation check failed");}
using Sizes=array<int,9>;
constexpr Sizes sizes{3072,3584,4096,4352,4608,4864,5120,5632,6144};
constexpr Sizes spanSizes{2048,2304,2560,2816,3072,3328,3584,3840,4096};
using Price=array<double,17>;
using Menu=array<Price,3>;
Menu menu(double v){
    constexpr int steps[]={1,2,3,3,4,5,5,6,7,7,8,8,9,10,11,11};
    Menu m{};
    for(int i=1;i<17;i++){
        m[1][i]=i*h*.23;
        m[2][i]=m[2][i-1]+steps[i-1]*h*std::sqrt(h/v)/4;
    }
    return m;
}
struct Result{double low=-inf,high=inf;};
struct Item{
    array<double,prices> value;
    array<int,prices> count{};
    double w=0,area=0,y=0;
    Item(){value.fill(-inf);}
};
using Loss=array<array<float,gaps>,prices-1>;
struct Path{
    array<Item,33> site;
    array<Loss,33> cache{};
    double w=0,area=0,initial=0,guide=0;

    void push(int s,double d,double y){
        auto& x=site[s%33];
        x.w=w-d;x.y=y;
        x.area=area+=2*w;
        w+=y-d;
        if(!s){
            x.value.fill(0);initial=d;
            for(auto& row:cache[0]){row.fill(inf);row[0]=0;}
            return;
        }
        if(s<16)return;
        x.value.fill(-inf);
        array<int,prices> winner{};
        for(int q=16;q<=min(s,32);q++){
            int from=(s-q)%33;
            const auto& t=site[from];
            double edge=x.area-t.area-q*(x.w+t.w)-cost(q);
            for(int j=0;j<prices;j++){
                double val=t.value[j]+edge;
                if(val>x.value[j]){x.value[j]=val;winner[j]=from;}
            }
        }
        for(int j=0;j<prices;j++){
            x.value[j]+=reward(j);
            x.count[j]=site[winner[j]].count[j]+1;
            if(j){
                int g=x.count[j]-x.count[j-1];
                require(g>=0);
                auto& loss=cache[s%33][j-1];
                loss=cache[winner[j]][j-1];
                if(g<gaps){
                    float v=x.value[j]-x.value[j-1]-spacing*x.count[j-1];
                    loss[g]=min(loss[g],v);
                }
            }
        }
    }

    Result interval(int s,int n) const {
        auto& x=site[s%33];
        Result out;
        for(int j=0;j<prices;j++){
            double v=x.value[j]-reward(j)*n;
            out.high=min(out.high,v);
            int g=x.count[j]-n;
            if(!g)out.low=max(out.low,v);
            if(j && g>=0 && g<gaps)
                out.low=max(out.low,v-cache[s%33][j-1][g]);
        }
        return out;
    }
    // All possible final durations compete at the same span. The
    // incoming duration may be optimised separately on the first drop.
    array<Result,3> scalar(int s,int k,double d,const Menu& prices) const {
        array<Result,3> out;
        for(auto& b:out)b.high=-inf;
        auto& end=site[s%33];
        for(int q=16;q<=32;q++){
            int from=s-q;
            if(from<16*(k-1) || from>32*(k-1))continue;
            auto& a=site[from%33];
            Result prefix=interval(from,k-1);
            double edge=end.area-a.area-q*(end.w+d+a.w)-cost(q);
            for(int j=0;j<3;j++){
                double last=edge+prices[j][q-16];
                out[j].low=max(out[j].low,prefix.low+last);
                out[j].high=max(out[j].high,prefix.high+last);
            }
        }
        for(int j=0;j<3;j++){
            double income=-inf;
            for(int p=16;p<=32;p++)
                income=max(income,p*initial-prices[j][p-16]);
            out[j].low+=income;
            out[j].high+=income;
        }
        return out;
    }
    double priority(int s,double beta) const {
        double best=-inf;
        for(int j=0;j<16;j++){
            const auto& a=site[(s-j)%33];
            best=max(best,a.value[mid]+20*a.y+.9*h*j);
        }
        return beta*(best+21*initial);
    }
};

using Vec=array<double,17>;
using Mat=array<Vec,17>;
struct Data{ Mat low{},high{}; array<double,3> scalarLow{},scalarHigh{}; };
using Batch=array<Data,sizes.size()>;

double root(const Mat& A){
    Vec u;
    u.fill(1);
    if(!A[0][0])return 0;
    for(int k=0;k<50;k++){
        Vec x{};
        double lo=inf,hi=0;
        for(int i=0;i<17;i++){
            for(int j=0;j<17;j++)x[i]+=A[i][j]*u[j];
            lo=min(lo,x[i]/u[i]);hi=max(hi,x[i]/u[i]);
        }
        require(lo>0 && std::isfinite(hi));
        if(hi<lo*(1+1e-12))return hi;
        for(int i=0;i<17;i++)u[i]=x[i]/x[0];
    }
    throw std::runtime_error("Perron iteration failed");
}

Batch sample(double beta,double v,int N,uint64_t seed,bool scalar){
    const auto& counts=scalar?spanSizes:sizes;
    Menu prices=menu(v);
    Batch out{};
    std::mt19937_64 rng(seed);
    std::normal_distribution<> gaussian;
    std::uniform_real_distribution<> uniform;
    const int offset=rng()%spanStep;
    const double ell=1.5*(v-1-log(v)),scale=h*std::sqrt(h/v);
    const double rate=ell-beta*h*z;
    Vec final;
    for(int j=0;j<17;j++){
        int q=j+16;
        double c=h*h*h*q*(q-1)*(q-2)/6;
        final[j]=exp(q*rate-ell-beta*cost(q)+beta*beta*c/v);
    }
    vector<Path> paths(N);
    vector<double> cum(N);
    vector<int> offspring(N);
    double lw=-log(N);
    int last=32*(counts.back()-(scalar?0:1));
    for(int start=0;start<=last;start+=128){
        for(int i=0;i<N;i++){
            auto& p=paths[i];
            for(int s=start;s<start+128 && s<=last;s++){
                double u=gaussian(rng),l=std::sqrt(u*u-2*std::log1p(-uniform(rng)));
                p.push(s,scale*(l-u)/2,scale*(l+u)/2);
                if(s<16*(counts.front()-1) || (s+offset+17*i)%spanStep)continue;
                if(scalar){
                    double base=lw-p.guide+s*rate+log(spanStep);
                    for(size_t k=0;k<counts.size();k++){
                        if(s<16*counts[k] || s>32*counts[k])continue;
                        auto b=p.scalar(s,counts[k],scale*(l-u)/2,prices);
                        for(int j=0;j<3;j++){
                            require(b[j].low<=b[j].high+1e-3);
                            out[k].scalarLow[j]+=exp(base+beta*b[j].low);
                            out[k].scalarHigh[j]+=exp(base+beta*b[j].high);
                        }
                    }
                    continue;
                }
                const auto& cell=p.site[s%33];
                for(size_t k=0;k<sizes.size();k++){
                    int n=sizes[k]-1;
                    if(s<16*n || s>32*n)continue;
                    auto bounds=p.interval(s,n);
                    require(bounds.low<=bounds.high+1e-3);
                    double base=lw-p.guide+s*rate+ell+log(spanStep);
                    double low=exp(base+beta*bounds.low),high=exp(base+beta*bounds.high);
                    Vec tail;
                    for(int b=0;b<17;b++)tail[b]=final[b]*exp(beta*(16+b)*cell.y);
                    auto& a=out[k];
                    for(int j=0;j<17;j++){
                        double pre=exp(beta*(16+j)*p.initial);
                        for(int b=0;b<17;b++){
                            a.low[j][b]+=low*pre*tail[b];
                            a.high[j][b]+=high*pre*tail[b];
                        }
                    }
                }
            }
        }
        if(start+128>last)break;
        double total=0;
        for(int i=0;i<N;i++){
            auto& p=paths[i];
            double next=p.priority(start+127,beta);
            cum[i]=total+=exp(next-p.guide);
            p.guide=next;
        }
        lw+=log(total/N);
        std::fill(offspring.begin(),offspring.end(),0);
        int j=0;
        double r=uniform(rng);
        for(int i=0;i<N;i++){
            while(j<N-1 && (r+i)*total/N>=cum[j])++j;
            offspring[j]++;
        }
        int slot=0;
        for(int i=0;i<N;i++)for(int c=1;c<offspring[i];c++){
            while(slot<N && offspring[slot])slot++;
            require(slot<N);
            paths[slot++]=paths[i];
        }
    }
    return out;
}


void check(){
    std::mt19937_64 rng(9563124);
    std::normal_distribution<> gauss;
    constexpr int L=2048;
    int exactCases=0,spanCases=0;
    Menu prices=menu(1.005);
    for(int k=0;k<8;k++){
        vector<double> d(L),y(L);
        Path p{};
        vector<array<double,L>> v(L/16+1);
        for(auto& z:v)z.fill(-inf);
        v[0][0]=0;
        for(int s=0;s<L;s++){
            double x=gauss(rng), l=std::sqrt(x*x+std::pow(gauss(rng),2)+std::pow(gauss(rng),2));
            d[s]=.02*(l-x);y[s]=.02*(l+x);
            p.push(s,d[s],y[s]);
            for(int q=16;q<=min(32,s);q++){
                double edge=q*(y[s-q]+d[s])-cost(q);
                for(int i=1;i<q;i++)edge+=(q-2*i)*(y[s-q+i]-d[s-q+i]);
                for(int n=1;n<=s/16;n++)v[n][s]=max(v[n][s],v[n-1][s-q]+edge);
            }
            for(int n=(s+31)/32;n<=s/16;n++){
                auto x=p.interval(s,n);
                require(x.low<v[n][s]+1e-4 && v[n][s]<x.high+1e-6);
                if(std::abs(x.high-x.low)<1e-8)exactCases++;
                if(n && s%11==0){
                    auto b=p.scalar(s,n,d[s],prices);
                    for(int j=0;j<3;j++){
                        double ref=-inf,initial=-inf;
                        for(int q=16;q<=32;q++){
                            initial=max(initial,q*d[0]-prices[j][q-16]);
                            if(s<q)continue;
                            double r=v[n-1][s-q]+q*y[s-q]+prices[j][q-16]-cost(q);
                            for(int t=1;t<q;t++)r+=(q-2*t)*(y[s-q+t]-d[s-q+t]);
                            ref=max(ref,r);
                        }
                        require(b[j].low<ref+initial+1e-4 && ref+initial<b[j].high+1e-6);
                        spanCases++;
                    }
                }
            }
        }
    }
    require(exactCases>L && spanCases>L);
    std::printf("Checked %d priced spans\n",spanCases);
    std::printf("Count bounds passed at %d exact matches\n",exactCases);
}

void report(int N,int runs,double beta,double v,uint64_t seed,bool scalar=false){
    std::printf("particles %d batches %d beta %.6f v %.6f seed %llu\n",
                N,runs,beta,v,(unsigned long long)seed);
    vector<Batch> results;
    for(int i=0;i<runs;i++){
        results.push_back(sample(beta,v,N,seed+i,scalar));
        std::fprintf(stderr,"batch %d done\n",i+1);
    }
    for(size_t k=0;k<sizes.size();k++){
        if(scalar){
            for(int j=0;j<3;j++){
                std::printf("k %d prices %d",spanSizes[k],j);
                for(bool upper:{false,true}){
                    double sum=0,squares=0,peak=0;
                    for(auto& batch:results){
                        double x=upper?batch[k].scalarHigh[j]:batch[k].scalarLow[j];
                        sum+=x;squares+=x*x;peak=max(peak,x);
                    }
                    double avg=sum/runs;
                    double se=std::sqrt(max(0.,squares/runs-avg*avg)/(runs-1));
                    std::printf(" %s %.6f se %.6f peak %.4f",upper?"upper":"lower",
                                avg,se,peak/avg);
                }
                std::puts("");
            }
            continue;
        }
        std::printf("k %d",sizes[k]);
        for(bool upper:{false,true}){
            Mat a{};
            auto matrix=[&](int b)->const Mat&{
                return upper?results[b][k].high:results[b][k].low;
            };
            for(int b=0;b<runs;b++)for(int i=0;i<17;i++)for(int j=0;j<17;j++)
                a[i][j]+=matrix(b)[i][j]/runs;
            double total=0,second=0,worst=0;
            for(int b=0;b<runs;b++){
                Mat skip{};
                for(int i=0;i<17;i++)for(int j=0;j<17;j++)
                    skip[i][j]=(runs*a[i][j]-matrix(b)[i][j])/(runs-1);
                double x=root(skip);
                total+=x/runs;second+=x*x/runs;
                worst=max(worst,root(matrix(b)));
            }
            double avg=root(a);
            std::printf(" %s %.6f se %.6f peak %.4f",upper?"upper":"lower",
                        avg,std::sqrt((runs-1)*max(0.,second-total*total)),worst/avg);
        }
        std::puts("");
    }
}
}

int main(int argc,char** argv){
    if(argc==1)report(192,18,.065,1.005,70162311);
    else if(argc==2 && std::string(argv[1])=="--check")check();
    else if(argc==2 && std::string(argv[1])=="--small")report(32,4,.065,1.005,7856119);
    else if(argc==2 && std::string(argv[1])=="--span")report(128,12,.065,1.005,84491913,true);
    else return 2;
}
