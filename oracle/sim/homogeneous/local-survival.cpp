// Pilot for the multiplicity bound with overlapping comparisons in knot-noise.md.
// g++ -O3 -std=c++17 local-survival.cpp -o local-survival
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdio>
#include <random>
#include <stdexcept>
#include <string>
#include <utility>

namespace {
using std::array;
constexpr double h=19./160;
constexpr int m=16, width=32;
constexpr array<int,9> orders{11,13,15,17,19,21,23,25,27};
constexpr int limit=m*(orders.back()-1);
constexpr int count=orders.size();
constexpr double neg=-1e100;
using Costs=array<double,limit>;
using Paths=array<array<int,limit>,width>;
using Hist=array<int,width+1>;
using Hits=array<int,limit>;
constexpr array<int,4> regions(int w){return {width,96,160,w};}
void check(bool ok){if(!ok) throw std::runtime_error("survivor check failed");}
double cost(int q){return q*q*q*h*h*h/6;}

template<size_t N>
void draw_cells(std::mt19937_64& engine,array<double,N>& D,array<double,N>& Y,
                array<double,N>& W,array<double,N>& prefix){
    constexpr int limit=N;
    std::normal_distribution<double> norm;
    std::uniform_real_distribution<double> uniform;
    double w=0,total=0;
    for(int j=0;j<limit;j++){
        double u=norm(engine),r=std::sqrt(u*u-2*std::log1p(-uniform(engine)));
        D[j]=std::sqrt(h)*(r-u)/2;
        Y[j]=std::sqrt(h)*(r+u)/2;
        W[j]=w-D[j];prefix[j]=total+=2*h*w;
        w+=Y[j]-D[j];
    }
}

template<size_t N>
void solve(int start,array<double,N>& score,int* pred,
           const array<double,N>& D,const array<double,N>& Y,
           const array<double,N>& W,const array<double,N>& prefix,bool verify){
    constexpr int limit=N;
    score[start]=0;
    for(int j=start+1;j<limit;j++){
        double best=neg;
        int at=-1;
        for(int q=m;q<=std::min(j-start,width);q++){
            int i=j-q;
            if(score[i]==neg)continue;
            double value=score[i]-cost(q)-q*h*(W[i]+W[j]);
            if(value>best){best=value;at=i;}
        }
        if(pred)pred[j]=at;
        score[j]=best;
    }
    if(!verify)return;
    // Independent computation using the centred edge contributions.
    array<double,N> alt;
    alt.fill(neg);alt[start]=0;
    for(int i=start;i<limit;i++)if(alt[i]!=neg){
        for(int q=m;q<=width&&i+q<limit;q++){
            double gain=q*h*(Y[i]+D[i+q])-cost(q);
            for(int t=1;t<q;t++)gain+=h*(q-2*t)*(Y[i+t]-D[i+t]);
            alt[i+q]=std::max(alt[i+q],alt[i]+gain);
        }
    }
    for(int j=start+m;j<limit;j++)check(std::abs(alt[j]-score[j]-prefix[j]+prefix[start])<1e-8);
}

// Two starting sites, same cells. The centred optimum from i to j is
// raw[j] + prefix[j] - prefix[i]. Subtract on the same terminal site.
void increments(bool verify,bool pilot=false){
    constexpr int offset=64, last=944, first=offset+m;
    const int samples=pilot ? (1<<18) : (1<<19);
    constexpr double length=offset*h;
    std::mt19937_64 engine(pilot ? 23815267ULL : 9467932857ULL);
    std::array<double,last+1> raw0{},raw1{},lows{},prefix{},drops{},rises{};
    double sum=0,squares=0,spread=0;
    int wide=0;
    double upper_log=0,lower_log=0;
    for(int draw=0;draw<(verify?8:samples);draw++){
        draw_cells(engine,drops,rises,lows,prefix);
        solve(0,raw0,nullptr,drops,rises,lows,prefix,verify);
        solve(offset,raw1,nullptr,drops,rises,lows,prefix,verify);
        auto value=[&](int j){
            return (raw0[j]-raw1[j]+prefix[offset]-prefix[0])/length;
        };
        auto bounds=[&](int end){
            double lo=value(end),hi=lo;
            for(int j=end-width+1;j<end;j++){
                lo=std::min(lo,value(j));
                hi=std::max(hi,value(j));
            }
            return std::pair<double,double>{lo,hi};
        };
        auto [lo,hi]=bounds(last);
        if(verify){
            auto [lower,upper]=bounds(first+width-1);
            for(int j=first+width;j<=last;j++)
                check(value(j)>=lower-1e-8&&value(j)<=upper+1e-8);
        }
        // Test the two one-sided nulls using the whole terminal strip.
        upper_log+=std::log1p(.04*(.849999-std::min(hi,16.)));
        lower_log+=std::log1p(.04*(-.835001-std::min(-lo,16.)));
        double x=value(last);
        sum+=x;
        squares+=x*x;
        spread+=hi-lo;
        wide+=hi-lo>1e-8;
    }
    if(!verify&&!pilot)std::printf("upper_log %.8f lower_log %.8f\n",upper_log,lower_log);
    if(!verify)std::printf("draws %d mean %.9f SE %.9f mean_spread %.12g wide %d\n",
        samples,sum/samples,std::sqrt((squares-sum*sum/samples)/samples/(samples-1)),
        spread/samples,wide);
}

struct Trial {
    Costs D{},Y{},W{},prefix{};
    Paths pred{};

    void paths(bool verify){
        for(int start=0;start<width;start++){
            Costs score;
            solve(start,score,pred[start].data(),D,Y,W,prefix,verify);
        }
    }

    // Count visits of optimal paths between all pairs of boundary sites.
    Hits visits(int w)const{
        Hits hits{};
        for(int i=0;i<width;i++)for(int end=w-width;end<w;end++){
            for(int j=end;;j=pred[i][j]){
                hits[j]++;
                if(j==i)break;
                check(pred[i][j]>=i&&pred[i][j]<j);
            }
        }
        return hits;
    }

    // Use a single common marker if possible. Otherwise take all visited
    // sites in a length-32 window with the fewest distinct visited sites.
    static int markers(const Hits& hits,int left,int right,bool verify){
        int live=0,best=width;
        for(int j=left;j<right;j++){
            if(hits[j]==width*width)return 1;
            live+=hits[j]>0;
            if(j>=left+width)live-=hits[j-width]>0;
            if(j>=left+width-1)best=std::min(best,live);
        }
        if(verify){
            // Compare the sliding count with direct enumeration of the windows.
            int ref=width;
            for(int a=left;a+width<=right;a++){
                int total=0;
                for(int j=a;j<a+width;j++)total+=hits[j]>0;
                ref=std::min(ref,total);
            }
            check(best==ref);
        }
        return best;
    }

};

void run(int samples,bool verify){
    std::mt19937_64 engine(17441023);
    array<array<Hist,count>,regions(limit).size()> hist{};
    for(int i=0;i<samples;i++){
        Trial t;
        draw_cells(engine,t.D,t.Y,t.W,t.prefix);
        t.paths(verify);
        for(int r=0;r<count;r++){
            int w=m*(orders[r]-1);
            Hits hits=t.visits(w);
            int previous=width;
            for(size_t j=0;j<hist.size();j++){
                int span=regions(w)[j];
                int n=t.markers(hits,(w-span)/2,(w+span)/2,verify);
                check(1<=n&&n<=previous);
                hist[j][r][n]++;
                previous=n;
            }
        }
    }
    if(verify){std::puts("Survivor centre checks passed");return;}
    for(size_t region=0;region<hist.size();region++)for(int r=0;r<count;r++){
        int w=m*(orders[r]-1);
        int span=regions(w)[region];
        const Hist& counts=hist[region][r];
        double second=0;
        std::printf("k %d W %d r %d samples %d",(w+span)/m-1,w,span,samples);
        for(int j=1;j<=width;j++)if(counts[j]){
            std::printf(" %d:%d",j,counts[j]);
            second+=j*j*counts[j];
        }
        second/=samples;
        std::printf(" second %.6f gap %.6f\n",second,std::sqrt(684*h*std::log(second)/w));
    }
}
}
int main(int argc,char** argv){
    if(argc==1)run(16384,false);
    else if(argc==2&&std::string(argv[1])=="--check"){increments(true);run(32,true);}
    else if(argc==2&&std::string(argv[1])=="--increments")increments(false);
    else if(argc==2&&std::string(argv[1])=="--pilot")increments(false,true);
    else return 2;
}
