// Pilot for the multiplicity bound with overlapping comparisons in knot-noise.md.
// g++ -O3 -std=c++17 local-survival.cpp -o local-survival
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdio>
#include <random>
#include <stdexcept>
#include <string>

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

struct Trial {
    Costs D{},Y{},W{},prefix{};
    Paths pred{};

    void draw(std::mt19937_64& engine){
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

    void paths(bool verify){
        for(int start=0;start<width;start++){
            Costs score;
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
                pred[start][j]=at;
                score[j]=best;
            }
            if(!verify)continue;
            // Independent computation using the centred edge contributions.
            Costs alt;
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
        t.draw(engine);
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
    else if(argc==2&&std::string(argv[1])=="--check")run(32,true);
    else return 2;
}
