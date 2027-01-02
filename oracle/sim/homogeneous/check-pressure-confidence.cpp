// Replay the upper pressure confidence bound. Use the accompanying Python driver.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>

namespace {
using I = int64_t;
using std::array;
constexpr I unit=I(1)<<28, width=I(1)<<40, temp=20;
constexpr int size=24*1024, bins=322;
array<I,size+1> table;
array<I,33> penalty;
array<I,bins> cumulative, mean;
array<int,bins> bits;
void check(bool ok) { if(!ok) throw std::runtime_error("pressure check failed"); }

struct Stream {
    std::ifstream in;
    unsigned word=0, left=0;
    I count=0;
    explicit Stream(const char* name) : in(name,std::ios::binary) { check(in.good()); }
    int next() {
        if(!left) {
            int c=in.get();
            check(c>=0);
            word=unsigned(c);
            left=8;
        }
        ++count;
        return (word>>--left)&1;
    }
    int radius() {
        // Read only as many bits as are needed to locate the class.
        I low=0,high=width;
        int a=0,b=bins-1;
        while(a<b) {
            int mid=(a+b)/2;
            while(low<cumulative[mid] && high>cumulative[mid]) {
                check(high-low>=2);
                I half=(low+high)/2;
                if(next())low=half; else high=half;
            }
            if(low>=cumulative[mid])a=mid+1; else b=mid;
        }
        check((!a || low>=cumulative[a-1]) && high<=cumulative[a]);
        return a;
    }
};

I add(I a,I b) {
    I gap=std::max(a,b)-std::min(a,b);
    I index=std::min<I>(size,temp*gap/(unit/1024));
    return std::max(a,b)+table[index];
}

I score(Stream& source,int n) {
    check(n>=64 && n<=6000000);
    array<I,33> drop{},increment{},value{};
    I charge=0, answer=0;
    for(int i=0;i<n;i++) {
        int k=source.radius();
        if(k>=320)charge+=10*unit;
        int num=0;
        for(int j=0;j<bits[k];j++)num=2*num+source.next();
        int den=2<<bits[k];
        I d=mean[k]*(2*num+1)/den;
        I y=mean[k]*(den-2*num-1)/den;
        drop[i%33]=d;
        increment[i%33]=y-d;
        I distance=0,area=0,best=0;
        // All starts 0..31 have an empty path. At i>=32 only actual
        // incoming edges are allowed. Sum even the starts in log scale.
        for(int q=1;q<=std::min(i,32);q++) {
            int j=(i-q)%33;
            area-=2*distance;
            distance+=increment[j];
            if(q<16)continue;
            I v=value[j]+area+q*(distance+drop[j]+d)-penalty[q];
            best=(i>=32 && q==16) ? v : add(best,v);
        }
        value[i%33]=best;
        if(i>=n-32)answer=(i==n-32) ? best : add(answer,best);
    }
    std::fprintf(stderr,"Bits used %lld, tail or residual cells %lld\n",
                 (long long)source.count,(long long)(charge/(10*unit)));
    return answer+charge+I(128)*n;
}
}

int main(int argc,char** argv) {
    check(argc==3);
    for(int i=0;i<bins;i++) {
        std::cin>>cumulative[i]>>bits[i]>>mean[i];
        check((i==0 || cumulative[i]>cumulative[i-1]) && bits[i]>=0 && bits[i]<=10);
        check(mean[i]>=0 && mean[i]<unit);
    }
    check(cumulative.back()==width);
    for(int q=16;q<=32;q++)std::cin>>penalty[q];
    for(auto& v:table)std::cin>>v;
    check(std::cin.good());
    Stream stream(argv[1]);
    std::cout<<score(stream,std::stoi(argv[2]))<<"\n";
}
