// Integer lower score. Run the accompanying Python driver.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>

namespace {
using I=int64_t;
using std::array;
constexpr int n=16384;
constexpr I K=19*19*19*8;
constexpr I missing=-(I(1)<<60);
struct Angle { I sine, phase, square; };
struct Cut { I rank, phase, square, drop, rise, value; };
array<Angle,1024> angles;
array<I,2048> ray;

void check(bool b) {
    if(!b)throw std::runtime_error("lower score check failed");
}

// The high two fields select Rayleigh classes for the drop and rise.
Cut cut(uint32_t word,int i) {
    int k=word&1023;
    auto t=angles[k];
    I d=t.sine*ray[(word>>10)&2047]>>36;
    I y=angles[1023-k].sine*ray[word>>21]>>36;
    if(!i)return {-1,0,0,0,y-d,0};
    return {k,t.phase,t.square,d,y,missing};
}

I score(const array<uint32_t,n>& path) {
    array<Cut,34> ring{};
    ring[0]=cut(path[0],0);
    for(int i=1;i<=n;i++){
        Cut end=i==n ? Cut{-1,0,0,0,0,missing} : cut(path[i],i);
        // Before edge q, exclude both endpoints. The weights are ages.
        I sum=0,weighted=0;
        for(I q=1;q<=std::min<I>(i,33);q++){
            const auto& start=ring[(i-q)%34];
            if(q>=16 && (q>16 || start.rank<end.rank) && start.value!=missing){
                // Maximise the conditional quadratic. The denominator
                // rounds up and the absolute numerator rounds down.
                I m=sum+start.rise-end.drop;
                I a=q*K+end.phase-start.phase+1;
                I b=q*q*K+2*q*end.phase+end.square-start.square+2*m;
                I c=2*q*end.drop-2*weighted-(q*q*q*K+2)/3
                    -q*q*end.phase-q*end.square;
                I gain=std::max<I>(0,std::abs(b)-6*q-5);
                I value=start.value+c-3*q*q-q+gain*gain/(4*a);
                end.value=std::max(end.value,value);
            }
            sum+=start.rise-start.drop;
            weighted+=sum;
        }
        ring[i%34]=end;
    }
    return ring[n%34].value;
}

uint32_t read(std::ifstream& in,int bytes){
    uint32_t x=0;
    for(int i=0;i<bytes;i++){
        int b=in.get();
        check(b>=0);
        x=(x<<8)|uint32_t(b);
    }
    return x;
}

I batch(std::ifstream& in,int size) {
    array<uint32_t,n> path;
    array<uint32_t,n+1> mask;
    for(auto& x:path)x=read(in,4);
    for(int i=0;i<n;i++)mask[i]=read(in,4);
    mask[n]=read(in,2)<<16;
    I sum=score(path);
    for(int j=1;j<size;j++){
        // Consecutive Gray labels differ at just this shift.
        int shift=__builtin_ctz(unsigned(j));
        for(int i=0;i<n;i++)
            path[i]^=uint32_t((uint64_t(mask[i])<<32 | mask[i+1])>>(32-shift));
        sum+=score(path);
    }
    return sum;
}
}

int main(int argc,char** argv) {
    check(argc==4);
    for(auto& t:angles){
        std::cin>>t.sine>>t.phase>>t.square;
        check(0<=t.sine && t.sine<=(I(1)<<25));
        check(0<=t.square && t.square<=t.phase && t.phase<=K);
    }
    for(I& x:ray){
        std::cin>>x;
        check(0<x && x<=(I(6705000)<<11));
    }
    check(std::cin.good());
    int batches=std::stoi(argv[2]),size=std::stoi(argv[3]);
    check(size>0 && size<=65536);
    std::ifstream in(argv[1],std::ios::binary);
    for(int j=0;j<batches;j++)std::cout<<batch(in,size)<<std::endl;
    check(in.get()<0);
}
