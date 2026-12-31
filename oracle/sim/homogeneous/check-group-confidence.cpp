// One-sided statistical test for grouped pressure matrices.
// Run via check-group-confidence.py with assertions and overflow checks.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <random>
#include <stdexcept>
#include <vector>

namespace {
using std::array;
using std::min;
using std::max;
using std::vector;
using I = int64_t;
using Wide = __int128_t;
constexpr I B=I(1)<<30, P=I(1)<<48, dead=-(I(1)<<60);
constexpr int particles=48,batches=40,stop=73727,stride=64,alphabet=65536;
constexpr int half=3,states=2*half+1,gaps=64;
constexpr I step=5*B/16;
constexpr int first=1536,last=3071,skip=128;
constexpr double b0=.078,v0=1.006;
void check(bool b){if(!b)throw std::runtime_error("group confidence check failed");}
I floorRatio(Wide x,I y){
    check(y>0);
    Wide r=x/y-(x%y<0);
    check(r>=dead && r<=-dead);
    return I(r);
}
I logLo(I x){
    // Scale P. Truncate 2*atanh((x-2^j)/(x+2^j)).
    check(x>0 && x<=I(1)<<54);
    int j=63-__builtin_clzll(x);
    I u=I(1)<<j;
    I r=I(Wide(P)*(x-u)/(x+u));
    I sum=195103586505167LL*j,p=r;
    for(int k=1;k<40;k+=2){
        sum+=2*(p/k);
        p=I((Wide(p)*r)>>48);
        p=I((Wide(p)*r)>>48);
    }
    return sum;
}
I logHi(I x){return logLo(x)+256;}
I cubic(int q){return -floorRatio(-Wide(B)*(19*q)*(19*q)*(19*q),6*160*160*160);}
I ellLo(){
    // 1.5*(.006-log(1006/1000)), scaled by B.
    return floorRatio(3*Wide(B)*(6*P-1000*Wide(logHi(1006)-logLo(1000))),2000*P);
}
array<I,33> A{};
array<I,256> rad{},res{};
I ell,meanA,meanC;

struct Observation{I base,x,r;};
struct Evidence{
    // Floating-point choices of entropy weights only.
    vector<vector<Observation>> data;
    void add(I base,I x,I r){
        if((base+b0*x+v0*r)/B>-30)data.back().push_back({base,x,r});
    }
    struct Fit{double x=0,r=0,xx=0,xr=0,rr=0;};
    static double score(Observation o,double b,double v){
        return (o.base+b*o.x+v*o.r)/B;
    }
    Fit fit(double b,double v) const{
        Fit t;
        for(auto& block:data){
            Fit m;
            double peak=-1e100,z=0;
            for(auto o:block)peak=max(peak,score(o,b,v));
            for(auto o:block){
                double w=std::exp(score(o,b,v)-peak);
                double x=double(o.x)/B,r=double(o.r)/B;
                z+=w;m.x+=w*x;m.r+=w*r;
                m.xx+=w*x*x;m.xr+=w*x*r;m.rr+=w*r*r;
            }
            check(z>0);
            m.x/=z;m.r/=z;
            t.x+=m.x;t.r+=m.r;
            t.xx+=m.xx/z-m.x*m.x;t.xr+=m.xr/z-m.x*m.r;t.rr+=m.rr/z-m.r*m.r;
        }
        double a=1./data.size();
        return {t.x*a,t.r*a,t.xx*a,t.xr*a,t.rr*a};
    }
    I test(double b,double v) const{
        // Every bound from here on uses integer arithmetic. Weights are
        // arbitrary nonnegative integers chosen using floating point.
        I base=0,x=0,r=0;
        for(auto& block:data){
            double peak=-1e100;
            for(auto o:block)peak=max(peak,score(o,b,v));
            I sum=0;
            Wide aa=0,xx=0,rr=0,entropy=0;
            for(auto o:block){
                double t=std::exp(score(o,b,v)-peak);
                check(t>=0 && t<=1);
                I w=I(t*(I(1)<<32));
                if(!w)continue;
                sum+=w;
                aa+=Wide(w)*o.base;xx+=Wide(w)*o.x;rr+=Wide(w)*o.r;
                entropy-=Wide(w)*logHi(w);
            }
            base+=floorRatio(aa,sum);
            I h=logLo(sum)+floorRatio(entropy,sum);
            base+=floorRatio(h,P/B);
            x+=floorRatio(xx,sum);r+=floorRatio(rr,sum);
        }
        I n=data.size();
        x=min(I(0),floorRatio(x,n));
        r=floorRatio(r,n)+floorRatio(-Wide(x)*x,4*meanC);
        if(69*B+2*r<=0)return dead;
        I L=logLo(69*B+2*r)-logHi(69*B);
        return base+n*floorRatio(2*logLo(17)+69*L,2*(P/B));
    }
    I value() const{
        double b=b0,v=v0,c=double(meanC)/B,d=34.5;
        for(int i=0;i<20;i++){
            auto m=fit(b,v);
            double p=m.x+2*c*b/v,q=m.r+d*(1-1/v)-c*b*b/(v*v);
            double xx=m.xx+2*c/v,xy=m.xr-2*c*b/(v*v),yy=m.rr+(d+2*c*b*b/v)/(v*v);
            double det=xx*yy-xy*xy;
            double db=(xy*q-p*yy)/det,dv=(xy*p-xx*q)/det;
            if(std::abs(db)+std::abs(dv)<1e-9)break;
            double w=min({1.,.025/std::abs(db),.003/std::abs(dv)});
            b=max(0.,b+w*db);v+=w*dv;
        }
        return test(b,v);
    }
};
struct Target{
    int n;
    Evidence evidence;
};
struct Site{
    I w=0,y=0,area=0;
    array<I,states> u;
    array<int,states> count{};
    // loss[j][g] from replacing a prefix by one at the previous tilt.
    array<array<I,gaps>,states-1> loss;
    Site(){u.fill(dead);for(auto& row:loss)row.fill(-dead);}
    // Return a feasible score, or dead if the short list has none.
    I lower(int n) const{
        I value=dead;
        for(int j=0;j<states;j++){
            int d=count[j]-n;
            I exact=u[j]-(j-half)*step*n;
            if(d==0)value=max(value,exact);
            if(j && 0<=d && d<gaps && loss[j-1][d]!=-dead)
                value=max(value,exact-loss[j-1][d]);
        }
        return value;
    }
};
struct Particle{
    array<Site,33> cells;
    I w=0,area=0,d0=0,R=0,weight=-logHi(particles);
    void push(int s,unsigned word,vector<Target>& targets,unsigned offset){
        int i=word>>8,j=word&255;
        I d=rad[i]*(2*j+1)/512,y=rad[i]*(511-2*j)/512;
        R+=res[i];
        Site& t=cells[s%33];
        t.w=w-d;t.y=y;
        t.area=area+=2*w;
        w+=y-d;
        if(!s){
            d0=d;t.u.fill(0);
            for(auto& row:t.loss)row[0]=0;
            return;
        }
        if(s<16)return;
        t.u.fill(dead);
        array<int,states> from{};
        for(int q=16;q<=min(32,s);q++){
            int at=(s-q)%33;
            auto& x=cells[at];
            if(x.u[0]==dead)continue;
            I edge=t.area-x.area-q*(t.w+x.w)-A[q];
            for(int l=0;l<states;l++){
                I a=x.u[l]+edge;
                if(a>t.u[l]){t.u[l]=a;from[l]=at;}
            }
        }
        for(int l=0;l<states;l++){
            t.u[l]+=(l-half)*step;
            auto& prev=cells[from[l]];
            t.count[l]=prev.count[l]+1;
            if(l){
                auto& loss=t.loss[l-1];
                loss=prev.loss[l-1];
                int gap=t.count[l]-t.count[l-1];
                check(gap>=0);
                if(gap<gaps)loss[gap]=min(loss[gap],t.u[l]-t.u[l-1]-step*t.count[l-1]);
            }
        }
        // Independent uniform span subsampling. Compensate with log(skip).
        if((s+offset)%skip)return;
        int lo=max({first,(s+31)/32,t.count.front()-gaps+1});
        int hi=min({last,s/16,t.count.back()});
        if(lo>hi)return;
        I common=floorRatio(weight+logLo(skip),P/B)+(s+1)*ell
                 +floorRatio(-1006*Wide(R+2*(s+1)),1000);
        for(int n=lo;n<=hi;n++){
            auto& a=targets[n-first];
            I score=t.lower(a.n);
            if(score==dead)continue;
            I x=score-96*(s+1)+16*d0+24*y-meanA
                +floorRatio(-Wide(B)*349*19*(s+24),400*160);
            a.evidence.add(common,x,R);
        }
    }
    double priority(int s) const{
        double best=-1e100;
        for(int i=0;i<=min(s,15);i++){
            auto& t=cells[(s-i)%33];
            best=max(best,double(t.u[half]+20*t.y)/B+i*.107);
        }
        return double(weight)/P+b0*(best+21.*d0/B);
    }
};

unsigned word(std::ifstream& bits){
    int a=bits.get(),b=bits.get();
    check(a>=0 && b>=0);
    return a+256*b;
}

void resample(vector<Particle>& cells,int s,unsigned u){
    array<double,particles> x;
    for(int i=0;i<particles;i++)x[i]=cells[i].priority(s);
    double peak=*std::max_element(x.begin(),x.end()),sum=0;
    for(double& a:x){sum+=std::exp(a-peak);a=sum;}
    // Conditional mean number of children is exactly interval size / 65536.
    array<int,particles> kids{};
    constexpr int total=particles*alphabet;
    int left=0,j=0;
    for(int i=0;i<particles;i++){
        double bound=x[i]*total/sum;
        check(bound>=0 && bound<=total+1);
        int right=(i+1==particles ? total : int(bound));
        check(left<=right && right<=total);
        while(j*alphabet+int(u)<right){kids[i]++;j++;}
        if(kids[i])cells[i].weight+=logLo(alphabet)-logHi(right-left);
        left=right;
    }
    check(j==particles);
    int hole=0;
    // Clone into the slots with no children. Donors keep one child each.
    for(int i=0;i<particles;i++)for(int l=1;l<kids[i];l++){
        while(hole<particles && kids[hole])hole++;
        check(hole<particles);
        cells[hole++]=cells[i];
    }
}

void sample(vector<Target>& targets,std::ifstream& bits){
    vector<Particle> cells(particles);
    // Fixed permutations of each fresh word. No independence between
    // particles within a site is needed for unbiased propagation.
    std::mt19937 masks(20261731);
    auto offset=word(bits)%skip;
    for(auto& a:targets)a.evidence.data.emplace_back();
    for(int s=0;s<=stop;s+=stride){
        array<unsigned,stride> base;
        for(auto& x:base)x=word(bits);
        for(int i=0;i<particles;i++)for(int j=0;j<stride;j++)
            cells[i].push(s+j,base[j]^(masks()&65535),targets,offset+17*i);
        if(s+stride<=stop)resample(cells,s+stride-1,word(bits));
    }
}
} // namespace

int main(int argc,char** argv){
    check(argc==2);
    std::ifstream bits(argv[1],std::ios::binary);
    check(bits.good());
    for(int i=0;i<256;i++){
        std::cin>>rad[i]>>res[i];
        check(std::cin.good() && rad[i]>0 && rad[i]<=B/4 && res[i]>=-10*B && res[i]<=2*B);
    }
    ell=ellLo();
    for(int q=16;q<=32;q++){
        A[q]=cubic(q);meanA+=A[q];
        meanC+=floorRatio(Wide(B)*19*19*19*q*(q-1)*(q-2),6*160*160*160);
    }
    meanA=(meanA+16)/17;meanC/=17;
    vector<Target> targets;
    for(int n=first;n<=last;n++)targets.push_back({n,{}});
    for(int b=0;b<batches;b++){
        sample(targets,bits);
        std::printf("Batch %d of %d\n",b+1,batches);std::fflush(stdout);
    }
    check(bits.peek()==std::char_traits<char>::eof());
    I threshold=-floorRatio(-logHi(1000000000000LL*targets.size()),P/B);
    I worst=-dead;int index=0;
    for(auto& t:targets){
        I value=t.evidence.value();
        if(value<worst){worst=value;index=t.n+1;}
        if((t.n+1)%128 && value>threshold)continue;
        std::printf("k=%d log lower (millionths) %lld threshold %lld %s\n",
            t.n+1,(long long)floorRatio(Wide(value)*1000000,B),
            (long long)-floorRatio(-Wide(threshold)*1000000,B),
            value>threshold?"rejects":"does not reject");
        std::fflush(stdout);
    }
    std::printf("Smallest log lower at k=%d is %lld millionths, threshold %lld millionths\n",
        index,(long long)floorRatio(Wide(worst)*1000000,B),
        (long long)-floorRatio(-Wide(threshold)*1000000,B));
    return worst>threshold?0:1;
}
