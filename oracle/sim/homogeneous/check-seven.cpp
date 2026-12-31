// Seven-bin statistical lower test. Run with check-seven.py.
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
using I=int64_t;
using Wide=__int128_t;
constexpr I B=I(1)<<30,P=I(1)<<48,words=I(1)<<40,dead=-(I(1)<<60);
constexpr I kappa=-7*B/64;
#ifdef SPAN_ONLY
constexpr bool spanOnly=true;
#else
constexpr bool spanOnly=false;
#endif
constexpr int bins=spanOnly?7:6, span=bins*32, alphabet=256*64;
constexpr int slots=bins+span+(spanOnly?0:1);
constexpr int batches=spanOnly?960:640,particles=96;
constexpr int first=spanOnly?2294:2441,last=spanOnly?2335:2480; // Candidate z in units 1/2000.
constexpr int steps=1<<14;
using Row=array<I,33>;
using Series=array<I,span+1>;
void check(bool ok){if(!ok)throw std::runtime_error("seven-bin check failed");}
I down(Wide x,I y){
    check(y>0);
    auto r=x/y-(x%y<0);
    check(dead<=r && r<=-dead);
    return I(r);
}
I up(Wide x,I y){return -down(-x,y);}

// At scale P, truncate 2 atanh((x-2^j)/(x+2^j)).
I logLo(I x){
    check(x>0 && x<=(I(1)<<54));
    int j=63-__builtin_clzll(x);
    I u=I(1)<<j;
    I r=I(Wide(P)*(x-u)/(x+u)),sum=195103586505167LL*j,p=r;
    for(int k=1;k<40;k+=2){
        sum+=2*(p/k);
        p=I((Wide(p)*r)>>48);
        p=I((Wide(p)*r)>>48);
    }
    return sum;
}
I logHi(I x){return logLo(x)+256;}
I logRatioHi(I x,I y){return up(logHi(x)-logLo(y),P/B);}
I tiltLo(I x){return down(Wide(25)*x,32);}
I tiltHi(I x){return -tiltLo(-x);}

// Upper table for log(1+exp(-i/steps)), rounded up in units 1/B.
vector<I> table;
I logadd(I x,I y){
    if(x==dead)return y;
    I diff=max(x,y)-min(x,y);
    return max(x,y)+table[min<I>(diff/(B/steps),24*steps)];
}

struct Cell{I d,y,r;};
array<Cell,alphabet> grid;
Row A;
I ell,averageQ=0,averageA=0,averageC=0,entropy=0,D;
constexpr I mass=65536;
void constants(){
    const int freq[]={9682,8621,7621,6687,5823,5030,4308,3658,3077,
                       2564,2116,1729,1397,1117,883,690,533};
    I sum=0;Wide h=0;
    for(int q=16;q<=32;q++){
        int p=freq[q-16];
        sum+=p;averageQ+=p*q;
        h+=Wide(p)*(logLo(mass)-logHi(p));
        I a=Wide(B)*19*19*19;
        A[q]=up(Wide(a)*q*q*q,6*160*160*160);
        averageA+=p*A[q];
        averageC+=p*down(Wide(a)*q*(q-1)*(q-2),6*160*160*160);
    }
    check(sum==mass);
    entropy=down(h,mass*(P/B));
    averageA=up(averageA,mass);averageC=down(averageC,mass);
    D=3*(B/(2*mass))*(averageQ-mass);
    ell=down(3*Wide(B)*(73*P-1000*Wide(logHi(1073)-logLo(1000))),2000*P);
    for(int i=0;i<256;i++){
        I l,r;
        std::cin>>l>>r;
        check(std::cin.good() && 0<l && l<=B/4 && -10*B<=r && r<=2*B);
        for(int j=0;j<64;j++)grid[64*i+j]={l*(2*j+1)/128,l*(127-2*j)/128,r};
    }
    I x=P;
    for(int i=0;i<=24*steps;i++){
        table.push_back(logRatioHi(P+x,P));
        x=up(Wide(x)*steps,steps+1);
    }
}

struct Law{
    vector<I> cumulative;
    void set(const vector<I>& score){
        // Floating point selects integer intervals only.
        double z=0,s=0;
        for(I x:score)z+=std::exp(double(x)/B);
        for(I x:score){
            s+=std::exp(double(x)/B);
            double w=words*s/z;
            check(w>=0 && w<=words);
            I y=I(w);
            check(y>(cumulative.empty()?0:cumulative.back()));
            cumulative.push_back(y);
        }
        check(cumulative.back()==words);
    }
    I count(int i) const{return cumulative[i]-(i?cumulative[i-1]:0);}
    int index(I x) const{
        check(0<=x && x<words);
        return int(std::upper_bound(cumulative.begin(),cumulative.end(),x)-cumulative.begin());
    }
};
struct Distribution: Law{
    I cost=dead;
    void prepare(int p,int q){
        vector<I> score;
        for(auto x:grid)score.push_back(tiltLo(p*x.d+q*x.y));
        set(score);
        for(int i=0;i<alphabet;i++)
            cost=max(cost,logRatioHi(count(i),words/alphabet)-score[i]);
    }
};
struct Proposal{
    array<array<Distribution,33>,33> cut;
    array<Distribution,61> inside;
    array<array<Law,33>,bins+1> duration;
    I bound;
    Proposal(){
        for(int a=-30;a<=30;a++)inside[a+30].prepare(-a,a);
        for(int p=16;p<=32;p++)for(int q=16;q<=32;q++)cut[p][q].prepare(p,q);
        // Uniform bound on log proposal density minus nominal tilted score.
        Row prev{},next{};
        for(int p=16;p<=32;p++)prev[p]=spanOnly?0:cut[p][21].cost;
        for(int n=1;n<=bins;n++){
            for(int p=16;p<=32;p++){
                vector<I> score;
                for(int q=16;q<=32;q++){
                    I x=prev[q]+cut[p][q].cost+tiltHi(A[q])-kappa*q;
                    for(int j=1;j<q;j++)x+=inside[q-2*j+30].cost;
                    score.push_back(-x);
                }
                auto& law=duration[n][p];
                law.set(score);
                next[p]=dead;
                for(int i=0;i<17;i++)
                    next[p]=max(next[p],logRatioHi(law.count(i),words)-score[i]);
            }
            prev=next;
        }
        bound=prev[21];
    }
    int draw(const array<I,slots>& u,array<Cell,span+1>& x) const{
        int p=21,s=0;
        for(int i=0;i<bins+(spanOnly?0:1);i++){
            int q=i==bins?21:16+duration[bins-i][p].index(u[i]);
            x[s]=grid[cut[p][q].index(u[bins+s])];
            if(i==bins)break;
            for(int j=1;j<q;j++)
                x[s+j]=grid[inside[q-2*j+30].index(u[bins+s+j])];
            p=q;s+=q;
        }
        return s;
    }
};

struct Item{I base,x,r,priceStep;};
Item observation(const Proposal& proposal,const array<I,slots>& u){
    array<Cell,span+1> a{};
    int s=proposal.draw(u,a);
    Series w{},area{},best{},total{},nf{},ng{};
    I r=0,y=0,z=0;
    for(int i=0;i<=s;i++){
        w[i]=y-a[i].d;area[i]=z+=2*y;
        y+=a[i].y-a[i].d;r+=a[i].r;
    }
    int lo=0,hi=0;
    best[0]=total[0]=0;
    for(int n=1;n<=bins;n++){
        int L=max(16*n,s-32*(bins-n)),U=min(32*n,s-16*(bins-n));
        for(int j=L;j<=U;j++){
            I mx=dead,sum=dead;
            for(int i=max(lo,j-32);i<=min(hi,j-16);i++){
                int q=j-i;
                I score=area[j]-area[i]-q*(w[i]+w[j])-A[q];
                // On the last edge, taking the incoming duration equal to
                // the last duration cancels every possible price vector.
                I extra=(spanOnly && n==bins)?q*a[0].d:0;
                mx=max(mx,best[i]+score+extra);
                sum=logadd(sum,total[i]+tiltHi(score));
            }
            nf[j]=mx;ng[j]=sum;
        }
        best.swap(nf);total.swap(ng);lo=L;hi=U;
    }
    if(spanOnly){
        I density=proposal.bound+kappa*s+tiltHi(21*a[0].d)+total[s];
        I base=s*ell-up(1073*Wide(r+2*s),1000)-density-up(logHi(particles),P/B);
        I step=up(Wide(B)*19*s,2000*160);
        return {base,best[s]-96*s-first*step,r,step};
    }
    I ends=a[0].d+a[s].y;
    I density=proposal.bound+kappa*s+tiltHi(21*ends)+total[s];
    I base=(s+1)*ell-up(1073*Wide(r+2*(s+1)),1000)-density-up(logHi(particles),P/B);
    I step=up(Wide(B)*19*(s*mass+averageQ),2000*160*mass);
    I x=best[s]-96*(s+1)+down(Wide(averageQ)*ends,mass)-averageA-first*step;
    return {base,x,r,step};
}

using Batch=array<Item,particles>;
double weight(const Item& o,double b,double v){
    return (o.base+b*o.x+v*o.r)/B;
}
struct Fit{double x=0,r=0,xx=0,xr=0,rr=0;};
Fit fit(const vector<Batch>& data,double b,double v){
    Fit m;
    for(auto& block:data){
        double x=0,r=0,xx=0,xr=0,rr=0,z=0;
        for(auto& o:block){
            double u=double(o.x)/B,y=double(o.r)/B,w=std::exp(weight(o,b,v));
            z+=w;x+=w*u;r+=w*y;xx+=w*u*u;xr+=w*u*y;rr+=w*y*y;
        }
        check(z>0);
        x/=z;r/=z;m.x+=x;m.r+=r;
        m.xx+=xx/z-x*x;m.xr+=xr/z-x*r;m.rr+=rr/z-r*r;
    }
    double a=1./data.size();
    return {m.x*a,m.r*a,m.xx*a,m.xr*a,m.rr*a};
}
I bound(const vector<Batch>& data,double b,double v){
    I base=0,x=0,r=0;
    for(auto& block:data){
        double peak=-1e100;
        for(auto& o:block)peak=max(peak,weight(o,b,v));
        I sum=0;
        Wide aa=0,xx=0,rr=0,h=0;
        for(auto& o:block){
            // Any nonnegative integers are allowed for these weights.
            double t=std::exp(weight(o,b,v)-peak);
            check(t>=0 && t<=1);
            I w=I(t*(I(1)<<32));
            if(!w)continue;
            sum+=w;
            aa+=Wide(w)*o.base;xx+=Wide(w)*o.x;rr+=Wide(w)*o.r;
            h-=Wide(w)*logHi(w);
        }
        base+=down(aa,sum)+down(logLo(sum)+down(h,sum),P/B);
        x+=down(xx,sum);r+=down(rr,sum);
    }
    if(spanOnly){
        // Nonnegative slopes make the constant term a global lower
        // bound on the positive quadrant, for these empirical weights.
        check(x>=0 && r>=0);
        return base;
    }
    I n=data.size();
    x=min(I(0),down(x,n));
    r=down(r,n)+down(-Wide(x)*x,4*averageC);
    if(D+r<=0)return dead;
    return base+n*(entropy+down(Wide(D)*(logLo(D+r)-logHi(D)),P));
}
I test(const vector<Batch>& data){
    double b=.78,v=1.073,c=double(averageC)/B,d=double(D)/B;
    if(spanOnly)c=d=0;
    // Newton steps only suggest weights for the inequality in bound().
    for(int i=0;i<12;i++){
        auto m=fit(data,b,v);
        double p=m.x+2*c*b/v,q=m.r+d*(1-1/v)-c*b*b/(v*v);
        if(spanOnly){
            // Aim just inside the quadrant to absorb weight rounding.
            p-=.0001;
            q-=.0001;
        }
        double xx=m.xx+2*c/v,xy=m.xr-2*c*b/(v*v),yy=m.rr+(d+2*c*b*b/v)/(v*v);
        double det=xx*yy-xy*xy;
        double db=(xy*q-p*yy)/det,dv=(xy*p-xx*q)/det;
        if(std::abs(db)+std::abs(dv)<1e-9)break;
        b+=db;v+=dv;check(b>0 && v>0);
    }

    return bound(data,b,v);
}

constexpr I prime=(I(1)<<61)-1;
using Field=array<I,slots>;
struct Stream{
    // No entropy from the synthetic stream enters the statistical test.
    std::ifstream bits;
    std::mt19937_64 synthetic{55453021};
    bool pilot;
    explicit Stream(const char* file):pilot(file==nullptr){
        if(file){bits.open(file,std::ios::binary);check(bits.good());}
    }
    I next(){
        if(pilot)return synthetic()%prime;
        uint64_t x=0;
        for(int i=0;i<8;i++){
            int c=bits.get();check(c>=0);x|=uint64_t(c)<<(8*i);
        }
        I y=I(x&prime);
        check(y<prime);
        return y;
    }
};
}

int main(int argc,char** argv){
    check(argc==1 || argc==2);
    Stream source(argc==2?argv[1]:nullptr);
    constants();
    Proposal proposal;
    Field current;
    for(auto& x:current)x=source.next();
    vector<Batch> data(1);
    array<I,last-first+1> total{};
    for(int j=0;j<batches;j++){
        if(j){
            I a=source.next(),b=source.next();
            for(auto& x:current){
                x=(x+a)%prime;
                a=I(Wide(a)*b%prime);
            }
        }
        // Reuse exactly the same deterministic permutations at every step.
        std::mt19937_64 masks(960025);
        for(auto& o:data[0]){
            Field u;
            for(int i=0;i<slots;i++)u[i]=(current[i]^masks())&(words-1);
            o=observation(proposal,u);
        }
        // A common sample for every threshold. The cost of distance is
        // monotone, including after integer rounding.
        for(auto& t:total){
            I L=test(data);
            check(L!=dead);
            t+=min(B,L); // Cap the exponential score at e.
            for(auto& o:data[0])o.x-=o.priceStep;
        }
    }
    if(!source.pilot)check(source.bits.peek()==std::char_traits<char>::eof());
    if(source.pilot)std::printf("Synthetic pilot only.\n");
    int success=0;
    for(int i=first;i<=last;i++){
        I x=total[i-first];
        if(x>(spanOnly?32:28)*B)success=i;
        std::printf("z=%d log product lower bound %lld (both in millionths)\n",
                    500*i,(long long)down(Wide(x)*1000000,B));
    }
    if(success)std::printf("Highest rejection %d millionths\n",500*success);
    return success?0:1;
}
