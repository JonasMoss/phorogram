// Seven-bin statistical upper test. See the proof of the lattice envelope.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <random>
#include <stdexcept>
#include <vector>

namespace {
using std::array;
using std::vector;
using std::min;
using std::max;
using I=int64_t;
using Wide=__int128_t;
constexpr I B=I(1)<<43, P=I(1)<<56, logUnit=I(1)<<52;
constexpr I t=4142386, tUnit=I(1)<<27; // t/tUnit rounds upwards.
constexpr int bits=15,L=1<<bits, stop=10*L, steps=1<<16;
constexpr I prime=(I(1)<<24)-3, words=prime*prime;
#ifdef SPAN_ONLY
constexpr bool spanOnly=true;
#else
constexpr bool spanOnly=false;
#endif
constexpr int cuts=spanOnly?7:6, span=32*cuts;
constexpr int slots=7+2*(span+(spanOnly?0:1)), dim=2*slots;
constexpr int groups=spanOnly?1536:2400, groupSize=96, degree=5, bet=spanOnly?245:120;
constexpr int dimension=(degree+1)*dim;
constexpr int seedBytes=3*(dimension+2*(groups-1)+64);
constexpr I z=spanOnly?1195:1247; // in thousandths
constexpr I dead=-(I(1)<<60);
using Row=array<I,33>;
using Series=array<I,span+1>;
using State=array<I,dim>;
void check(bool ok){if(!ok)throw std::runtime_error("upper test failed");}
I down(Wide x,I y){
    check(y>0);
    auto r=x/y-(x%y<0);
    check(dead<=r && r<=-dead);
    return I(r);
}
I up(Wide x,I y){return -down(-x,y);}

// Integer logarithm bounds at scale 2^52.
I logLo(I x){
    check(x>0 && x<=(I(1)<<58));
    int j=63-__builtin_clzll(x);
    I u=I(1)<<j;
    I r=I(Wide(logUnit)*(x-u)/(x+u)),sum=3121657384082679LL*j,p=r;
    for(int k=1;k<40;k+=2){
        sum+=2*(p/k);
        p=I((Wide(p)*r)>>52);
        p=I((Wide(p)*r)>>52);
    }
    return sum;
}
I logHi(I x){return logLo(x)+256;}
I logRatioHi(I x,I y){return up(logHi(x)-logLo(y),logUnit/B);}
I logRatioLo(I x,I y){return down(logLo(x)-logHi(y),logUnit/B);}

// At scale P round products and small exponentials up.
I prod(I x,I y){
    Wide z=Wide(x)*y;
    check(z>=0 && (z>>56)<(I(1)<<61));
    return I((z+P-1)>>56);
}
I small(I x){
    check(-P/1000<=x && x<=P/1000);
    I square=prod(x,x);
    return P+x+(square+1)/2+(x>0?prod(square,x):0);
}
I exponential(I x){ // from scale B to scale P, used only up to exp(x)<=128
    check(x<=5*B);
    I r=small(up(max(x,-20*B),128)); // P/B=8192, reduce x by 2^20
    for(int i=0;i<20;i++){
        Wide z=Wide(r)*r;
        check((z+P-1)/P<=(Wide(1)<<63)-1);
        r=I((z+P-1)>>56);
    }
    return r;
}

// Select from integer lengths using floor(word * total / words).
// Each probability is at least (length-1)/total.
struct Law{
    vector<I> cum;
    I total=0;
    vector<int> first;
    static constexpr I bins=1<<14;
    void index(){
        int i=0;
        for(I j=0;j<bins;j++){
            while(cum[i]<=j*total/bins)i++;
            first.push_back(i);
        }
        first.push_back(int(cum.size()));
    }
    void add(I x){
        check(x>0);
        total+=x;
        check(total<=words);
        cum.push_back(total);
    }
    int draw(I word,I partial=0) const{
        I k=I(Wide(word)*(partial?partial:total)/words);
        int lo=0,hi=int(cum.size());
        if(!first.empty()){
            I j=k*bins/total;
            lo=first[j];hi=first[j+1];
        }
        int i=int(std::upper_bound(cum.begin()+lo,cum.begin()+hi,k)-cum.begin());
        check(i<int(cum.size()) && cum[i]>k && (!i || cum[i-1]<=k));
        return i;
    }
};
constexpr int angularBits=28;
array<Law,61> angle;
struct Pair{
    Law radius;
    I cost;
};
array<array<Pair,61>,33> cell;
Pair& distribution(int a,int b){return cell[max(a,b)][std::abs(a-b)];}
void prepareCells(){
    I logK=logRatioHi(797884561,1000000000);
    // Uniform upper correction for cell mass, tilt rounding and displacement.
    I extra=B*50/(L*L)+32*10*(B/tUnit)+32*2*t;
    for(int d=0;d<=60;d++){
        I f=P,r=small(-2*d*t*(P/B));
        angle[d].cum.reserve(stop);
        for(int m=1;m<=stop;m++){
            constexpr I unit=P/(I(1)<<angularBits);
            angle[d].add(1+(f+unit-1)/unit);
            f=prod(f,r);
        }
        angle[d].index();
    }
    for(int h=0;h<=32;h++){
        vector<I> table;
        table.reserve(stop);
        I f=P,r=small((2*h*t-B/(2LL*L*L))*(P/B)), decay=small(-P/(L*L));
        for(int m=1;m<=stop;m++){
            f=prod(f,r);r=prod(r,decay);
            table.push_back(f);
        }
        for(int d=0;d<=60;d++){
            // Cuts 16..32, or continuations (h,-h) for h<=30.
            if(!(h>=16 && d<=h-16) && !(h<=30 && d==2*h))continue;
            auto& w=cell[h][d];
            w.radius.cum.reserve(stop);
            for(int m=1;m<=stop;m++){
                constexpr int shift=3*bits+56+angularBits-43;
                Wide num=Wide(table[m-1])*m*angle[d].cum[m-1];
                I length=1+I((num+((Wide(1)<<shift)-1))>>shift);
                w.radius.add(length);
            }
            w.radius.index();
            w.cost=extra+logK+logRatioHi(w.radius.total,B);
        }
    }
}

Row cost,logU;
// Differences of the endpoint prices in units of tau/(4 beta).
constexpr I increments[]={1,2,3,3,4,5,5,6,7,7,8,8,9,10,11,11};
Row prices{};
constexpr I right[]={10000000,10280995,10574485,10881178,11201830,11537248,
    11888295,12255890,12641019,13044734,13468162,13912511,14379074,14869236,
    15384485,15926416,16496743};
array<array<Law,33>,8> duration;
I envelope;
void prepareDuration(){
    Row final{},price{},prev{},next{};
    I ell=up(3*Wide(B)*(73*logUnit-1000*Wide(logLo(1073)-logHi(1000))),2000LL*logUnit);
    for(int q=16;q<=32;q++){
        logU[q]=logRatioLo(right[q-16],right[0]);
        if(q>16)prices[q]=prices[q-1]+t*(B/tUnit/4)*increments[q-17];
        cost[q]=down(Wide(B)*171475*q*q*q,786432000);
        price[q]=q*ell-cost[q]-down(Wide(B)*25*19*z*q,32*160*1000);
        I c=up(Wide(B)*171475*25*1000*q*(q-1)*(q-2),786432000LL*32*1073);
        final[q]=price[q]+c+logRatioHi(right[q-16],right[0]);
        for(int j=1;j<q;j++)price[q]+=distribution(q-2*j,2*j-q).cost;
        if(spanOnly)final[q]=price[q]+prices[q];
    }
    for(int n=1;n<=7;n++){
        for(int p=16;p<=32;p++){
            Row values{};
            double sum=0;
            for(int q=16;q<=32;q++){
                values[q]=distribution(p,q).cost+(n==1?final[q]:price[q]+prev[q]);
                sum+=std::exp(double(values[q])/B);
            }
            next[p]=dead;
            for(int q=16;q<=32;q++){
                double u=std::exp(double(values[q])/B)/sum;
                check(u>0 && u<=1);
                I w=I((words/2)*u);
                check(w>1);
                duration[n][p].add(w);
            }
            auto& law=duration[n][p];
            I a=0;
            for(int q=16;q<=32;q++){
                I b=law.cum[q-16];
                next[p]=max(next[p],values[q]+logRatioHi(law.total,b-a-1));
                a=b;
            }
        }
        prev=next;
    }
    envelope=prev[32];
    check(envelope<logRatioLo(bet,1));
}
vector<I> correction;
void prepare(){
    check(Wide(t)*t*4500488192>=4286875*Wide(tUnit)*tUnit);
    check(Wide(t-1)*(t-1)*4500488192<4286875*Wide(tUnit)*tUnit);
    for(I i=2;i*i<=prime;i++)check(prime%i);
    prepareCells();
    prepareDuration();
    I x=P;
    for(int i=0;i<=20*steps;i++){
        correction.push_back(logRatioLo(P+x,P));
        x=I(Wide(x)*(steps-1)/steps);
    }
}
I logadd(I x,I y){
    if(x==dead)return y;
    I d=max(x,y)-min(x,y);
    constexpr I scale=B/steps;
    I j=(d+scale-1)/scale;
    return max(x,y)+(j>=I(correction.size())?0:correction[j]);
}

struct Result{I ratio,drop;};
Result observation(const State& state){
    int count=0;
    auto word=[&](){
        check(count<slots);
        int i=count++*2;
        return state[i]*prime+state[i+1];
    };
    Series D{},Y{};
    auto draw=[&](int i,int a,int b){
        auto& dist=distribution(a,b);
        int k=dist.radius.draw(word());
        const auto& angles=angle[std::abs(a-b)];
        int j=angles.draw(word(),angles.cum[k]);
        // j belongs to the coordinate with the smaller coefficient.
        D[i]=t*(2*(a<b?j:k-j)+1);
        Y[i]=t*(2*(a<b?k-j:j)+1);
    };
    int s=0,p=32;
    for(int n=7;n>=1;n--){
        int q=16+duration[n][p].draw(word());
        draw(s,p,q);
        if(n==1 && !spanOnly)break;
        for(int j=1;j<q;j++)draw(s+j,2*j-q,q-2*j);
        s+=q;p=q;
    }
    // In the span test D[s]=0 omits the terminal drop.
    Series w{},area{},best{},total{},nf{},ng{};
    I y=0,r=0;
    for(int i=0;i<=s;i++){
        w[i]=y-D[i];area[i]=r+=2*y;
        y+=Y[i]-D[i];
    }
    int lo=0,hi=0;
    for(int n=1;n<=cuts;n++){
        int L=max(16*n,s-32*(cuts-n)),U=min(32*n,s-16*(cuts-n));
        for(int j=L;j<=U;j++){
            I mx=dead,sum=dead;
            for(int i=max(lo,j-32);i<=min(hi,j-16);i++){
                int q=j-i;
                I score=area[j]-area[i]-q*(w[i]+w[j])-cost[q];
                if(spanOnly && n==7)score+=prices[q];
                mx=max(mx,best[i]+score);
                sum=logadd(sum,total[i]+score);
            }
            nf[j]=mx;ng[j]=sum;
        }
        best.swap(nf);total.swap(ng);lo=L;hi=U;
    }
    return {min(I(0),best[s]-total[s]),D[0]};
}
struct Stream{
    std::ifstream file;
    std::mt19937_64 pilot{7372910};
    explicit Stream(const char* path){
        if(path){
            file.open(path,std::ios::binary|std::ios::ate);
            check(file.good() && file.tellg()==seedBytes);
            file.seekg(0);
        }
    }
    I next(){
        if(!file.is_open())return pilot()%prime;
        for(;;){
            I x=0;
            for(int k=0;k<3;k++){
                int c=file.get();check(c>=0);x+=I(c)<<(8*k);
            }
            if(x<prime)return x;
        }
    }
};
}
int main(int argc,char** argv){
    check(argc==1 || argc==2);
    prepare();
    if(argc==1)std::puts("Synthetic pilot only.");
    std::printf("envelope %.9f, bytes %d\n",std::exp(double(envelope)/B),seedBytes);
    std::fflush(stdout);
    Stream stream(argc==1?nullptr:argv[1]);
    array<State,degree+1> coefficients;
    for(auto& c:coefficients)for(auto& x:c)x=stream.next();
    Row total{};
    I result=0;
    for(int n=0;n<groups;n++){
        if(n){
            I a=stream.next(),b=stream.next();
            for(auto& c:coefficients)for(auto& x:c){
                x=(x+a)%prime;
                a=a*b%prime;
            }
        }
        for(I j=0;j<groupSize;j++){
            State state=coefficients.back();
            for(int k=degree-1;k>=0;k--)for(int i=0;i<dim;i++)
                state[i]=(j*state[i]+coefficients[k][i])%prime;
            auto r=observation(state);
            if(spanOnly){
                I incoming=dead;
                for(int p=16;p<=32;p++)
                    incoming=max(incoming,(p-32)*r.drop-prices[p]);
                // Halve the exponential before converting to fixed point.
                I x=envelope+incoming+r.ratio-logRatioLo(2,1);
                Wide value=2*Wide(exponential(x));
                I f=down((bet+1)*Wide(P)-value-up(P,1000000000),bet);
                result+=logRatioLo(f,P);
                continue;
            }
            for(int p=16;p<=32;p++){
                I value=exponential(envelope-logU[p]+(p-32)*r.drop+r.ratio);
                I f=down((bet+1)*Wide(P)-value-up(P,1000000000),bet);
                total[p]+=logRatioLo(f,P);
            }
        }
    }
    if(spanOnly){
        std::printf("span log product lower bound %lld millionths\n",
            (long long)down(Wide(result)*1000000,B));
        if(result<=33*B)return 1;
        std::printf("Span test passed at z=%lld thousandths.\n",(long long)z);
        return 0;
    }
    for(int p=16;p<=32;p++)
        std::printf("p=%d log product lower bound %lld millionths\n",p,
            (long long)down(Wide(total[p])*1000000,B));
    if(*std::min_element(total.begin()+16,total.end())<=30*B)return 1;
    std::printf("Pass at z=%lld thousandths.\n",(long long)z);
    return 0;
}
