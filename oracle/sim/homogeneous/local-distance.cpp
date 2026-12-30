// Simulation only for the first-crossing matrices in knot-noise.md.
// g++ -O3 -std=c++17 local-distance.cpp -o local-distance
// ./local-distance [--check | --tilts | --stress | --scalar]
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using std::array;
using std::vector;
using std::exp;
using std::log;
using std::min;
using std::max;
constexpr double h=1.9/16,z0=.872,dead=-1e200;
double sq(double x){return x*x;}
double A(int q){return h*h*h*q*q*q/6;}
double C(int q){return h*h*h*q*(q-1)*(q-2)/6;}
void check(bool b){if(!b)throw std::runtime_error("distance check failed");}
using Vec=array<double,17>;
using Mat=array<Vec,17>;
using Matrix=array<Mat,32>; // by overshoot r=S+q-L

struct Test{
    double b,v;
    bool scalar=false;
    double price=.23;
    double ell() const{return 1.5*(v-1-log(v));}
    double end(int q) const{return exp((q-1)*ell()-b*(A(q)+z0*h*q)+sq(b)*C(q)/v);}
    Vec factors(double x) const{
        Vec f;
        double d=exp(b*x);
        f[0]=exp(b*16*x);
        for(int j=1;j<17;j++)f[j]=f[j-1]*d;
        return f;
    }
};

struct Cell{double w=0,area=0,score=dead,y=0;};
struct Path{
    // Duplicate the ring for contiguous spans of possible predecessors.
    array<Cell,64> hist;
    double w=0,area=0,d0=0,potential=0;
    Vec first;
    // Arguments d and y are h times the physical drop and rise.
    Cell push(int s,double d,double y,Test t){
        Cell x;
        x.w=w-d;x.area=area+=2*w;x.y=y;
        w+=y-d;
        if(!s){
            x.score=0;d0=d;first=t.factors(d);
        } else {
            const auto* base=&hist[32+s%32];
            double best=dead;
            for(int q=16;q<=32;q++){
                const auto& m=base[-q];
                best=max(best,m.score+(x.area-m.area)-q*(x.w+m.w)-A(q));
            }
            x.score=best;
        }
        hist[s%32]=hist[32+s%32]=x;
        return x;
    }
    // Just before cell s. No terminal drop belongs to the crossing group.
    double scalar(int s,int y,double price) const{
        double best=dead;
        const auto* base=&hist[32+s%32];
        for(int q=max(16,y+1);q<=min(32,s);q++){
            const auto& m=base[-q];
            best=max(best,m.score+(area+2*w-m.area)-q*(w+m.w-price*h)-A(q));
        }
        return best+max(16*(d0-price*h),32*(d0-price*h));
    }
    double guide(int s,double b) const{
        double g=dead;
        const auto* base=&hist[32+s%32];
        for(int j=0;j<=min(s,15);j++)
            g=max(g,base[-j].score+20*base[-j].y+.9*h*j);
        return b*(g+21*d0);
    }
};

void record(Matrix& M,int gap,const Path& p,Cell c,Test t,const Vec& ends,double logweight){
    double w=exp(logweight-p.potential+t.b*c.score);
    auto right=t.factors(c.y);
    for(int j=max(0,gap-16);j<17;j++){
        double f=w*right[j]*ends[j];
        Mat& H=M[16+j-gap];
        for(int i=0;i<17;i++)H[j][i]+=f*p.first[i]; // transpose for storage only
    }
}
struct Run{
    vector<Matrix> M;
    double ess=0,worst=1;
    explicit Run(int count):M(count){}
};
Run sample(Test t,const vector<int>& L,int N,int stride,uint64_t seed){
    std::mt19937_64 rng(seed);
    std::normal_distribution<> gaussian;
    std::uniform_real_distribution<> uniform;
    Run out(L.size());
    vector<Path> paths(N);
    vector<int> kids(N);
    vector<double> cumulative(N);
    double sigma=h*std::sqrt(h/t.v),logc=-log(N),rate=t.ell()-z0*t.b*h;
    Vec ends;
    for(int j=0;j<17;j++)ends[j]=t.end(16+j);
    int rounds=0;
    int horizon=L.back()+(t.scalar?32:0);
    for(int start=0;start<horizon;start+=stride){
        int stop=min(start+stride,horizon);
        bool watch=std::upper_bound(L.begin(),L.end(),start)!=
                   std::lower_bound(L.begin(),L.end(),stop+32);
        bool overshoot=t.scalar && std::lower_bound(L.begin(),L.end(),start-31)!=
                                   std::lower_bound(L.begin(),L.end(),stop);
        for(auto& p:paths)for(int s=start;s<stop;s++){
            if(overshoot)for(size_t i=0;i<L.size();i++){
                int r=s-L[i];
                if(r<0 || r>=32)continue;
                double J=p.scalar(s,r,t.price);
                if(J<=dead)continue;
                // A multiple of the identity reuses the same root and error code.
                double value=exp(logc-p.potential+s*rate+t.b*J);
                for(int a=0;a<17;a++)out.M[i][r][a][a]+=value;
            }
            double x=gaussian(rng),l=std::sqrt(x*x-2*std::log1p(-uniform(rng)));
            auto c=p.push(s,sigma*(l-x)/2,sigma*(l+x)/2,t);
            if(!t.scalar && watch && c.score>dead)for(size_t i=0;i<L.size();i++){
                int gap=L[i]-s;
                if(gap>=1 && gap<=32)
                    record(out.M[i],gap,p,c,t,ends,logc+t.ell()+s*rate);
            }
        }
        if(stop==horizon)break;
        double total=0,second=0;
        for(int i=0;i<N;i++){
            auto& p=paths[i];
            double g=p.guide(stop-1,t.b),w=exp(g-p.potential);
            p.potential=g;
            cumulative[i]=total+=w;
            second+=w*w;
        }
        logc+=log(total/N);
        double ess=total*total/(N*second);
        out.ess+=ess;out.worst=min(out.worst,ess);rounds++;
        // Systematic resampling. Clone into slots with no children.
        std::fill(kids.begin(),kids.end(),0);
        double u=uniform(rng);
        int j=0;
        for(int i=0;i<N;i++){
            double x=total*(u+i)/N;
            while(j<N-1 && x>=cumulative[j])j++;
            kids[j]++;
        }
        int slot=0;
        for(int i=0;i<N;i++)for(int k=1;k<kids[i];k++){
            while(slot<N && kids[slot])slot++;
            check(slot<N);
            paths[slot++]=paths[i];
        }
    }
    out.ess=rounds?out.ess/rounds:1;
    return out;
}

double perron(const Mat& M,Vec& v,bool transpose=false){
    v.fill(1);
    for(int iter=0;iter<100;iter++){
        Vec x{};
        for(int i=0;i<17;i++)for(int j=0;j<17;j++)
            x[i]+=(transpose?M[i][j]:M[j][i])*v[j];
        double lo=1e300,hi=0;
        for(int i=0;i<17;i++){
            lo=min(lo,x[i]/v[i]);hi=max(hi,x[i]/v[i]);
        }
        check(lo>0 && std::isfinite(hi));
        if(hi<=lo*(1+1e-11))return hi;
        for(int i=0;i<17;i++)v[i]=x[i]/x[0];
    }
    throw std::runtime_error("Perron iteration failed");
}
void add(Matrix& x,const Matrix& y,double f){
    for(int r=0;r<32;r++)for(int j=0;j<17;j++)for(int i=0;i<17;i++)
        x[r][j][i]+=f*y[r][j][i];
}
Mat at(const Matrix& m,double t){
    Mat A{};
    for(int r=0;r<32;r++){
        double f=exp(-r*t);
        for(int j=0;j<17;j++)for(int i=0;i<17;i++)A[j][i]+=f*m[r][j][i];
    }
    return A;
}
double root(const Matrix& M,Test t,int L){
    // Monotone root, accounting for the full overshoot.
    double a=-1,b=6;
    Vec v;
    for(int i=0;i<36;i++){
        double z=(a+b)/2,r=t.b*h*(z-z0);
        if(log(perron(at(M,r),v))>r*L)a=z;else b=z;
    }
    check(a>-1 && b<6);
    return (a+b)/2;
}
void report(Test t,const vector<int>& L,int N,int batches,int stride,uint64_t seed){
    std::printf("beta %.6f v %.6f particles %d batches %d stride %d seed %llu\n",
        t.b,t.v,N,batches,stride,(unsigned long long)seed);
    std::fflush(stdout);
    if(t.scalar)std::printf("Scalar, price %.6f\n",t.price);
    vector<Run> runs;
    double avg=0,worst=1;
    for(int j=0;j<batches;j++){
        runs.push_back(sample(t,L,N,stride,seed+j));
        avg+=runs.back().ess/batches;worst=min(worst,runs.back().worst);
    }
    std::printf("step ESS %.4f worst %.4f\n",avg,worst);
    for(size_t k=0;k<L.size();k++){
        Matrix M{};
        double mean=0;
        for(auto& a:runs){
            add(M,a.M[k],1.);
            mean+=root(a.M[k],t,L[k])/batches;
        }
        double delta=0,delta2=0;
        for(auto& a:runs){
            Matrix sub{};
            add(sub,M,1./(batches-1));
            add(sub,a.M[k],-1./(batches-1));
            double x=root(sub,t,L[k]);
            delta+=x/batches;delta2+=x*x/batches;
        }
        double jk=std::sqrt((batches-1)*max(0.,delta2-sq(delta)));
        Matrix pooled{};
        add(pooled,M,1./batches);
        double z=root(pooled,t,L[k]);
        Vec right,left;
        double r=t.b*h*(z-z0);
        Mat A=at(pooled,r);
        perron(A,right);perron(A,left,true);
        double s=0,s2=0,largest=0;
        for(auto& a:runs){
            double w=0;
            Mat B=at(a.M[k],r);
            for(int j=0;j<17;j++)for(int i=0;i<17;i++)w+=B[j][i]*left[i]*right[j];
            s+=w;s2+=w*w;largest=max(largest,w);
        }
        std::printf("L %d root %.7f jackknife %.7f mean %.7f ESS %.2f/%d max %.3f rho0 %.6g\n",
            L[k],z,jk,mean,s*s/s2,batches,largest/s,perron(at(pooled,0),right));
    }
    std::fflush(stdout);
}
}

namespace {
// At distances through 32 the prefix has either zero or one bin.
// The single-bin matrix uses the moments in check-local-pressure.py.
Mat ordinary(Test t){
    Mat T{};
    double x=t.b*h*std::sqrt(h/t.v);
    for(int i=0;i<17;i++)for(int j=0;j<17;j++){
        double c[]={1.,std::sqrt(2/std::acos(-1.))};
        double sum=0,power=1,poly=1;
        for(int k=0;k<60;k++){
            sum+=poly*c[k%2];
            c[k%2]/=k+2;
            power*=x*(16+i);
            poly=poly*x*(16+j)+power;
        }
        T[j][i]=sum*exp(t.ell())*t.end(16+j);
    }
    return T;
}
void selfcheck(){
    // Direct sum of cell scores against the prefix-sum recursion.
    Test t{.22,1.015};
    std::mt19937_64 rng(56208193);
    std::normal_distribution<> gaussian;
    for(int trial=0;trial<32;trial++){
        Path p;
        vector<double> d,y,u;
        for(int s=0;s<=127;s++){
            d.push_back(.04*std::abs(gaussian(rng)));
            y.push_back(.04*std::abs(gaussian(rng)));
            double f=s?dead:0.;
            for(int q=16;q<=min(32,s);q++){
                double score=u[s-q]+q*(y[s-q]+d[s])-A(q);
                for(int a=1;a<q;a++)score+=(q-2*a)*(y[s-q+a]-d[s-q+a]);
                f=max(f,score);
            }
            for(int r=0;r<32;r++){
                double g=dead;
                for(int q=max(16,r+1);q<=min(32,s);q++){
                    double score=u[s-q]+q*(y[s-q]+h*t.price)-A(q);
                    for(int a=1;a<q;a++)score+=(q-2*a)*(y[s-q+a]-d[s-q+a]);
                    g=max(g,score);
                }
                g+=max(16*(d[0]-t.price*h),32*(d[0]-t.price*h));
                if(s)check(std::abs(g-p.scalar(s,r,t.price))<1e-10);
            }
            u.push_back(f);
            check(std::abs(f-p.push(s,d.back(),y.back(),t).score)<1e-10);
        }
    }
    auto T=ordinary(t);
    // At L=1 and price zero there is only the crossing bin.
    // The largest incoming duration wins and q equals the whole span.
    double exactOne=0,observedOne=0;
    for(int j=0;j<17;j++)exactOne+=T[j][16];
    for(int b=0;b<12;b++){
        auto run=sample({t.b,t.v,true,0.},{1},4096,8,45071213+b);
        observedOne+=at(run.M[0],0)[0][0]/12;
    }
    double discrepancy=std::abs(observedOne/exactOne-1);
    std::printf("Scalar L 1 relative error %.6f\n",discrepancy);
    check(discrepancy<.03);
    for(int L:{1,17,32}){
        const int batches=16;
        Matrix pooled{};
        for(int j=0;j<batches;j++){
            auto a=sample(t,{L},2048,8,79010411+100*L+j);
            add(pooled,a.M[0],1./batches);
        }
        auto sampled=at(pooled,0);
        double error=0;
        for(int i=0;i<17;i++)for(int j=0;j<17;j++){
            double exact=(16+j>=L?T[j][i]:0.);
            for(int q=16;q<L;q++)exact+=T[q-16][i]*T[j][q-16];
            error=max(error,std::abs(sampled[j][i]/exact-1));
        }
        std::printf("L %d largest relative error %.6f\n",L,error);
        check(error<.04);
    }
    std::puts("Distance checks passed");
}
}
int main(int argc,char** argv){
    const vector<int> L{32768,40960,45056,47104,49152,57344,61440,65536,81920,98304};
    Test t{.065,1.005};
    if(argc==1)report(t,L,192,24,128,301865702);
    else if(argc==2 && std::string(argv[1])=="--check")selfcheck();
    else if(argc==2 && std::string(argv[1])=="--tilts"){
        report({.05,1.004},L,128,12,96,508104121);
        report({.08,1.006},L,128,12,96,508104253);
        report({.10,1.0075},L,128,12,96,508104309);
    } else if(argc==2 && std::string(argv[1])=="--stress"){
        report(t,L,64,16,256,409673055);
        report(t,L,512,12,64,409674197);
    } else if(argc==2 && std::string(argv[1])=="--scalar"){
        report({.065,1.005,true},{16384,20480,24576,26624,28672,30720,32768,40960,61440},
               192,24,128,873295718);
    } else return 2;
}
