// Importance sampling for the grouped duration matrix of knot-noise.md.
// g++ -O3 -std=c++17 local-groups.cpp -o local-groups
// ./local-groups --check  or  ./local-groups  or  ./local-groups --wider
// Simulation only. Roots and tuning are nonlinear in the sampled matrix.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdio>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using std::exp;
using std::max;
using std::min;
using std::vector;
constexpr double h=1.9/16;
constexpr int a=21; // Both end durations in the proposal.
using Vec=std::array<double,17>;
using Mat=std::array<Vec,17>;
void check(bool ok){if(!ok)throw std::runtime_error("group check failed");}
double sq(double x){return x*x;}
double A(int q){return h*h*h*q*q*q/6;}
double C(int q){return h*h*h*q*(q-1)*(q-2)/6;}

struct Tilt {
    double b,v;
    double ell() const {return 1.5*(v-1-std::log(v));}
    double t() const {return b*h*std::sqrt(h/v);}
    double M(int p,int q) const {
        // Same series as check-local-pressure.py. Floating point throughout.
        double c[]={1.,std::sqrt(2/std::acos(-1.))},u=t(),sum=0,poly=1,power=1;
        for(int i=0;i<60;i++) {
            sum+=poly*c[i%2];
            c[i%2]/=i+2;
            power*=p*u;
            poly=poly*q*u+power;
        }
        return sum;
    }
    double end(int q,double z) const {
        // Final bin with its cut cell already included in the sampled prefix.
        return exp((q-1)*ell()-b*(A(q)+z*h*q)+b*b*C(q)/v);
    }
    Mat matrix(double z) const {
        Mat T{};
        for(int i=0;i<17;i++)for(int j=0;j<17;j++)
            T[i][j]=M(16+i,16+j)*exp(ell())*end(16+j,z);
        return T;
    }
};

struct Sample {
    int s;
    double d,y,R,best,ratio,chosen;
};

struct Sampler {
    int n;
    Tilt u;
    double z,normalizer;
    Mat T;
    vector<Vec> back;
    std::mt19937_64 engine;
    std::normal_distribution<double> gaussian;
    std::uniform_real_distribution<double> uniform;
    vector<double> D,Y,W,I,f,g,nf,ng;

    Sampler(int k,Tilt u,double z,unsigned seed):
        n(k-1),u(u),z(z),T(u.matrix(z)),back(n+1),engine(seed),
        D(32*n+1),Y(D),W(D),I(D),f(D),g(D),nf(D),ng(D) {
        for(int i=0;i<17;i++)back[0][i]=u.M(i+16,a);
        for(int t=1;t<=n;t++)for(int i=0;i<17;i++)for(int j=0;j<17;j++)
            back[t][i]+=T[i][j]*back[t-1][j];
        normalizer=exp(u.ell())*back[n][a-16];
    }
    double edge(int i,int q) const {
        double x=q*h*(Y[i]+D[i+q])-A(q);
        for(int j=1;j<q;j++)x+=(q-2*j)*h*(Y[i+j]-D[i+j]);
        return x;
    }
    void enumerate(int t,int s,int i,double x,double& best,double& sum) const {
        if(!t){best=max(best,x);sum+=exp(u.b*x);return;}
        for(int q=max(16,s-i-32*(t-1));q<=min(32,s-i-16*(t-1));q++)
            enumerate(t-1,s,i+q,x+edge(i,q),best,sum);
    }
    Sample next(bool test=false) {
        // Draw n durations and their cells, plus the cut at s.
        const double sigma=std::sqrt(h/u.v);
        int s=0,p=a;
        double chosen=0;
        for(int t=n;t>=0;t--) {
            int q=a;
            if(t) {
                double x=uniform(engine)*back[t][p-16];
                for(q=16;q<32;q++)if((x-=T[p-16][q-16]*back[t-1][q-16])<=0)break;
            }
            // Reject from a Maxwell radius with variance parameter two.
            for(;;) {
                double r=0;
                for(int j=0;j<3;j++)r+=sq(gaussian(engine));
                double l=std::sqrt(2*r),d=uniform(engine)*l,y=l-d;
                if(uniform(engine)<exp(u.t()*(p*d+q*y)-l*l/4-sq(u.t()*max(p,q)))) {
                    D[s]=sigma*d;Y[s]=sigma*y;break;
                }
            }
            if(t<n)chosen+=edge(s-p,p);
            if(!t)break;
            for(int j=1;j<q;j++) {
                double x=gaussian(engine)+u.t()*(q-2*j);
                double l=std::sqrt(x*x-2*std::log1p(-uniform(engine)));
                D[s+j]=sigma*(l-x)/2;Y[s+j]=sigma*(l+x)/2;
            }
            s+=q;p=q;
        }
        double R=0,w=0;
        for(int i=0;i<=s;i++) {
            R+=.5*(3-sq(D[i]+Y[i])/h);
            W[i]=w-D[i];I[i]=(i?I[i-1]:0)+2*h*w;
            w+=Y[i]-D[i];
        }
        // Same cells for every competing path. Prefix sums give edge in O(1).
        f[0]=0;g[0]=1;
        int lo=0,hi=0;
        for(int t=1;t<=n;t++) {
            int L=max(16*t,s-32*(n-t)),U=min(32*t,s-16*(n-t));
            for(int j=L;j<=U;j++) {
                double best=-1e300,total=0;
                for(int i=max(lo,j-32);i<=min(hi,j-16);i++) {
                    int q=j-i;
                    double x=I[j]-I[i]-q*h*(W[j]+W[i])-A(q);
                    best=max(best,f[i]+x);
                    total+=g[i]*exp(u.b*x);
                }
                nf[j]=best;ng[j]=total;
            }
            lo=L;hi=U;f.swap(nf);g.swap(ng);
        }
        if(test) {
            double best=-1e300,sum=0;
            enumerate(n,s,0,0,best,sum);
            check(std::abs(best-f[s])<1e-9 && std::abs(sum/g[s]-1)<1e-9);
        }
        double ratio=exp(u.b*f[s])/g[s];
        check(ratio>0 && ratio<=1+1e-9 && f[s]>=chosen-1e-9);
        return {s,D[0]*h,Y[s]*h,R,f[s],ratio,chosen};
    }
};

double perron(const Mat& M,Vec& v,bool transpose=false) {
    v.fill(1);
    for(int iter=0;iter<100;iter++) {
        Vec x{};
        for(int i=0;i<17;i++)for(int j=0;j<17;j++)
            x[i]+=(transpose?M[j][i]:M[i][j])*v[j];
        double lo=1e300,hi=0;
        for(int i=0;i<17;i++) {
            lo=min(lo,x[i]/v[i]);hi=max(hi,x[i]/v[i]);
        }
        if(hi<=lo*(1+1e-12))return hi;
        for(int i=0;i<17;i++)v[i]=x[i]/x[0];
    }
    throw std::runtime_error("Perron iteration did not converge");
}


struct Batch {
    Sampler sampler;
    vector<Sample> data;
    Batch(int k,Tilt u,double z,int N,unsigned seed,bool test=false):
        sampler(k,u,z,seed) {
        for(int i=0;i<N;i++)data.push_back(sampler.next(test && i<100));
    }
    // Reweight at the target tilt. The proposal has both durations a.
    Vec factors(Tilt u,double x) const {
        Vec r;
        r[0]=exp(x*(16*u.b-a*sampler.u.b));
        double step=exp(x*u.b);
        for(int i=1;i<17;i++)r[i]=r[i-1]*step;
        return r;
    }
    double weight(const Sample& x,Tilt u,double z,bool sum=false) const {
        return (sum?1:x.ratio)*exp((u.b-sampler.u.b)*(sum?x.chosen:x.best)
            +(u.v-sampler.u.v)*x.R+(sampler.u.b*sampler.z-u.b*z)*h*x.s);
    }
    struct Result {double root,ess,largest;};
    Result estimate(Tilt u,bool diagnostic=false,bool sum=false) const {
        // Collect each span once. Only its common exponential and final-bin
        // factors change during the search in z.
        double z0=sampler.z;
        vector<Mat> bySpan(32*sampler.n+1);
        for(auto& x:data) {
            auto& K=bySpan[x.s];
            auto L=factors(u,x.d),R=factors(u,x.y);
            double w=weight(x,u,z0,sum)*sampler.normalizer/data.size();
            for(int i=0;i<17;i++) {
                double c=L[i]*w;
                for(int j=0;j<17;j++)K[i][j]+=c*R[j];
            }
        }
        Mat M;
        Vec right,left;
        auto radius=[&](double z) {
            M={};
            for(int s=16*sampler.n;s<=32*sampler.n;s++) {
                if(!bySpan[s][0][0])continue;
                double f=exp(u.b*(z0-z)*h*s);
                for(int i=0;i<17;i++)for(int j=0;j<17;j++)
                    M[i][j]+=f*bySpan[s][i][j];
            }
            for(int j=0;j<17;j++) {
                double f=u.end(16+j,z);
                for(int i=0;i<17;i++)M[i][j]*=f;
            }
            return perron(M,right);
        };
        double low=z0-.25,high=z0+.25;
        check(radius(low)>1 && radius(high)<1);
        for(int it=0;it<36;it++) {
            double mid=(low+high)/2;
            if(radius(mid)>1)low=mid;else high=mid;
        }
        double z=(low+high)/2;
        if(!diagnostic)return {z,0,0};
        check(std::abs(radius(z)-1)<1e-8);
        check(std::abs(perron(M,left,true)-1)<1e-8);
        for(int i=0;i<17;i++)right[i]*=u.end(16+i,z);
        double m=0,s=0,largest=0;
        for(auto& x:data) {
            auto L=factors(u,x.d),R=factors(u,x.y);
            double l=0,r=0;
            for(int i=0;i<17;i++){l+=L[i]*left[i];r+=R[i]*right[i];}
            double w=weight(x,u,z,sum)*l*r;
            m+=w;s+=w*w;largest=max(largest,w);
        }
        return {z,m*m/s,largest/m};
    }
    Tilt pilot() const {
        Tilt u=sampler.u;
        // Two local Newton steps on training draws only.
        for(int i=0;i<2;i++) {
            double db=.005,dv=.001,f[3][3];
            for(int j=0;j<3;j++)for(int k=0;k<3;k++)
                f[j][k]=estimate({u.b+(j-1)*db,u.v+(k-1)*dv}).root;
            double p=(f[2][1]-f[0][1])/2,q=(f[1][2]-f[1][0])/2;
            double xx=f[2][1]+f[0][1]-2*f[1][1],yy=f[1][2]+f[1][0]-2*f[1][1];
            double xy=(f[2][2]+f[0][0]-f[2][0]-f[0][2])/4,det=xx*yy-xy*xy;
            check(xx>0 && det>0);
            u.b+=db*(xy*q-p*yy)/det;u.v+=dv*(xy*p-xx*q)/det;
            check(u.b>0 && u.v>0);
        }
        return u;
    }
};

void selfcheck() {
    Tilt u{1.07,1.11};
    Vec v;
    double lo=1.468,hi=1.469;
    check(perron(u.matrix(lo),v)>1 && perron(u.matrix(hi),v)<1);
    for(int i=0;i<36;i++) {
        double mid=(lo+hi)/2;
        if(perron(u.matrix(mid),v)>1)lo=mid;else hi=mid;
    }
    // Check the full seven-bin recurrence too, including the denominator.
    Sampler seven(7,{.785,1.073},1.243,99128);
    for(int i=0;i<5;i++)seven.next(true);
    for(int k:{2,3,4,7}) {
        // Sum in place of max must recover the one-bin root for every k.
        Batch test(k,{1.04,1.10},1.46,32768,68123+k,k<7);
        double total=test.estimate(u,false,true).root;
        double best=test.estimate(u).root;
        if(k==2)check(std::abs(total-best)<1e-10);
        else check(best<total);
        check(std::abs(total-lo)<.002);
        std::printf("k=%d exact power %.7f sampled sum %.7f max %.7f\n",k,lo,total,best);
    }
}

void run(int k,Tilt u,double z,int N,int repeats) {
    unsigned seed=15398021+1000*k;
    auto pilot=Batch(k,u,z,N,seed).pilot();
    double first=0,second=0,ess=1,largest=0;
    std::printf("k=%d beta=%.6f v=%.6f N=%d batches=%d\n",k,pilot.b,pilot.v,N,repeats);
    for(int i=1;i<=repeats;i++) {
        auto r=Batch(k,u,z,N,seed+i).estimate(pilot,true);
        first+=r.root;second+=sq(r.root);
        ess=min(ess,r.ess/N);largest=max(largest,r.largest);
        std::printf("  %.7f",r.root);
        std::fflush(stdout);
    }
    first/=repeats;
    double se=std::sqrt((second/repeats-sq(first))/(repeats-1));
    std::printf("\nmean=%.7f se=%.7f min_ess_frac=%.4f max_share=%.5f\n",first,se,ess,largest);
}
}

int main(int argc,char** argv) {
    if(argc==2 && std::string(argv[1])=="--check")selfcheck();
    else if(argc==2 && std::string(argv[1])=="--wider") {
        run(3,{.97,1.097},1.386,32768,8);
        run(6,{.82,1.078},1.266,32768,8);
        run(12,{.68,1.061},1.176,32768,8);
        run(16,{.63,1.056},1.144,32768,8);
    } else if(argc==1)run(7,{.785,1.073},1.243,65536,8);
    else return 2;
    return 0;
}
