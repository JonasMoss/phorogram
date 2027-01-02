// Conditional lattice diagnostic for (BB) at d=1.9 and zero price.
// g++ -O3 -std=c++17 local-bridge.cpp -o local-bridge
// ./local-bridge --check    or    ./local-bridge
#define TRIPLE_LIBRARY
#include "local-triples.cpp"

namespace {
constexpr int radius=7;
constexpr double tilt=.75, scale=2*d*tilt, base=d*d/12, mesh=1./32;
const double pi=std::acos(-1.);
struct Band {double lo, hi;};
struct Quad {
    double a,b,c;
    double at(double x) const {return (a*x+b)*x+c;}
    bool impose(double z, Band& range) const {
        double det=b*b+4*a*(z-c);
        if (det<=0) return false;
        double r=std::sqrt(det);
        range.lo=max(range.lo,(-b-r)/(2*a));
        range.hi=min(range.hi,(-b+r)/(2*a));
        return range.lo<range.hi;
    }
};
struct Envelope {
    double constant;
    vector<vector<Quad>> arcs;
    Envelope(int m,double c) : constant(c), arcs(m-1) {}
    double at(const vector<double>& x) const {
        double y=constant;
        for (size_t i=0;i<x.size();++i)
            for (auto q:arcs[i]) y=max(y,q.at(x[i]));
        return y;
    }
    bool impose(double z, vector<Band>& ranges) const {
        if (z<constant) return false;
        for (size_t i=0;i<ranges.size();++i)
            for (auto q:arcs[i]) if (!q.impose(z,ranges[i])) return false;
        return true;
    }
};

// Standard bridge in units of one step's standard deviation.
// Integrate the product of Gaussian transition densities by a forward pass.
double probability(const vector<Band>& ranges) {
    constexpr double x[]={.125233408511468915,.367831498998180194,.587317954286617447,
                          .769902674194304687,.904117256370474857,.981560634246719251};
    constexpr double w[]={.249147045813402785,.233492536538354809,.203167426723065922,
                          .160078328543346226,.106939325995318431,.047175336386511827};
    struct Node {double x,mass;};
    vector<Node> prev{{0,1}},next;
    auto density=[&](double at) {
        double v=0;
        for (auto item:prev) {
            double z=item.x-at;
            v+=item.mass*std::exp(-.5*z*z);
        }
        return v/std::sqrt(2*pi);
    };
    for (auto band:ranges) {
        int pieces=int(std::ceil((band.hi-band.lo)/4));
        if (pieces<=0) return 0;
        double half=(band.hi-band.lo)/(2*pieces);
        next.clear();
        for (int i=0;i<pieces;++i) {
            for (int j=0;j<6;++j) for (int sign:{-1,1}) {
                double u=band.lo+(2*i+1+sign*x[j])*half;
                next.push_back({u,half*w[j]*density(u)});
            }
        }
        next.swap(prev);
    }
    return density(0)*std::sqrt(2*pi*(ranges.size()+1));
}

vector<double> noise(int m, Random& random) {
    vector<double> w(2*m*radius+1);
    for (int i=1;i<int(w.size());i+=2) {
        double r=std::sqrt(-2*(d/m)*std::log(random.uniform()));
        double a=2*pi*random.uniform();
        w[i]=w[i-1]+r*std::cos(a);
        w[i+1]=w[i]+r*std::sin(a);
    }
    return w;
}

struct Trial {
    Envelope low,high;
    vector<double> residual;
    double min_secant=inf;
    // Full-path scores are used for checks only, never in the envelopes.
    Trial(int m,const vector<double>& w) : low(m,0),high(m,-inf),residual(m-1) {
        int n=int(w.size())-1, left=(n-m)/2, right=left+m;
        double step=d/m;
        Table A(n,inf),B(n),q0(n),q1(n);
        auto score=[&](int i,int j,double x,double y,int g) {
            double length=(j-i)*step, N=(y-x)*(y-x)/length, C=length*length*length/12;
            int overlap=max(0,min(j,n/2+m)-max(i,n/2-m));
            // Subtract a term depending only on the outer endpoints.
            return N-C-length*(x+y)-g*tilt*overlap/(j-i)*(N+C);
        };
        for (int i=0;i<=n-m;++i) for (int j=i+m;j<=min(n,i+2*m);++j) {
            q0[i][j]=score(i,j,w[i],w[j],0);
            q1[i][j]=score(i,j,w[i],w[j],1);
        }
        Table p0(n),p1(n),r0(n),r1(n);
        for (int a=0;a<=2*m;++a) {
            p0[a][a]=p1[a][a]=r0[a][n-a]=r1[a][n-a]=0;
            for (int i=a;i<=n-m;++i) for (int j=i+m;j<=min(n,i+2*m);++j) {
                p0[a][j]=max(p0[a][j],p0[a][i]+q0[i][j]);
                p1[a][j]=max(p1[a][j],p1[a][i]+q1[i][j]);
                r0[a][n-j]=max(r0[a][n-j],r0[a][n-i]+q0[n-j][n-i]);
                r1[a][n-j]=max(r1[a][n-j],r1[a][n-i]+q1[n-j][n-i]);
            }
        }
        double high_check=-inf,low_check=inf;
        for (int a=0;a<=2*m;++a) for (int b=0;b<=2*m;++b) {
            double v=-inf,u=-inf;
            for (int i=right-2*m;i<=left;++i) for (int j=right;j<=i+2*m;++j) {
                v=max(v,p0[a][i]+q0[i][j]+r0[b][j]);
                u=max(u,p1[a][i]+q1[i][j]+r1[b][j]);
            }
            high.constant=max(high.constant,(u-v)/scale);
            for (int i=left+1-2*m;i<right-m;++i)
                for (int j=max(i+2*m,left+1+m);j<=min(i+4*m,right-1+2*m);++j) {
                    A[i][j]=min(A[i][j],p0[a][i]+r0[b][j]-v);
                    B[i][j]=max(B[i][j],p1[a][i]+r1[b][j]-v);
                }
            min_secant=min(min_secant,(p0[a][n-b]-p1[a][n-b])/scale);
            high_check=max(high_check,(p1[a][n-b]-v)/scale);
            low_check=min(low_check,(p0[a][n-b]-v)/scale);
        }
        for (int t=left+1;t<right;++t) {
            int slot=t-left-1;
            double lin=(w[left]*(right-t)+w[right]*(t-left))/m;
            residual[slot]=(w[t]-lin)/std::sqrt(step);
            for (int i=t-2*m;i<=t-m;++i) for (int j=t+m;j<=t+2*m;++j) {
                for (int g=0;g<=1;++g) {
                    auto value=[&](int z) {
                        double y=lin+z*std::sqrt(step);
                        return ((g?B:A)[i][j]+score(i,t,w[i],y,g)+score(t,j,y,w[j],g))/scale;
                    };
                    double l=value(-1),c=value(0),r=value(1),a=.5*(l+r)-c;
                    require(a>0);
                    (g?high:low).arcs[slot].push_back({a,.5*(r-l),c});
                }
            }
        }
        require(low.at(residual)<=low_check+1e-8);
        require(std::abs(high.at(residual)-high_check)<1e-8);
    }
    // Same finite lower sum on the realised bridge and by quadrature.
    std::array<double,4> statistics() const {
        int m=int(residual.size())+1;
        double K=3*std::sqrt(m),l=low.at(residual),u=high.at(residual);
        double sampled=base,integrated=base;
        for (int k=-128;k<128;++k) {
            double z=k*mesh,s=z+mesh+base;
            if (u<=z && l>s) sampled+=mesh;
            vector<Band> band(m-1,{-K,K});
            if (!high.impose(z,band)) continue;
            double v=probability(band);
            if (low.impose(s,band)) v-=probability(band);
            integrated+=mesh*v;
        }
        require(sampled<=max(base,l-u)+1e-8 && l-u<=min_secant+1e-8);
        return {min_secant,max(base,l-u),sampled,integrated};
    }
};

void check() {
    for (int m:{2,4,8,16}) {
        double K=3*std::sqrt(m);
        for (int i=1;i<m;++i) {
            vector<Band> box(m-1,{-K,K});
            double s=std::sqrt(double(i)*(m-i)/m);
            box[i-1]={-.7*s,.9*s};
            double exact=.5*(std::erf(.9/std::sqrt(2.))+std::erf(.7/std::sqrt(2.)));
            require(std::abs(probability(box)-exact)<2e-6);
            box[i-1]={-K,0};
            for(int j=i+1;j<m;++j) {
                box[j-1]={-K,0};
                double corr=std::sqrt(double(i)*(m-j)/(double(j)*(m-i)));
                require(std::abs(probability(box)-.25-std::asin(corr)/(2*pi))<2e-6);
                box[j-1]={-K,K};
            }
        }
        Random random{3927};
        for (int k=0;k<20;++k) {
            auto w=noise(m,random);
            Trial before(m,w);
            int left=(int(w.size())-1-m)/2;
            for (int i=1;i<m;++i) w[left+i]+=2*random.uniform()-1;
            Trial after(m,w);
            for (auto x:{before.residual,after.residual}) {
                require(before.low.at(x)==after.low.at(x));
                require(before.high.at(x)==after.high.at(x));
            }
        }
    }
}
} // namespace

int main(int argc,char**argv) {
    if (argc==2 && std::string(argv[1])=="--check") {
        check();
        std::puts("Bridge checks passed");
        return 0;
    }
    require(argc==1);
    std::puts("grid,trials,secant,se,envelope,se,sampled,se,integrated,se,difference,se");
    for(int m:{4,8,16}) {
        Random random{127713u+unsigned(m)};
        int n=1200;
        double sum[5]={},sq[5]={};
        for (int i=0;i<n;++i) {
            auto values=Trial(m,noise(m,random)).statistics();
            for (int j=0;j<5;++j) {
                double v=j<4?values[j]:values[3]-values[2];
                sum[j]+=v;
                sq[j]+=v*v;
            }
        }
        std::printf("%d,%d",m,n);
        for (int j=0;j<5;++j) {
            double mean=sum[j]/n;
            std::printf(",%.6f,%.6f",mean,std::sqrt((sq[j]/n-mean*mean)/(n-1)));
        }
        std::puts("");
        std::fflush(stdout);
    }
}
