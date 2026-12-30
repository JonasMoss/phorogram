// Increment bounds (EX) on a Gaussian cut lattice, at d=1.9 and zero price.
// g++ -O3 -std=c++17 local-extension.cpp -o local-extension
// ./local-extension --check   or   ./local-extension
// Conditional normal bounds are for exact arithmetic on the lattice only.
#define TRIPLE_LIBRARY
#include "local-triples.cpp"

namespace {
constexpr double gamma0 = .25;
constexpr int far = 11;
constexpr double cutoff = 8;
const double pi=std::acos(-1.);
struct Normal {
    // Probability, first moment and conditional mean on [l,r].
    double l,r,p,m1,mean;
};
double phi(double z){return std::exp(-.5*z*z)/std::sqrt(2*pi);}
double right(double z){return .5*std::erfc(z/std::sqrt(2.));}
vector<Normal> normal(int rate) {
    vector<Normal> v;
    for (int k=-int(cutoff)*rate;k<int(cutoff)*rate;++k) {
        double l=double(k)/rate,r=double(k+1)/rate;
        double p=l<0?right(-r)-right(-l):right(l)-right(r);
        double m=phi(l)-phi(r);
        require(p>0 && l<=m/p && m/p<=r);
        v.push_back({l,r,p,m,m/p});
    }
    return v;
}
struct Quad {
    double a,b,c;
    double at(double z) const {return (a*z+b)*z+c;}
};
struct Envelope {
    vector<Quad> q;
    double at(double z) const {
        double v=-inf;
        for (auto f:q) v=max(v,f.at(z));
        return v;
    }
    // Conditional bounds using Jensen, secants and two tail estimates.
    std::pair<double,double> integrate(const vector<Normal>& bins) const {
        double a=0,b=0;
        for (auto f:q) {
            require(f.a>=0);
            a=max(a,f.a);
            b=max(b,std::abs(f.b));
        }
        double K=cutoff, p=right(K), m=phi(K);
        double base=p*(at(-K)+at(K));
        double tail=2*(a*(K*m+(1-K*K)*p)+b*(m-K*p));
        double lo=base-tail,hi=base+tail;
        double left=at(-K);
        for (auto [l,r,mass,moment,mean]:bins) {
            lo+=mass*at(mean);
            double y=at(r);
            hi+=left*mass+(y-left)*(moment-l*mass)/(r-l);
            left=y;
        }
        require(lo<=hi+1e-8);
        return {lo,hi};
    }
};
struct TableRow {
    Envelope lower,upper;
    double rawlo=inf,rawhi=-inf;
};
struct Sample {
    int m;
    double z;
    vector<double> w;
    Sample(int m,Random& gen):m(m),w(far*m+1) {
        for (int i=m+1;i<=far*m;i+=2) {
            double r=std::sqrt(-2*(d/m)*std::log(gen.uniform()));
            double a=2*pi*gen.uniform();
            w[i]=w[i-1]+r*std::cos(a);
            w[i+1]=w[i]+r*std::sin(a);
        }
        double radius=std::sqrt(-2*std::log(gen.uniform()));
        z=radius*std::cos(2*pi*gen.uniform());
        w[0]=-z*std::sqrt(d);
    }

    // Compute all suffix values from every possible first cut.
    vector<TableRow> rows(double eta,bool check) const {
        int n=far*m;
        vector<vector<double>> suffix(n+1,vector<double>(m+1,-inf));
        vector<double> from_zero(n+1,-inf);
        auto score=[&](int i,int j) {
            double l=(j-i)*(d/m), v=w[j]-w[i];
            return (1-eta)*v*v/l-(1+eta)*l*l*l/12-l*(w[j]+w[i]);
        };
        vector<Quad> first;
        for (int i=m;i<=2*m;i++) {
            double l=i*(d/m);
            suffix[i][i-m]=0;
            from_zero[i]=score(0,i);
            first.push_back({(1-eta)*d/l,std::sqrt(d)*(l+2*(1-eta)*w[i]/l),
                             (1-eta)*w[i]*w[i]/l-(1+eta)*l*l*l/12-l*w[i]});
            require(std::abs(first.back().at(z)-from_zero[i])<1e-9);
        }
        for (int j=2*m;j<=n;j++) {
            for (int i=max(m,j-2*m);i<=j-m;i++) {
                double v=score(i,j);
                from_zero[j]=max(from_zero[j],from_zero[i]+v);
                for (int k=0;k<=m;k++) suffix[j][k]=max(suffix[j][k],suffix[i][k]+v);
            }
        }
        vector<TableRow> out(far+1);
        for(int length=5;length<=far;length++) {
            auto& row=out[length];
            int l=(length-2)*m,r=length*m;
            for(int j=l;j<=r;j++) {
                double u=from_zero[j]-suffix[j][0];
                row.rawlo=min(row.rawlo,u);
                row.rawhi=max(row.rawhi,u);
            }
            for(int k=0;k<=m;k++) {
                double lo=inf,hi=-inf;
                for(int j=l;j<=r;j++) {
                    double v=suffix[j][k]-suffix[j][0];
                    lo=min(lo,v);hi=max(hi,v);
                }
                auto f=first[k];
                row.lower.q.push_back({f.a,f.b,f.c+lo});
                row.upper.q.push_back({f.a,f.b,f.c+hi});
            }
            require(row.lower.at(z)<=row.rawlo+1e-8);
            require(std::abs(row.upper.at(z)-row.rawhi)<1e-8);
            if(length>5) {
                const auto& last=out[length-1];
                require(last.rawlo<=row.rawlo+1e-8 && row.rawhi<=last.rawhi+1e-8);
                for(int k=0;k<=m;k++) {
                    require(last.lower.q[k].c<=row.lower.q[k].c+1e-8);
                    require(row.upper.q[k].c<=last.upper.q[k].c+1e-8);
                }
            }
            if(check) for(int j=l;j<=r;j++) for(int k=0;k<=m;k++) {
                // Exponential direct enumeration, only used on small grids.
                double best=-inf;
                auto visit=[&](auto&& self,int i,double val)->void {
                    if(i==j) best=max(best,val);
                    for(int u=i+m;u<=min(j,i+2*m);++u) self(self,u,val+score(i,u));
                };
                visit(visit,m+k,0);
                require(std::abs(suffix[j][k]-best)<1e-8);
            }
        }
        return out;
    }
};

void check() {
    auto bins=normal(64);
    for (Quad q:vector<Quad>{{0,0,3},{.5,-1,2},{1,7,-3}}) {
        auto [l,r]=Envelope{{q}}.integrate(bins);
        require(l<=q.a+q.c+1e-10 && r>=q.a+q.c-1e-10);
    }
    auto [l,r]=Envelope{{{0,1,0},{0,-1,0}}}.integrate(bins);
    require(l<=std::sqrt(2/pi)+1e-10 && r>=std::sqrt(2/pi)-1e-10);
    Random gen{9173};
    for(int m:{1,2,3}) for(int k=0;k<8;k++) {
        Sample s(m,gen);
        for(double eta:{-1.,-gamma0,0.,gamma0,1.}) {
            auto result=s.rows(eta,true);
            for(int j=5;j<=far;j++) for(auto e:{result[j].lower,result[j].upper}) {
                auto [a,b]=e.integrate(bins);
                auto [c,f]=e.integrate(normal(128));
                require(a<=c+1e-8 && f<=b+1e-8);
            }
        }
    }
    std::puts("Extension checks passed");
}
struct Stats {
    double x=0,y=0;
    void add(double a){x+=a; y+=a*a;}
    void print(int n) const {
        double v=x/n;
        std::printf(",%.7f,%.7f",v,std::sqrt(max(0.,(y/n-v*v)/(n-1))));
    }
};
void experiment(int m) {
    auto bins=normal(128);
    Random gen{7231143u+unsigned(m)};
    constexpr int n=4096;
    Stats out[far+1][5];
    for(int k=0;k<n;k++) {
        Sample s(m,gen);
        auto orig=s.rows(0,false),up=s.rows(gamma0,false),down=s.rows(-gamma0,false);
        for(int length:{7,8,9,10,11}) {
            const auto& o=orig[length];
            double p=up[length].rawhi;
            auto a=o.lower.integrate(bins);
            auto b=up[length].upper.integrate(bins);
            auto c=down[length].upper.integrate(bins);
            double scale=gamma0*d;
            auto* row=out[length];
            row[0].add((o.rawlo-p)/scale);
            row[1].add((o.lower.at(s.z)-p)/scale);
            row[2].add((a.first-b.second)/scale);
            row[3].add((a.second-a.first+b.second-b.first)/scale);
            row[4].add((c.second-a.first)/scale);
        }
    }
    for(int length:{7,8,9,10,11}) {
        std::printf("%d,%d",m,length);
        for(auto& v:out[length])v.print(n);
        std::puts("");
    }
    std::fflush(stdout);
}
} // namespace

int main(int argc,char** argv) {
    if (argc==2 && std::string(argv[1])=="--check") {
        check();
        return 0;
    }
    if(argc!=1) return 2;
    std::puts("grid,length,raw,se,shared,se,integrated,se,slack,se,upper,se");
    for(int m:{4,8,16,32}) experiment(m);
}
