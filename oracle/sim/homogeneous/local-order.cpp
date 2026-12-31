// Correction (MO) for reversed minimum phases, d=1.9 and zero price.
// g++ -O3 -std=c++17 local-order.cpp -o local-order
// ./local-order --check    or    ./local-order
#define TRIPLE_LIBRARY
#include "local-triples.cpp"

namespace {
constexpr int levels=128, rounds=24;
const double pi=std::acos(-1.);

struct Side {
    double H,L,r; // Pin height, duration, fraction traversed from the minimum.
    double survival(double z) const {
        if (z<=0) return 1;
        if (z>=H) return 0;
        double s=std::sqrt(r*(1-r)*L);
        double a=.5*std::erfc((z-r*H)/(std::sqrt(2.)*s));
        double b=.5*std::erfc((z-r*(2*z-H))/(std::sqrt(2.)*s));
        return a-(2*z/H-1)*std::exp(2*z*(H-z)/L)*b;
    }
};

struct Cell {double u,drop,rise,w;};
vector<Cell> draw(int n,double h,Random& random) {
    vector<Cell> cells(n+1);
    double w=0;
    for (auto& cell:cells) {
        double t=std::sin(pi*.5*random.uniform());
        double u=min(t*t,std::nextafter(1.,0.));
        double a=std::sqrt(-2*h*u*std::log(random.uniform()));
        double b=std::sqrt(-2*h*(1-u)*std::log(random.uniform()));
        cell={u,a,b,w-a};
        w+=b-a;
    }
    return cells;
}

struct Prices {
    double step=0;
    std::array<double,levels+1> cdf{},charge{};
    void setup(Side left,Side right,double a,double b) {
        step=min(a*left.H,b*right.H)/levels;
        for (int j=1;j<=levels;j++) {
            double z=step*j;
            double prob=1-left.survival(z/a)*right.survival(z/b);
            require(std::isfinite(prob)&&prob>=cdf[j-1]-1e-9&&prob<=1+1e-9);
            cdf[j]=j==levels?1.:min(1.,max(cdf[j-1],prob));
            charge[j]=charge[j-1]+step*cdf[j]; // Right sum for phi.
        }
    }
    int quantile(double mass) const {
        if (!step) return 0;
        return int(std::lower_bound(cdf.begin(),cdf.end(),min(1.,mass))-cdf.begin());
    }
};

// On the upper graph subtract the selected prices only on m-step edges.
struct Graph {
    int m,n;
    Table edge;
    Graph(int m,const vector<Cell>& c,int start,int n)
        :m(m),n(n),edge(n) {
        for (int i=0;i<=n-m;i++) {
            for (int j=i+m;j<=min(n,i+2*m);j++) {
                double l=(j-i)*(d/m);
                edge[i][j]=-l*l*l/6-l*(c[start+i].w+c[start+j].w);
            }
        }
    }
    double score(int i,int j,const vector<double>& p) {
        return edge[i][j]-(j==i+m?p[i]:0.);
    }
    void fill(Table& result,Table& parent,const vector<double>& p) {
        for (int a=0;a<2*m;a++) {
            std::fill(result[a],result[a]+n+1,-inf);
            result[a][a]=0;
            for (int i=a;i<=n-m;i++) {
                for (int j=i+m;j<=min(n,i+2*m);j++) {
                    double value=result[a][i]+score(i,j,p);
                    if (value>result[a][j]) {
                        result[a][j]=value;
                        parent[a][j]=i;
                    }
                }
            }
        }
    }
    double brute(int i,int end,const vector<double>& p) {
        if (i==end) return 0;
        double value=-inf;
        for (int j=i+m;j<=min(i+2*m,end);j++)
            value=max(value,score(i,j,p)+brute(j,end,p));
        return value;
    }
};

struct Witness {double gap=inf;int a=-1,b=-1;};
Witness weakest(int m,int n,Table& base,Table& priced) {
    Witness result;
    for (int a=0;a<2*m;++a) {
        for (int b=n-2*m+1;b<=n;++b) {
            double gap=base[a][b]-priced[a][b];
            if (gap<result.gap) result={gap,a,b};
        }
    }
    return result;
}

double correction(int m,const vector<Cell>& c) {
    int n=int(c.size())-1;
    require(n>=5*m);
    double h=d/m;
    auto reversed=[&](int i){return c[i].u>c[i+m].u;};
    vector<Prices> prices(n+1);
    for (int i=2*m;i<=n-3*m;i++) {
        if (!reversed(i)) continue;
        auto& a=c[i];
        auto& b=c[i+m];
        double distance=.5*(a.u-b.u);
        Side left{a.drop,h*a.u,distance/a.u};
        Side right{b.rise,h*(1-b.u),distance/(1-b.u)};
        prices[i].setup(left,right,reversed(i-m)?d:2*d,reversed(i+m)?d:2*d);
    }

    Graph graph(m,c,0,n);
    Table base(n),priced(n),parent(n);
    vector<double> p(n+1),mass(n+1);
    graph.fill(base,parent,p);
    double best=0;
    // Each price vector alone gives a test. Track a weighted average of
    // the charged-edge indicators of the successive weakest witnesses.
    for (int k=0;k<rounds;k++) {
        double charge=0;
        for (int i=2*m;i<=n-3*m;i++) {
            int index=prices[i].quantile(mass[i]);
            p[i]=index*prices[i].step;
            charge+=prices[i].charge[index];
        }
        graph.fill(priced,parent,p);
        auto w=weakest(m,n,base,priced);
        require(w.gap>=-1e-9);
        best=max(best,w.gap-charge);
        double rate=2./(k+2);
        for (double& x:mass) x*=1-rate;
        for (int j=w.b;j>w.a;) {
            int i=int(parent[w.a][j]);
            if (j-i==m) mass[i]+=rate;
            j=i;
        }
    }
    return best/((n-2*m+1)*h);
}

// Independent integration of the killed transition formula.
double killed(const Side& a,double z) {
    auto phi=[](double t,double x){return std::exp(-x*x/(2*t))/std::sqrt(2*pi*t);};
    double sum=0,dt=(a.H+12*std::sqrt(a.L)-z)/16384;
    double t=a.r*a.L,v=a.L-t;
    for (int i=0;i<16384;i++) {
        double x=z+(i+.5)*dt;
        sum+=dt*x*phi(t,x)*(phi(v,a.H-x)-phi(v,a.H+x-2*z));
    }
    return sum/(a.r*a.H*phi(a.L,a.H));
}

// Two consecutive windows share exactly one 2m-site strip. For arbitrary
// simulated edge losses compare the sum of the two pointwise deductions
// to the exhaustive difference on the whole span.
void check_windows(Random& random) {
    constexpr int m=2,n=12,shift=n-2*m+1,end=n+shift;
    auto c=draw(end,d/m,random);
    vector<double> full(end+1),zero(end+1);
    vector<int> used(end+1);
    double total=0;
    for (int start:{0,shift}) {
        Graph graph(m,c,start,n);
        Table base(n),priced(n),parent(n);
        vector<double> p(n+1);
        double charge=0;
        for (int i=2*m;i<=n-3*m;i++) {
            require(!used[start+i]);
            used[start+i]=1;
            p[i]=random.uniform();
            full[start+i]=random.uniform();
            charge+=max(0.,p[i]-full[start+i]);
        }
        graph.fill(base,parent,zero);
        graph.fill(priced,parent,p);
        auto w=weakest(m,n,base,priced);
        double brute=inf;
        for (int a=0;a<2*m;++a) for (int b=shift;b<=n;++b) {
            double exact=graph.brute(a,b,zero)-graph.brute(a,b,p);
            require(std::abs(exact-(base[a][b]-priced[a][b]))<1e-9);
            brute=min(brute,exact);
        }
        require(std::abs(brute-w.gap)<1e-9);
        total+=max(0.,w.gap-charge);
    }
    Graph graph(m,c,0,end);
    require(graph.brute(0,end,zero)-graph.brute(0,end,full)>=total-1e-9);
}

// A convex height sequence with two kinks forces the same priced
// edge for every pair of endpoints. Check this before averaging.
void check_kinks() {
    constexpr int m=3,n=7*m-2,q=3*m-1;
    vector<Cell> cells(n+1);
    for (int i=0;i<=n;++i)
        cells[i].w=50.*(std::abs(i-q)+std::abs(i-q-m)-8*m);
    Graph graph(m,cells,0,n);
    Table base(n),priced(n),parent(n);
    vector<double> p(n+1);
    graph.fill(base,parent,p);
    p[q]=.25;
    graph.fill(priced,parent,p);
    for (int a=0;a<2*m;a++) for (int b=n-2*m+1;b<=n;b++)
        require(std::abs(base[a][b]-priced[a][b]-.25)<1e-8);
    Graph shorter(m,cells,0,n-1);
    std::fill(p.begin(),p.end(),0.);
    shorter.fill(base,parent,p);
    for (int i=2*m;i<=n-1-3*m;i++) p[i]=.25;
    shorter.fill(priced,parent,p);
    require(std::abs(weakest(m,n-1,base,priced).gap)<1e-8);
}

void check() {
    check_kinks();
    for (double h:{.25,1.,2.3}) for (double r:{.05,.3,.7,.95}) {
        Side side{h,1.,r};
        for (double z:{0.,.1*h,.5*h,.9*h,h})
            require(std::abs(killed(side,z)-side.survival(z))<2e-6);
    }
    Random random{70393};
    for (int j=0;j<80;j++) check_windows(random);
}
} // namespace

int main(int argc,char** argv) {
    if (argc==2&&std::string(argv[1])=="--check") {
        check();
        std::puts("Order checks passed");
        return 0;
    }
    require(argc==1);
    constexpr int count=96;
    std::puts("grid,n,paths,mean,se");
    for (int m:{8,12,16}) {
        int n=14*m;
        Random random{82411u+unsigned(m)};
        double sum=0,sq=0;
        for (int i=0;i<count;++i) {
            double v=correction(m,draw(n,d/m,random));
            sum+=v;
            sq+=v*v;
        }
        double mean=sum/count;
        std::printf("%d,%d,%d,%.7f,%.7f\n",m,n,count,mean,
                    std::sqrt(max(0.,(sq/count-mean*mean)/(count-1))));
        std::fflush(stdout);
    }
}
