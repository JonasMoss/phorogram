// Pairwise endpoint exchanges on one Brownian lattice window.
// g++ -O3 -std=c++17 local-exchange.cpp -o local-exchange
// ./local-exchange --check    or    ./local-exchange
#define TRIPLE_LIBRARY
#include "local-triples.cpp"

namespace {
struct Choice {
    int a,b; // Distances of the two cuts from the outer ends.
    double cost;
    bool operator<(const Choice& y) const { return cost<y.cost; }
};

struct Scores {
    Table best;
    vector<Choice> choices;
    Scores(int m,int u,const vector<double>& w) : best(2*m) {
        const int n=int(w.size())-1;
        const double step=d/m;
        Table edge(n),loss(n);
        vector<double> area(n+1);
        for (int i=1;i<=n;i++)
            area[i]=area[i-1]+step*(w[i-1]+w[i]);
        for (int i=0;i<=n-m;i++) {
            for (int j=i+m;j<=min(i+2*m,n);j++) {
                double l=(j-i)*step,N=(w[i]-w[j])*(w[i]-w[j])/l,B=l*l*l/12;
                edge[i][j]=N-B-l*(w[i]+w[j])+area[j]-area[i];
                int overlap=max(0,min(n/2+u,j)-max(n/2-u,i));
                loss[i][j]=(N+B)/(j-i)*overlap/(2*u*step);
            }
        }
        for (int a=0;a<=2*m;a++) {
            vector<int> valid(n+1,1);
            vector<double> score(n+1,-inf),cost(n+1);
            score[a]=0;
            for (int i=a;i<=n-m;i++) {
                for (int j=i+m;j<=min(n,i+2*m);j++) {
                    double trial=score[i]+edge[i][j];
                    if (trial<=score[j]) continue;
                    valid[j]=valid[i]&&(i==a||(2*m<i&&i<n-2*m));
                    score[j]=trial;
                    cost[j]=cost[i]+loss[i][j];
                }
            }
            for (int b=0;b<=2*m;b++) {
                best[a][b]=score[n-b];
                // Only the closest strip cuts can be selected. All other
                // endpoints remain available for testing an exchange.
                if (valid[n-b]) choices.push_back({a,b,cost[n-b]});
            }
        }
        require(!choices.empty());
        std::sort(choices.begin(),choices.end());
    }
};

vector<double> noise(int m,Random& rnd) {
    int n=8*m;
    vector<double> w(n+1);
    for (int i=1;i<=n;i+=2) {
        double z=std::sqrt(-2*(d/m)*std::log(rnd.uniform()));
        double a=2*std::acos(-1.)*rnd.uniform();
        w[i]=w[i-1]+z*std::cos(a);
        w[i+1]=w[i]+z*std::sin(a);
    }
    return w;
}

// On the middle four floors apply a signed permutation of 16 equal
// subintervals. The exterior increments are unchanged in every copy.
vector<double> transform(int m,int r,const vector<double>& v) {
    require(m%4==0);
    const int width=m/4;
    vector<double> w(8*m+1);
    for (int i=0;i<8*m;++i) {
        int slot=i,sign=1;
        if (2*m<=i && i<6*m) {
            int j=(i-2*m)/width;
            sign=__builtin_parity(unsigned(j&r))?-1:1;
            slot=2*m+((j+5*r)%16)*width+(i-2*m)%width;
        }
        w[i+1]=w[i]+sign*(v[slot+1]-v[slot]);
    }
    return w;
}

bool compatible(Table& x,Choice p,Table& y,Choice q) {
    int a=p.a,b=p.b,A=q.a,B=q.b;
    double current=x[a][b]+y[A][B]+1e-9;
    double both=x[A][B]+y[a][b],left=x[A][b]+y[a][B],right=x[a][B]+y[A][b];
    double even=.5*(x[A][B]+x[a][b]+y[A][b]+y[a][B]);
    double odd=.5*(y[A][B]+y[a][b]+x[A][b]+x[a][B]);
    return current>=max({both,left,right,even,odd});
}

constexpr int blocks=5,max_copies=12;
struct Mask {
    uint64_t x[blocks]={};
    void set(int i) {x[i/64]|=uint64_t(1)<<(i%64);}
    int first() const {
        for (int j=0;j<blocks;++j)
            if (x[j]) return j*64+__builtin_ctzll(x[j]);
        return -1;
    }
    Mask operator&(const Mask& y) const {
        Mask z;
        for (int j=0;j<blocks;++j) z.x[j]=x[j]&y.x[j];
        return z;
    }
};

// At each depth keep, for every unvisited copy, just the choices
// compatible with all fixed choices. Independent minima bound the rest.
double joint(vector<Scores>& f,int k) {
    require(k<=max_copies);
    double best=inf;
    using Row=std::array<Mask,max_copies>;
    vector<vector<Row>> links(k);
    Row initial;
    for (int i=0;i<k;++i) {
        int n=int(f[i].choices.size());
        require(n<=blocks*64);
        links[i].resize(n);
        for (int j=0;j<n;++j) {
            initial[i].set(j);
            for (int b=i+1;b<k;++b) {
                for (int v=0;v<int(f[b].choices.size());++v) {
                    if (compatible(f[i].best,f[i].choices[j],f[b].best,f[b].choices[v]))
                        links[i][j][b].set(v);
                }
            }
        }
    }
    auto search=[&](auto& self,int i,double sum,const Row& available)->void {
        if (i==k) {
            best=min(best,sum);
            return;
        }
        double lower=sum;
        for (int j=i+1;j<k;j++)
            lower+=f[j].choices[available[j].first()].cost;
        Row next;
        for (int j=0;j<blocks;++j) {
            for (uint64_t bits=available[i].x[j];bits;bits&=bits-1) {
                int id=__builtin_ctzll(bits)+64*j;
                double cost=f[i].choices[id].cost;
                if (lower+cost>=best-1e-10) return;
                double bound=sum+cost;
                bool ok=true;
                for (int r=i+1;r<k;++r) {
                    next[r]=available[r]&links[i][id][r];
                    int v=next[r].first();
                    if (v<0) {ok=false;break;}
                    bound+=f[r].choices[v].cost;
                }
                if (ok&&bound<best-1e-10) self(self,i+1,sum+cost,next);
            }
        }
    };
    search(search,0,0,initial);
    require(std::isfinite(best));
    return best/k;
}

void check() {
    // Two 3d windows with different phases of the three cheapest bins.
    int m=4;
    vector<Scores> templates;
    for (int p:{1,3}) {
        vector<double> w(6*m+1);
        for (int i=2*m+1;i<4*m;++i)
            if (i!=2*m+p&&i!=3*m+p) w[i]=-.01;
        templates.emplace_back(m,m,w);
        require(std::abs(templates.back().choices.front().cost-d*d/12)<1e-10);
    }
    require(joint(templates,2)>d*d/12+1e-8);
    Random random{31102};
    for (int i=0;i<40;++i) {
        auto v=noise(m,random);
        vector<Scores> f;
        for (int r=0;r<3;++r) {
            auto w=transform(m,r,v);
            for (int j=0;j<8*m;++j)
                if (j<2*m||j>=6*m)
                    require(std::abs((w[j+1]-w[j])-(v[j+1]-v[j]))<1e-10);
            f.emplace_back(m,6,w);
        }
        double brute=inf;
        for (auto p:f[0].choices) for (auto q:f[1].choices) {
            if (!compatible(f[0].best,p,f[1].best,q)) continue;
            for (auto r:f[2].choices) {
                if (compatible(f[0].best,p,f[2].best,r)
                    &&compatible(f[1].best,q,f[2].best,r))
                    brute=min(brute,(p.cost+q.cost+r.cost)/3);
            }
        }
        require(std::abs(brute-joint(f,3))<1e-9);
    }
}
} // namespace

int main(int argc,char**argv) {
    if (argc==2&&std::string(argv[1])=="--check") {
        check();
        std::puts("Pairwise checks passed");
        return 0;
    }
    require(argc==1);
    constexpr int n=640;
    std::puts("grid,copies,paths,separate,se,joint,se,change,se");
    for (int m:{4,8}) {
        Random random{87361};
        double sum[2][3]={},square[2][3]={};
        for (int i=0;i<n;++i) {
            auto v=noise(m,random);
            vector<Scores> f;
            double total=0;
            for (int r=0;r<max_copies;++r) {
                f.emplace_back(m,3*m/2,transform(m,r,v));
                total+=f.back().choices.front().cost;
                int k=r+1;
                if (k!=8&&k!=12) continue;
                double separate=total/k,together=joint(f,k);
                require(together>=separate-1e-9);
                int j=(k-8)/4,l=0;
                for (double x:{separate,together,together-separate}) {
                    sum[j][l]+=x;
                    square[j][l]+=x*x;
                    ++l;
                }
            }
        }
        for (int j=0;j<2;++j) {
            std::printf("%d,%d,%d",m,8+4*j,n);
            for (int l=0;l<3;++l) {
                double v=sum[j][l]/n;
                std::printf(",%.6f,%.6f",v,std::sqrt((square[j][l]/n-v*v)/(n-1)));
            }
            std::puts("");
            std::fflush(stdout);
        }
    }
}
