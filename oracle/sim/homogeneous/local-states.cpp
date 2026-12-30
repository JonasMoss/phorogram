// Cellwise propagation for the score test (SC).
// g++ -std=c++17 -O3 local-states.cpp -o local-states
// ./local-states --check   or   ./local-states
#define TRIPLE_LIBRARY
#include "local-triples.cpp"

namespace {
struct Cell {
    double u,drop,rise; // Uniform coordinate, physical drop and rise.
    double phase(double h) const {
        double x=std::sin(.5*std::acos(-1.)*u);
        return h*x*x;
    }
    int label(int r) const {return min(r-1,int(r*u));}
};
vector<Cell> sample(int n,double h,Random& random) {
    vector<Cell> c(n+1);
    for(auto& x:c) {
        x.u=random.uniform();
        double p=x.phase(h);
        x.drop=std::sqrt(-2*p*std::log(random.uniform()));
        x.rise=std::sqrt(-2*(h-p)*std::log(random.uniform()));
    }
    return c;
}
struct Menu {
    int m,r,k; // r phase bins and 2k+1 heights in [-B,B].
    double B,h;
    Menu(int m,int r,int k,double B):m(m),r(r),k(k),B(B),h(d/m){}
    double v(int t) const {return (t-k)*B/k;}
    int nearest(double x) const {return int(std::round(max(-B,min(B,x))*k/B))+k;}
};
double integral(double t,double s) {return t*(s*s-s*t+t*t/3);}

// Scores and open-bin states only. No recent observations are stored.
struct Filter : Menu {
    vector<double> f,g;
    explicit Filter(Menu a):Menu(a),
       f((r*m+m+1)*(2*k+1),-inf),g(3*m*(m+1)/2,-inf) {}
    int id(int age,int b,int height) const {
        int slot=age<=m?(age-1)*r+b:m*r+(age-m-1);
        return slot*(2*k+1)+height;
    }
    int pos(int q,int age) const {return (q-m)*(q+m-1)/2+age-1;}
    std::pair<double,double> push(const Cell& x,bool first) {
        double p=x.phase(h);
        int b=x.label(r);
        vector<double> nf(f.size(),-inf),ng(g.size(),-inf);
        double left=first?0:-inf,right=left;
        for(int a=1;a<=2*m+1;a++) {
            for(int y=0;y<(a<=m?r:1);y++) for(int t=0;t<=2*k;t++) {
                double val=f[id(a,y,t)];
                if(val==-inf)continue;
                double s=v(t)-a*h;
                if(a>m||(a==m&&b>y))
                    left=max(left,val-integral(p,s)-2*s*x.drop);
                if(a<2*m+1) {
                    double& next=nf[id(a+1,y,t)];
                    next=max(next,val-integral(h,s)+2*s*(x.rise-x.drop));
                }
            }
        }
        for(int t=0;t<=2*k;t++)
            nf[id(1,b,t)]=left-integral(h,v(t))+integral(p,v(t))+2*v(t)*x.rise;
        for(int q=m;q<=2*m;q++) {
            for(int a=1;a<q;a++) {
                double s=(q*.5-a)*h;
                ng[pos(q,a+1)]=g[pos(q,a)]-2*integral(h,s)+2*s*(x.rise-x.drop);
            }
            right=max(right,g[pos(q,q)]+q*h*x.drop);
        }
        for(int q=m;q<=2*m;q++) {
            double z=q*h/2;
            ng[pos(q,1)]=right-2*integral(h,z)+2*z*x.rise;
        }
        f.swap(nf);g.swap(ng);
        return {left,right};
    }
};

// Independent ordinary cut graph with nominal and actual times.
struct Graph {
    int m,n;
    double h;
    vector<double> p,w,twice;
    const vector<Cell>& c;
    Graph(int m,const vector<Cell>& c):m(m),n(int(c.size())-1),h(d/m),
        p(n+1),w(n+1),twice(n+1),c(c) {
        double z=0;
        for(int i=0;i<=n;i++) {
            p[i]=c[i].phase(h);
            w[i]=z-c[i].drop;
            if(i)twice[i]=twice[i-1]+2*h*z;
            z+=c[i].rise-c[i].drop;
        }
    }
    std::pair<double,double> compare(Menu menu,int start,int end) const {
        Filter filter(menu);
        vector<double> f(n+1,-inf),g(n+1,-inf);
        f[start]=g[start]=0.;
        for(int j=start;j<=end;j++) {
            for(int i=max(start,j-2*m-1);i<=j-m;i++) {
                double z=w[j]-w[i],u=w[j]+w[i],l=(j-i)*h;
                if(j-i<=2*m)
                    g[j]=max(g[j],g[i]-l*l*l/6-l*u);
                if(j-i==m&&c[i].label(menu.r)>=c[j].label(menu.r))continue;
                double a=i*h+p[i],b=j*h+p[j],length=b-a;
                double best=-inf;
                for(int t=0;t<=2*menu.k;t++) {
                    double fit=i*h+menu.v(t);
                    double signed_increment=z+(b*b-a*a)/2;
                    best=max(best,2*fit*signed_increment-length*fit*fit);
                }
                double score=best-(b*b*b-a*a*a)/3-2*(b*w[j]-a*w[i]);
                f[j]=max(f[j],f[i]+score);
                double optimum=.5*(a+b)+z/length-i*h;
                double loss=menu.v(menu.nearest(optimum))-optimum;
                double check=z*z/length-length*length*length/12-length*u-length*loss*loss;
                require(std::abs(check-score)<1e-8);
            }
            auto [x,y]=filter.push(c[j],j==start);
            if(j>start) {
                double common=twice[j]-twice[start];
                double shift=2*(p[j]*w[j]-p[start]*w[start]);
                require((x==-inf&&f[j]==-inf)||std::abs(x-f[j]-common-shift)<1e-8);
                require((y==-inf&&g[j]==-inf)||std::abs(y-g[j]-common)<1e-8);
            }
        }
        return {f[end],g[end]};
    }
    // Faster equivalent recursion for long samples, with an unrestricted
    // reference. Use the same raw triples for all tests.
    vector<double> increments(int k,const vector<Menu>& menus,bool verify=false) const {
        require(n>=k+3*m+1);
        const int count=int(menus.size());
        vector<vector<double>> old(count+2,vector<double>(n+1,-inf)),late=old;
        for(int t=0;t<count+2;t++)old[t][0]=late[t][k]=0;
        for(int j=m;j<=n;j++)for(int i=max(0,j-2*m-1);i<=j-m;i++) {
            auto apply=[&](int t,double gain) {
                old[t][j]=max(old[t][j],old[t][i]+gain);
                late[t][j]=max(late[t][j],late[t][i]+gain);
            };
            double z=w[j]-w[i],u=w[j]+w[i],l=(j-i)*h;
            if(j-i<=2*m)apply(count+1,-l*l*l/6-l*u);
            if(j-i==m&&c[i].u>=c[j].u) continue;
            double a=l+p[j]-p[i];
            double score=z*z/a-a*a*a/12-a*u;
            apply(count,score);
            double ideal=(l+p[i]+p[j])/2+z/a;
            for(int t=0;t<count;t++) {
                const auto& menu=menus[t];
                if(j-i==m&&c[i].label(menu.r)>=c[j].label(menu.r))continue;
                double error=menu.v(menu.nearest(ideal))-ideal;
                apply(t,score-a*error*error);
            }
        }
        if(verify) for(int t=0;t<count;t++)for(int i:{0,k}) {
            auto [x,y]=compare(menus[t],i,n);
            const auto& v=i?late:old;
            require(std::abs(x-v[t][n])<1e-8 && std::abs(y-v[count+1][n])<1e-8);
        }
        double high=-inf;
        for(int j=n-2*m+1;j<=n;j++)
            high=max(high,old[count+1][j]-late[count+1][j]);
        vector<double> result;
        for(int t=0;t<=count;t++) {
            double low=inf;
            for(int j=n-2*m;j<=n;j++)
                low=min(low,old[t][j]-late[t][j]);
            result.push_back((low-high)/(k*h)-h*h/6);
        }
        return result;
    }
};
void check() {
    Random random{102345};
    for(int m:{2,3,4,8})for(int trial=0;trial<12;trial++) {
        auto cells=sample(6*m,d/m,random);
        if(!trial)for(auto& x:cells)x={.45,.3,.2};
        if(trial==1)for(auto& x:cells)x.drop+=10;
        Graph g(m,cells);
        auto a=g.increments(m,{{m,1,2,1.},{m,4,6,4.},{m,8,10,7.}},true);
        for(double x:a) require(std::isfinite(x));
    }
    std::puts("Cell propagation checks passed");
}
struct Stat {
    double sum=0,squares=0;
    void add(double x){sum+=x;squares+=x*x;}
    void print(int n) const {
        double x=sum/n;
        std::printf(",%.7f,%.7f",x,std::sqrt(max(0.,(squares/n-x*x)/(n-1))));
    }
};
void replay(int m,int n) {
    Random random{588229u+unsigned(m)};
    vector<Menu> menus{{m,1,80,8},{m,2,80,8},{m,4,80,8},{m,8,80,8},{m,16,80,8},
                       {m,8,20,8},{m,8,40,8}};
    vector<Stat> out(menus.size()+1);
    for(int p=0;p<n;p++) {
        auto cells=sample(14*m,d/m,random);
        Graph g(m,cells);
        auto values=g.increments(6*m,menus);
        for(int i=0;i<int(out.size());i++)out[i].add(values[i]);
    }
    std::printf("%d,%d",m,n);
    for(auto& x:out)x.print(n);
    std::puts("");std::fflush(stdout);
}
} // namespace
int main(int argc,char** argv) {
    if(argc==2&&std::string(argv[1])=="--check"){check();return 0;}
    if(argc!=1)return 2;
    std::puts("m,paths,r1,se,r2,se,r4,se,r8,se,r16,se,r8coarse,se,r8medium,se,reference,se");
    for(int m:{8,12,16,24})replay(m,4096);
}
