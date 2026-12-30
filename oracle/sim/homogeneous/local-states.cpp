// Cellwise propagation for the score test (SC).
// g++ -std=c++17 -O3 local-states.cpp -o local-states
// ./local-states --check   or   ./local-states   or   ./local-states --marks
// ./local-states --pressures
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
        // With no menu, give separate lower and upper strip estimates
        // for both pressures. The common random shift has mean zero.
        if(menus.empty()) {
            double shift=twice[k]/(k*h),bottom=inf,top=-inf,lower=inf;
            for(int j=n-2*m;j<=n;j++) {
                top=max(top,old[0][j]-late[0][j]);
                bottom=min(bottom,old[0][j]-late[0][j]);
                if(j>n-2*m)lower=min(lower,old[1][j]-late[1][j]);
            }
            return {bottom/(k*h)+shift,top/(k*h)+shift,
                    lower/(k*h)+shift,high/(k*h)+shift};
        }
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

// Conditional phase moments, in standard units. Let z be the cell
// increment and L the sum of the drop and rise. L^2-z^2 is exponential
// of mean two, independent of z.
double mills(double a) {
    return std::sqrt(std::acos(-1.)/2)*std::exp(a*a/2)*std::erfc(a/std::sqrt(2.));
}
struct Average {
    double L,p,p2;
    static Average exact(double z,double L) {
        double p=.5*(1-z/L);
        return {L,p,p-p*(1-p)*L*mills(L)};
    }
    static Average band(double z,double a,double b) {
        auto tail=[&](double r) -> std::array<double,4> {
            if(r==inf)return {};
            double x=std::hypot(z,r),u=mills(x),t=std::exp(-r*r/2);
            double gap=(x*x+2-3*z*z+(3*z*z*x-x*x*x)*u)/12;
            return {t,t*(x+u),t*u,t*gap};
        };
        auto x=tail(a),y=tail(b);
        auto mean=[&](int i){return (x[i]-y[i])/(x[0]-y[0]);};
        double p=.5*(1-z*mean(2));
        return {mean(1),p,p-mean(3)};
    }
};
struct Mark {
    double z,r,coin;
    explicit Mark(Random& random) {
        z=std::sqrt(-2*std::log(random.uniform()))*std::cos(2*std::acos(-1.)*random.uniform());
        r=std::sqrt(-2*std::log(random.uniform()));
        coin=random.uniform();
    }
};
// Use the true normal cell increments in both graphs. In F ignore
// all steps of exactly m sites. In G round the sum of the drop and
// rise to the adjacent levels, preserving the clipped conditional mean.
double marked(const vector<Mark>& path,Menu menu,int count,int k,bool verify=false) {
    int n=int(path.size())-1,m=menu.m;
    double h=menu.h,s=std::sqrt(h);
    vector<double> f(n+1),g(n+1),p(n+1),p2(n+1);
    double w=0;
    for(int i=0;i<=n;i++) {
        auto [z,r,coin]=path[i];
        double L=std::hypot(z,r),rounded=L;
        Average avg=Average::exact(z,L);
        if(count==1)avg=Average::band(z,0,inf);
        if(count>=2) {
            double step=6./count;
            int bin=min(count-1,int(r/step));
            double a=step*bin,b=step*(bin+1);
            avg=Average::band(z,a,bin+1==count?inf:b);
            double lo=std::hypot(z,a),hi=std::hypot(z,b);
            rounded=coin*(hi-lo)<L-lo?hi:lo;
        }
        f[i]=w-s*(avg.L-z)/2;
        g[i]=w-s*(rounded-z)/2;
        p[i]=h*avg.p;p2[i]=h*h*avg.p2;
        w+=s*z;
    }
    vector<double> a(n+1,-inf),b(a),c(a),e(a);
    a[0]=b[k]=c[0]=e[k]=0;
    for(int j=m;j<=n;j++)for(int i=max(0,j-2*m-1);i<=j-m;i++) {
        double l=(j-i)*h;
        if(j-i>m) {
            double length=l+p[j]-p[i];
            double x=f[j]-f[i]+.5*(l*l+p2[j]-p2[i])+l*p[j];
            double fit=menu.v(menu.nearest(x/length));
            double gain=2*x*fit-length*fit*fit-l*(l*l/3+l*p[j]+p2[j]+2*f[j]);
            if(verify) {
                // Sum the conditional cell scores independently, deleting
                // the common cubic and boundary terms at fixed endpoints.
                double rise=-f[i];
                for(int r=0;r<=i;r++)rise+=s*path[r].z;
                double score=2*fit*rise-integral(h,fit)+p[i]*fit*fit-p2[i]*fit;
                double level=f[i]+rise;
                for(int r=i+1;r<j;r++) {
                    double v=fit-(r-i)*h;
                    score+=2*v*s*path[r].z-integral(h,v)-2*h*level;
                    level+=s*path[r].z;
                }
                double v=fit-l;
                score-=2*h*level+2*v*(level-f[j])+p[j]*v*v-p2[j]*v;
                require(std::abs(score-gain)<1e-8);
            }
            a[j]=max(a[j],a[i]+gain);
            b[j]=max(b[j],b[i]+gain);
        }
        if(j-i<=2*m) {
            double gain=-l*l*l/6-l*(g[i]+g[j]);
            c[j]=max(c[j],c[i]+gain);
            e[j]=max(e[j],e[i]+gain);
        }
    }
    double low=inf,high=-inf;
    for(int j=n-2*m;j<=n;j++) {
        low=min(low,a[j]-b[j]);
        if(j>n-2*m)high=max(high,c[j]-e[j]);
    }
    double cost=count>=2?2*m*s*std::exp(-18.)*mills(6):0;
    return (low-high)/(k*h)-h*h/6-cost;
}
void check_marks() {
    Random random{61460};
    for(int m:{2,4,8}) {
        vector<Mark> path;
        for(int i=0;i<=6*m;i++)path.emplace_back(random);
        for(int count:{0,1,3,6})
            require(std::isfinite(marked(path,{m,1,12,4.},count,m,true)));
    }
    // Compare conditional time moments to the product of hitting-time
    // densities, evaluated independently after a change of variable.
    constexpr int n=65536;
    for(double x:{.1,.5,1.4})for(double y:{.25,.9,2.}) {
        double w=0,m1=0,m2=0;
        for(int j=0;j<n;j++) {
            double t=(j+.5)/n;
            double v=std::exp(-.5*(x*x/t+y*y/(1-t)))/std::pow(t*(1-t),1.5);
            w+=v;m1+=v*t;m2+=v*t*t;
        }
        auto a=Average::exact(y-x,x+y);
        require(std::abs(m1/w-a.p)<1e-10&&std::abs(m2/w-a.p2)<1e-10);
    }
    for(double z:{-2.,-.7,0.,.8,3.})for(double lo:{0.,.5,1.,2.,3.5}) {
        double hi=lo+.5,mass=0,L=0,m1=0,m2=0;
        for(int j=0;j<n;j++) {
            double r=lo+(hi-lo)*(j+.5)/n;
            double v=r*std::exp(-.5*r*r);
            auto a=Average::exact(z,std::hypot(z,r));
            L+=a.L*v;m1+=a.p*v;m2+=a.p2*v;mass+=v;
        }
        auto a=Average::band(z,lo,hi);
        require(std::abs(m1/mass-a.p)<1e-9&&std::abs(m2/mass-a.p2)<1e-9);
        require(std::abs(L/mass-a.L)<1e-9);
    }
}
void marks(int m,int trials) {
    Random random{870011u+unsigned(m)};
    int counts[]={0,1,3,4,6,12};
    Stat statistics[6];
    for(int i=0;i<trials;i++) {
        vector<Mark> path;
        for(int j=0;j<=14*m;j++)path.emplace_back(random);
        for(int j=0;j<(m<=32?6:2);j++)
            statistics[j].add(marked(path,{m,1,80,8},counts[j],6*m));
    }
    std::printf("%d,%d",m,trials);
    for(int j=0;j<(m<=32?6:2);j++)statistics[j].print(trials);
    if(m>32)std::printf(",,,,,,,,");
    std::puts("");std::fflush(stdout);
}
void pressures(int m,int trials) {
    Random random{588229u+unsigned(m)};
    Stat estimates[4];
    for(int i=0;i<trials;i++) {
        auto cells=sample(14*m,d/m,random);
        Graph graph(m,cells);
        auto x=graph.increments(6*m,{});
        require(x.size()==4&&x[0]<=x[1]&&x[2]<=x[3]);
        for(int j=0;j<4;j++)estimates[j].add(x[j]);
    }
    std::printf("%d,%d",m,trials);
    for(const auto& z:estimates)z.print(trials);
    std::puts("");
}
} // namespace
int main(int argc,char** argv) {
    if(argc==2&&std::string(argv[1])=="--check"){check();check_marks();std::puts("Conditional marks passed");return 0;}
    if(argc==2&&std::string(argv[1])=="--marks") {
        std::puts("m,paths,phase_average,se,normal_only,se,a3,se,a4,se,a6,se,a12,se");
        for(int m:{12,16,24,32,48,64,80})marks(m,4096);
        return 0;
    }
    if(argc==2&&std::string(argv[1])=="--pressures") {
        std::puts("m,paths,lowerF,se,upperF,se,lowerG,se,upperG,se");
        for(int m:{8,16,32})pressures(m,16384);
        return 0;
    }
    if(argc!=1)return 2;
    std::puts("m,paths,r1,se,r2,se,r4,se,r8,se,r16,se,r8coarse,se,r8medium,se,reference,se");
    for(int m:{8,12,16,24})replay(m,4096);
}
