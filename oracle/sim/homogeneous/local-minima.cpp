// One-sided Brownian score comparison (MC), d=1.9 and zero price.
// g++ -std=c++17 -O3 local-minima.cpp -o local-minima
// ./local-minima --check   or   ./local-minima
// All reported sample means are diagnostics, including the finite alphabets.
#define TRIPLE_LIBRARY
#include "local-triples.cpp"
namespace {
const double pi=std::acos(-1.);
constexpr double K=6;
double phi(double z) {return std::exp(-z*z/2)/std::sqrt(2*pi);}
double tail(double z) {return .5*std::erfc(z/std::sqrt(2.));}
struct Cell {
    double p,x,y;                 // phase in [0,1], drop, rise (standardised)
    double vp=0,third=0,vx=0,vy=0,vz=0,cx=0,cy=0;
};
struct Moments {
    double mean,second;
    // Rayleigh conditioned on [a,b]. The last interval has no ceiling.
    Moments(int j,int r) {
        double a=4.*j/r,b=4.*(j+1)/r;
        double x=std::exp(-a*a/2),y=j+1==r?0.:std::exp(-b*b/2);
        double p=x-y;
        mean=(a*x-b*y+std::sqrt(2*pi)*(tail(a)-(y?tail(b):0.)))/p;
        second=((a*a+2)*x-(b*b+2)*y)/p;
    }
};
struct Letters {
    int r;
    vector<Cell> entries;
    explicit Letters(int r):r(r) {
        // The integrals in the phase are approximated by midpoint sums.
        for(int i=0;i<r;++i) {
            constexpr int n=2048;
            double p=0,p2=0,p3=0,x=0,y=0,px=0,py=0,xy=0;
            for(int k=0;k<n;k++) {
                double theta=pi*.5*(i+(k+.5)/n)/r;
                double s=std::sin(theta),c=std::cos(theta),u=s*s;
                p+=u/n;p2+=u*u/n;p3+=u*u*u/n;
                x+=s/n;y+=c/n;px+=u*s/n;py+=u*c/n;xy+=s*c/n;
            }
            for(int j=0;j<r;j++) for(int h=0;h<r;h++) {
                Moments a(j,r),b(h,r);
                Cell e{p,x*a.mean,y*b.mean};
                e.vp=p2-p*p;
                e.third=p3-3*p*p2+2*p*p*p;
                e.vx=p*a.second-e.x*e.x;
                e.vy=(1-p)*b.second-e.y*e.y;
                e.vz=e.vx+e.vy-2*(xy*a.mean*b.mean-e.x*e.y);
                e.cx=(px-p*x)*a.mean;
                e.cy=(py-p*y)*b.mean;
                require(e.vp>=0 && e.vx>=0 && e.vy>=0 && e.vz>=0);
                entries.push_back(e);
            }
        }
    }
    Cell get(double u,double a,double b) const {
        auto bin=[&](double x){return min(r-1,int(x*r/4));};
        return entries.at((int(u*r)*r+bin(a))*r+bin(b));
    }
};
// Lower edges in physical units. Prefix variances exclude both endpoints.
struct Graph {
    int m,n;
    double h;
    vector<Cell> f;
    vector<double> wf,wg,var;
    Graph(int m,vector<Cell> cells,const vector<Cell>& upper)
        :m(m),n(int(cells.size())-1),h(d/m),f(std::move(cells)),wf(n+1),wg(n+1),var(n+2) {
        double a=0,b=0;
        for(int i=0;i<=n;i++) {
            wf[i]=(a-f[i].x)*std::sqrt(h);
            wg[i]=(b-upper[i].x)*std::sqrt(h);
            var[i+1]=var[i]+h*f[i].vz;
            a+=f[i].y-f[i].x;
            b+=upper[i].y-upper[i].x;
        }
    }
    double lower(int i,int j) const {
        auto& a=f[i];auto& b=f[j];
        if(j-i<m || j-i>2*m+1 || (j-i==m && a.p>=b.p))return -inf;
        double l=(j-i+b.p-a.p)*h,z=wf[j]-wf[i],t=z/l*std::sqrt(h);
        double sq=(z*z+var[j]-var[i+1])/l
            +(a.vy+b.vx+2*t*(a.cy+b.cx)+t*t*(a.vp+b.vp))/(j-i+1);
        double cube=l*l*l+3*l*h*h*(a.vp+b.vp)+h*h*h*(b.third-a.third);
        return sq-cube/12-l*(wf[i]+wf[j])+h*std::sqrt(h)*(a.cy-2*a.cx+b.cx);
    }
    double upper(int i,int j) const {
        if(j-i<m || j-i>2*m)return -inf;
        double l=(j-i)*h;
        return -l*l*l/6-l*(wg[i]+wg[j]);
    }

    // Exhaustive paths for small checks, with raw chord scores for exact cells.
    double brute(int start,int end,bool g,bool exact) const {
        if(start==end)return 0;
        double best=-inf;
        for(int j=start+m;j<=min(start+2*m+1,end);j++){
            int i=start;
            double score=g?upper(i,j):lower(i,j);
            if(exact) {
                double a=(i+(g?0:f[i].p))*h,b=(j+(g?0:f[j].p))*h,l=b-a;
                if(l<d-1e-10 || (g && j-i>2*m))continue;
                double x=g?wg[i]:wf[i],y=g?wg[j]:wf[j];
                double z=y-x+(b*b-a*a)/2;
                score=z*z/l-(b*b*b-a*a*a)/3-2*(b*y-a*x);
                if(g)score-=(y-x)*(y-x)/l+l*l*l/12;
            }
            best=max(best,score+brute(j,end,g,exact));
        }
        return best;
    }
    // Return the lower and upper strip increments per unit length.
    std::pair<double,double> value(int k,bool check=false,bool exact=false) const {
        require(n>=k+3*m+1);
        vector<double> a(n+1,-inf),b(a),c(a),e(a);
        a[0]=c[0]=b[k]=e[k]=0.;
        double top=-inf,bot=inf;
        for(int j=m;j<=n;j++) {
            for(int i=max(0,j-2*m-1);i<=j-m;i++) {
                double x=lower(i,j),y=upper(i,j);
                a[j]=max(a[j],a[i]+x);
                b[j]=max(b[j],b[i]+x);
                c[j]=max(c[j],c[i]+y);
                e[j]=max(e[j],e[i]+y);
            }
            if(j>=n-2*m)bot=min(bot,a[j]-b[j]);
            if(j>n-2*m)top=max(top,c[j]-e[j]);
            if(check && j>=k+m+1) {
                require(std::abs(a[j]-brute(0,j,false,exact))<1e-8);
                require(std::abs(b[j]-brute(k,j,false,exact))<1e-8);
                require(std::abs(c[j]-brute(0,j,true,exact))<1e-8);
                require(std::abs(e[j]-brute(k,j,true,exact))<1e-8);
            }
        }
        return {bot/(k*h),top/(k*h)};
    }
};
struct Input {
    double u,a,b,v;
    explicit Input(Random& r) {
        u=r.uniform();a=std::sqrt(-2*std::log(r.uniform()));
        b=std::sqrt(-2*std::log(r.uniform()));v=r.uniform();
    }
    Cell real() const {
        double s=std::sin(pi*.5*u),c=std::cos(pi*.5*u);
        return {s*s,s*a,c*b};
    }
    Cell rounded(int rate) const {
        Cell z=real();
        auto clip=[&](double t){return std::floor(min(t,K)*rate+v)/rate;};
        return {0,clip(z.x),clip(z.y)};
    }
};
struct Path {
    int m;vector<Input> rows;
    Path(Random& gen,int m,int n):m(m) {
        for(int j=0;j<=n;j++)rows.emplace_back(gen);
    }
    double score(int k,const Letters& letters,bool check=false) const {
        vector<Cell> f,g;
        int r=letters.r;
        for(auto& x:rows) {
            f.push_back(r?letters.get(x.u,x.a,x.b):x.real());
            g.push_back(r?x.rounded(r/2):x.real());
        }
        auto [low,high]=Graph(m,std::move(f),g).value(k,check,!r);
        double h=d/m;
        return low-high-h*h/6-(r?8*m*std::sqrt(h)*(phi(K)-K*tail(K)):0);
    }
};
struct Stats {
    double x=0,y=0;
    void add(double v){x+=v;y+=v*v;}
    void print(int n) const {
        double u=x/n;
        std::printf(",%.7f,%.7f",u,std::sqrt(max(0.,(y/n-u*u)/(n-1))));
    }
};
void experiment(int m,int t,int k,int n) {
    Random random{782359u+unsigned(m*321+t*21+k)};
    Letters grid[]{Letters(0),Letters(4),Letters(8),Letters(16),Letters(32)};
    Stats out[5];
    for(int j=0;j<n;j++) {
        Path p(random,m,m*t);
        for(int i=0;i<5;i++)out[i].add(p.score(k*m,grid[i]));
    }
    std::printf("%d,%d,%d,%d",m,t,k,n);
    for(auto& z:out)z.print(n);
    std::puts("");
    std::fflush(stdout);
}
// Reassemble unconditional moments, including the final unbounded Rayleigh bin.
void check_letters() {
    for(int r:{4,8,32}) {
        Letters table(r);
        auto mass=[&](int i) {
            auto tail_at=[&](double x){return std::exp(-x*x/2);};
            return tail_at(4.*i/r)-(i==r-1?0.:tail_at(4.*(i+1)/r));
        };
        double p=0,p2=0,p3=0,x=0,x2=0,y=0,y2=0,z2=0,px=0,py=0;
        for(int i=0;i<r;i++) for(int j=0;j<r;j++) for(int k=0;k<r;k++) {
            double w=mass(j)*mass(k)/r;
            Cell a=table.get((i+.5)/r,4.*(j+.5)/r,4.*(k+.5)/r);
            p+=w*a.p;
            p2+=w*(a.p*a.p+a.vp);
            p3+=w*(a.p*a.p*a.p+3*a.p*a.vp+a.third);
            x+=w*a.x; x2+=w*(a.x*a.x+a.vx);
            y+=w*a.y; y2+=w*(a.y*a.y+a.vy);
            z2+=w*((a.y-a.x)*(a.y-a.x)+a.vz);
            px+=w*(a.p*a.x+a.cx);
            py+=w*(a.p*a.y+a.cy);
        }
        auto close=[](double a,double b){require(std::abs(a-b)<1e-8);};
        close(p,.5); close(p2,3./8); close(p3,5./16);
        close(x,std::sqrt(2/pi)); close(y,x);
        close(x2,1); close(y2,1); close(z2,1);
        close(px,2*x/3); close(py,y/3);
    }
}

// Four independent three-point laws. Check the exact gap in the lower
// edge estimate by averaging the actual scores over all 81 words.
void check_conditional_edge() {
    constexpr int m=2;
    const double h=d/m;
    std::array<std::array<Cell,3>,4> law;
    vector<Cell> means;
    for(int i=0;i<4;i++) {
        Cell a{0,0,0};
        for(int b=0;b<3;b++) {
            Cell z{.08+.18*i+.05*b, .2+.1*i+.17*b, 1.7-.2*i-.18*b*b};
            law[i][b]=z;
            a.p+=z.p/3; a.x+=z.x/3; a.y+=z.y/3;
        }
        for(Cell z:law[i]) {
            double p=z.p-a.p,x=z.x-a.x,y=z.y-a.y;
            a.vp+=p*p/3; a.third+=p*p*p/3;
            a.vx+=x*x/3; a.vy+=y*y/3; a.vz+=(y-x)*(y-x)/3;
            a.cx+=p*x/3; a.cy+=p*y/3;
        }
        means.push_back(a);
    }
    Graph graph(m,means,means);
    for(int i:{0,1}) for(int j=i+m;j<=3;j++) {
        double width=(j-i+means[j].p-means[i].p)*h;
        double beta=(graph.wf[j]-graph.wf[i])/width;
        double actual=0,gap=0;
        for(int code=0;code<81;code++) {
            int state=code;
            double w=0,level[4],time[4],middle=0;
            for(int a=0;a<=3;a++) {
                Cell z=law[a][state%3]; state/=3;
                time[a]=(a+z.p)*h;
                level[a]=w-z.x*std::sqrt(h);
                w+=(z.y-z.x)*std::sqrt(h);
                if(i<a&&a<j)
                    middle+=(z.y-z.x-means[a].y+means[a].x)*std::sqrt(h);
            }
            double l=time[j]-time[i],v=level[j]-level[i];
            double end=v-beta*l-middle;
            actual+=(v*v/l-l*l*l/12-l*(level[i]+level[j]))/81;
            gap+=(end*end*(1/l-1/((j-i+1)*h))+
                  middle*middle*(1/l-1/width))/81;
        }
        require(gap>0 && std::abs(graph.lower(i,j)+gap-actual)<1e-11);
    }
}

// A common uniform per cell preserves both clipped coordinates in mean.
void check_rounding() {
    Random gen{534626u};
    for(int rate:{2,4,8,16}) for(int i=0;i<20;i++) {
        Input raw(gen);
        if(i==0)raw.a=raw.b=50.;
        Cell z=raw.real();
        auto cutoff=[&](double x){return 1-std::fmod(min(x,K)*rate,1.);};
        double points[]={0,cutoff(z.x),cutoff(z.y),1};
        std::sort(points,points+4);
        double a=0,b=0;
        for(int k=0;k<3;k++) {
            double length=points[k+1]-points[k];
            raw.v=(points[k]+points[k+1])/2;
            Cell out=raw.rounded(rate);
            a+=length*out.x; b+=length*out.y;
        }
        require(std::abs(a-min(z.x,K))<1e-12 && std::abs(b-min(z.y,K))<1e-12);
    }
}
void check() {
    check_letters();
    check_conditional_edge();
    check_rounding();
    Random gen{678123u};
    for(int r:{0,4,16}) {
        Letters letters(r);
        for(int m:{2,3,4}) for(int rep=0;rep<12;rep++) {
            Path path(gen,m,6*m);
            require(std::isfinite(path.score(2*m,letters,true)));
        }
    }
    std::puts("Cell minimum checks passed");
}
} // namespace
int main(int argc,char** argv) {
    if(argc==2 && std::string(argv[1])=="--check"){check();return 0;}
    if(argc!=1)return 2;
    std::puts("m,n/m,k/m,paths,raw,se,r4,se,r8,se,r16,se,r32,se");
    for(int m:{8,12,16,24,32})experiment(m,14,6,4096);
}
