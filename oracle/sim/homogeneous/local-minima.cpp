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
void check() {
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
