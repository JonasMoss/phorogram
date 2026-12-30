// A payment from a lowered contrast at the signed winner. See cart-gate section 5.
// The two references use identical exterior tests at both ends.
#include "height_kernel.h"
namespace Tilt {
constexpr double tail=8.5;
constexpr int limN=1536;
template<int sign> double envelope(double t) {
    return max(0.,falloff(t)+sign*1.e-10);
}

template<int sign> struct Row {
    int n;
    double x[limN],wt[limN],gap[limN],v[limN];
    void init(int rate, double roof, double next) {
        assert(roof>-5 && roof<8 && next>=0. && next*sqrt(rate)<3.);
        // width w in units of the step deviation.
        const double r=sqrt(rate), b=.9*(next*r+.001);
        const double w=10/(b+sqrt(b*b+8));
        const int panels=ceil((roof+tail)*r/w);
        const double h=(roof+tail)/panels;
        n=22*panels;
        assert(n<=limN && .4*sq(h*r)+b*h*r<5.001);
        for (int j=0;j<n;j++) {
            x[j]=(j/22+pts[j%22])*h-tail;
            gap[j]=roof-x[j];
            wt[j]=h*wts[j%22]*(1+sign*1.e-10);
            assert(gap[j]>1.e-7);
        }
    }
    void gaps(double roof) {
        for (int j=0;j<n;j++) {gap[j]=roof-x[j]; assert(gap[j]>1.e-7);}
    }
    void move(const Row& from, int rate) {
        const double fac=norm*sqrt(rate);
        for(int j=0;j<n;j++) {
            double val=0;
            const double y=x[j],arg=2*rate*gap[j];
            #pragma omp simd reduction(+:val)
            for(int i=0;i<from.n;i++) {
                const double tr=envelope<sign>(.5*rate*sq(y-from.x[i]));
                const double z=falloff(arg*from.gap[i]);
                val+=from.v[i]*tr*max(0.,1-z+sign*1.e-8);
            }
            v[j]=val*fac*(1+sign*1.e-10);
        }
    }
    void weight() { for(int j=0;j<n;j++)v[j]*=wt[j]; }
};

template<int sign> struct Contact {
    int n;
    double a,b,E[129];
    Row<sign> prev{};
    Contact(int rate,bool tight): Contact(rate,tight,tight?.58:.65,tight?3.48:3.72) {}
    Contact(int rate,bool tight,double a,double b): n(rate),a(a),b(b) {
        assert(n>=12 && n<=128);
        for(int k=0;k<=n;k++) {
            const double u=double(k)/n;
            E[k]=a*u+b*(u*u-((tight && k)?1./(n*n):0.));
        }
        Row<sign> tmp[2]{};
        for(int k=1;k<n;k++) {
            auto& g=tmp[k%2];
            g.init(n,E[k],E[k+1]-E[k]);
            if(k==1) {
                for(int j=0;j<g.n;j++)
                    g.v[j]=2*n*(g.gap[j]+sign*1.e-9)*norm*sqrt(n)*envelope<sign>(.5*n*sq(g.x[j]));
            } else g.move(tmp[1-k%2],n);
            g.weight();
        }
        prev=tmp[(n-1)%2];
    }
    double total() const {
        Row<sign> g;
        g.init(n,E[n],E[n]-E[n-1]);
        g.move(prev,n);
        g.weight();
        double d=0;
        for(int j=0;j<g.n;j++) {
            double f=0;
            for(int i=0;i<g.n;i++)
                f+=g.v[i]*envelope<sign>(.25*sq(g.x[i]-g.x[j]));
            d+=g.v[j]*f;
        }
        return d*norm/sqrt(2.)*(1+sign*1.e-9);
    }
    double cdf(double t,double A,int mode,int q,int movement=0) const {
        // mode +1 upper F, -1 lower F, -2 lower G.
        double roof[129];
        for(int k=0;k<=n;k++) {
            const double u=1-double(k)/n;
            const double h=sqrt(1-.25*sq(u));
            const double y=t+A*(1-h)+(movement==1 ? .6*u*u : 0.);
            if(movement==2) {
                // Center the quadratic payment according to displacement.
                const double Y=y-.05-.99*u*u;
                const double z=.05+2.16*u*u+(Y>=1.62 || Y<=-2.38 ?
                    Y+.38 : 2*Y/(1+sqrt(1-.38*Y)));
                const double x=min(1.,u+1./n), g=sqrt(1-.25*sq(x));
                const double r=t+A*(1-g)-.05-.99*x*x;
                const double d=1/sqrt(max(.3844,1-.38*r));
                const double K=(5+30*max(1.,d))/(4*g*g*g)+
                            4.32+.19*sq(30*x/(4*g))*cube(d);
                roof[k]=h*z-K/(8*n*n)-1./(6*q*q);
            } else if(mode==-2) {
                // Inverse noise at the two thresholds in (17) and (19).
                const double z=movement ?
                    (y>=5./3 || y<=-7./3 ? y+1./3 : 2*y/(1+sqrt(1-y/3))) :
                    (y>=2.25 || y<=-3.75 ? y+.75 : 2*y/(1+sqrt(1-y/3)));
                // Upper curvature on the two adjacent intervals.
                const double x=min(1.,u+1./n), g=sqrt(1-.25*sq(x));
                const double r=t+A*(1-g)+(movement ? .6*x*x : 0.);
                const double d=1/sqrt(max(movement ? 4./9 : .25,1-r/3));
                const double add=movement ? 1.2 : 0.;
                const double K=(5+30*max(1.,d))/(4*g*g*g)+
                            add*max(1.,d)+sq(30*x/(4*g)+add*x)*cube(d)/6;
                roof[k]=h*z-K/(8*n*n)-1./(6*q*q);
            } else {
                roof[k]=h*y-(mode>0 ? 0. : (A-t)/(32*n*n));
            }
        }
        Row<sign> tmp[2]{};
        for(int k=0;k<=n;k++) {
            auto& g=tmp[k%2];
            const double rise=max(abs(roof[k]-roof[max(k-1,0)]),
                                  abs(roof[k]-roof[min(k+1,n)]));
            if(!k) {
                g.init(n,min(roof[k],E[n]),max(rise,E[n]-E[n-1]));
                g.gaps(E[n]);
                g.move(prev,n);
                g.gaps(roof[k]);
            } else {
                g.init(n,roof[k],rise);
                g.move(tmp[1-k%2],n);
            }
            if(k==n) {
                double ans=0;
                for(int j=0;j<g.n;j++)ans+=sq(g.v[j])*g.wt[j];
                return ans*(1+sign*1.e-9);
            }
            g.weight();
        }
        abort();
    }
};
// On a child the two incoming contacts meet near its midpoint.
// Keep both contacts on the search, using a constant around the junction.
template<int sign> struct Junction {
    int n;
    bool tight;
    Contact<sign> left, right;

    Junction(int n,bool low): n(n), tight(low),
        left(n,low,low?.37:.50,low?1.22:1.32),
        right(n,low,low?-.046:.046,low?1.19:1.31) {}

    void arm(const Contact<sign>& old, const double* cap, Row<sign>& dest) const {
        const double step=double(1)/n;
        auto wall=[&](int j) {
            const double t=1+j*step;
            return old.a*t+old.b*(t*t-(tight?step*step:0.));
        };
        double start[129],end[129];
        start[0]=old.E[n-1];
        end[0]=old.E[n];
        for(int k=1;k<=n;k++) {
            const double x=k==n ? (tight ? 4. : 7.) : wall(k-1);
            const double y=k==n ? x : wall(k);
            start[k]=x;
            end[k]=y;
            if(!cap) continue;
            if(sign>0) {
                // Drop one test on this segment. The lesser endpoint
                // bounds at the knots are also imposed below.
                if (cap[k-1]+cap[k] < x+y) {
                    start[k]=cap[k-1];
                    end[k]=cap[k];
                }
            } else {
                start[k]=min(x,cap[k-1]);
                end[k]=min(y,cap[k]);
            }
        }
        Row<sign> tmp[2]{};
        for(int k=0;k<=n;k++) {
            auto& g=(k==n ? dest : tmp[k%2]);
            double roof=end[k], rise=abs(end[k]-start[k]);
            if(k<n) {
                rise=max(rise,abs(end[k+1]-start[k+1]));
                roof=min(roof,start[k+1]);
                if(cap)roof=min({roof,wall(k),cap[k]});
            }
            g.init(n,roof,rise);
            g.gaps(end[k]);
            g.move(k ? tmp[1-k%2] : old.prev,n);
            if(k<n) {
                g.gaps(start[k+1]);
                g.weight();
            }
        }
    }
    double mass(const double* cap) const {
        Row<sign> p,r;
        arm(left,cap,p);
        arm(right,cap,r);
        assert(p.n==r.n);
        double sum=0;
        for(int i=0;i<p.n;i++) {
            assert(p.x[i]==r.x[i] && p.wt[i]==r.wt[i]);
            sum+=p.v[i]*r.v[i]*p.wt[i];
        }
        return sum*(1+sign*1.e-9);
    }
    double cdf(double t,double A,int changed,int q) const {
        double cap[129];
        for(int k=0;k<=n;k++) {
            const double u=1-double(k)/n;
            const double h=sqrt(1-.25*sq(u)), y=t+A*(1-h);
            if(changed==2) {
                const double Y=y+.15*u*u;
                const double z=Y>=5./3 || Y<=-7./3 ? Y+1./3 : 2*Y/(1+sqrt(1-Y/3));
                const double x=min(1.,u+1./n), g=sqrt(1-.25*sq(x));
                const double r=t+A*(1-g)+.15*x*x;
                const double d=1/sqrt(max(4./9,1-r/3));
                const double K=(5+11*max(1.,d))/(4*g*g*g)+
                            .3*max(1.,d)+sq(11*x/(4*g)+.3*x)*cube(d)/6;
                cap[k]=h*z-K/(8*n*n)-1./(6*q*q);
            } else if(changed==1) {
                const double Y=y-.03-.4425*u*u;
                const double z=.03+.63*u*u+(Y>=1.90625 || Y<=-3.09375 ?
                    Y+.59375 : 2*Y/(1+sqrt(1-.38*Y)));
                const double x=min(1.,u+1./n), g=sqrt(1-.25*sq(x));
                const double r=t+A*(1-g)-.03-.4425*x*x;
                const double d=1/sqrt(max(.275625,1-.38*r));
                const double K=(5+11*max(1.,d))/(4*g*g*g)+
                            1.26+.19*sq(11*x/(4*g))*cube(d);
                cap[k]=h*z-K/(8*n*n)-1./(6*q*q);
            } else {
                cap[k]=h*y-(sign>0 ? 0. : (A-t)/(32*n*n));
            }
        }
        return mass(cap);
    }
};
void children() {
    constexpr int n=64,q=40;
    const Junction<1> upper(n,true),top(n,false);
    const Junction<-1> lower(n,true),loose(n,false);
    printf("%d %d %.12f %.12f %.12f\n",n,q,lower.mass(nullptr),upper.mass(nullptr),top.mass(nullptr));
    #pragma omp parallel for schedule(dynamic)
    for(int i=-4*q-1;i<=3*q;i++) {
        const double t=double(i)/q;
        const double x=upper.cdf(t,10.42,0,q);
        const double w=lower.cdf(t,10.42,0,q);
        const double y=loose.cdf(t,10.37,0,q);
        const double z=lower.cdf(t,10.37,1,q);
        const double b=lower.cdf(t,10.37,2,q);
        printf("%d %.12f %.12f %.12f %.12f %.12f\n",i,w,x,y,z,b);
    }
}
void run() {
    constexpr int n=64,q=40;
    const Contact<1> upper(n,true),top(n,false);
    const Contact<-1> lower(n,true),loose(n,false);
    printf("%d %d %.12f %.12f %.12f\n",n,q,lower.total(),upper.total(),top.total());
    #pragma omp parallel for schedule(dynamic)
    for(int i=-4*q-1;i<=3*q;i++) {
        const double t=double(i)/q;
        const double x=upper.cdf(t,29.40,1,q);
        const double w=lower.cdf(t,29.40,1,q);
        const double y=loose.cdf(t,29.39,-1,q);
        const double z=lower.cdf(t,29.39,-2,q);
        const double b=lower.cdf(t,29.39,-2,q,1);
        const double c=lower.cdf(t,29.39,-2,q,2);
        printf("%d %.12f %.12f %.12f %.12f %.12f %.12f\n",i,w,x,y,z,b,c);
    }
}
}
int main(int argc,char** argv) {
    if(argc==1) Tilt::run();
    else if(argc==2 && !strcmp(argv[1],"--children")) Tilt::children();
    else return 1;
}
