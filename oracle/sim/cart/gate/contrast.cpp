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
    void init(int rate, double roof, double next, double bottom=-tail) {
        assert(roof>bottom && roof>-5 && roof<8 && next>=0. && next*sqrt(rate)<3.);
        // width w in units of the step deviation.
        const double r=sqrt(rate), b=.9*(next*r+.001);
        const double w=10/(b+sqrt(b*b+8));
        const int panels=ceil((roof-bottom)*r/w);
        const double h=(roof-bottom)/panels;
        n=22*panels;
        assert(n<=limN && .4*sq(h*r)+b*h*r<5.001);
        for (int j=0;j<n;j++) {
            x[j]=(j/22+pts[j%22])*h+bottom;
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
    void strip(const Row& from,int rate,double a,double b) {
        for(int j=0;j<n;j++) {
            double val=0;
            const double y=x[j],arg=2*rate*gap[j],arg2=2*rate*(y-b);
            assert(y-b>1.e-7 && from.x[0]-a>1.e-7);
            #pragma omp simd reduction(+:val)
            for(int i=0;i<from.n;i++) {
                const double tr=envelope<sign>(.5*rate*sq(y-from.x[i]));
                const double z=falloff(arg*from.gap[i]);
                const double r=falloff(arg2*(from.x[i]-a));
                val+=from.v[i]*tr*max(0.,1-z+sign*1.e-8)*max(0.,1-r+sign*1.e-8);
            }
            v[j]=val*norm*sqrt(rate)*(1+sign*1.e-10);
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
    int origin;
    Contact<sign> left, right;

    // origin = 0 for the child, 1 for the length-6 interval
    // with the original contact, 2 for the contact made at 24.
    Junction(int n,bool low,int kind=0): n(n), tight(low),origin(kind),
        left(n,low,kind==0 ? (low?.37:.50) : kind==1 ? (low?.305:.314) : 0.,
             kind==0 ? (low?1.22:1.32) : low ? (kind==1?.437:.449) : .46),
        right(n,low,kind==0 ? (low?-.046:.046) : 0.,
              kind==0 ? (low?1.19:1.31) : (low?.425:.46)) {}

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
            const double x=k==n && !origin ? (tight ? 4. : 7.) : wall(k-1);
            const double y=k==n && !origin ? x : wall(k);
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
            if(origin && k==n) {
                // The contact domains meet at exactly the midpoint.
                double half=right.b*(4-(tight?step*step:0.));
                if (cap) half=min(half,cap[k]);
                roof=half;
                assert(rise<.25 && end[k]>=roof);
                rise=.25;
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
            if(changed==3) {
                const double Y=y-.03-.110625*u*u;
                const double z=.03+.1575*u*u+(Y>=1.90625 || Y<=-3.09375 ?
                    Y+.59375 : 2*Y/(1+sqrt(1-.38*Y)));
                const double x=min(1.,u+1./n), g=sqrt(1-.25*sq(x));
                const double r=t+A*(1-g)-.03-.110625*x*x;
                const double d=1/sqrt(max(.275625,1-.38*r));
                const double K=(5+4*max(1.,d))/(4*g*g*g)+.315+.19*sq(x/g)*cube(d);
                cap[k]=h*z-K/(8*n*n)-1./(6*q*q);
            } else if(changed==2) {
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
                cap[k]=origin ? h*y+sign*2.1/(8*n*n) : h*y-(sign>0 ? 0. : (A-t)/(32*n*n));
            }
        }
        return mass(cap);
    }
};
void six(int kind) {
    constexpr int n=64,q=40;
    const Junction<1> upper(n,true,kind),top(n,false,kind);
    const Junction<-1> lower(n,true,kind),loose(n,false,kind);
    printf("%d %d %.12f %.12f %.12f\n",n,q,lower.mass(nullptr),upper.mass(nullptr),top.mass(nullptr));
    #pragma omp parallel for schedule(dynamic)
    for(int i=-4*q-1;i<=3*q;i++) {
        const double t=double(i)/q;
        const double x=upper.cdf(t,3.6743,0,q);
        const double w=lower.cdf(t,3.6743,0,q);
        const double y=loose.cdf(t,3.6742,0,q);
        const double z=lower.cdf(t,3.6742,3,q);
        printf("%d %.12f %.12f %.12f %.12f\n",i,w,x,y,z);
    }
}
// Raw probability of an absolute-search tube. Contact type a=48,
// 24 or 12 at the inherited end. At the new end a=6.
template<int sign> struct Tube {
    int n,kind;
    double U[2][257];
    Row<sign> prev[2]{};
    Tube(int rate,int k,bool low):n(rate),kind(k) {
        for(int side=0;side<2;side++) {
            const double a=side?6.:kind, M=a==48 ? 49./48 : 1.;
            const double D=a==48 ? sqrt(3.)/8 : 0.;
            auto wall=U[side];
            for(int j=0;j<=2*n;j++) {
                const double x=double(j)/n,h=sqrt(1-sq(1.5*x/a));
                const double q=.5-M/(2*(1+h));
                wall[j]=D*x+3*sqrt(3.)/8*q*x*x-(low && j ? .163/(n*n) : 0);
            }
            Row<sign> tmp[2]{};
            for(int j=1;j<n;j++) {
                auto& g=tmp[j%2];
                g.init(n,wall[j],wall[j+1]-wall[j]);
                if(j==1) {
                    for(int b=0;b<g.n;b++)
                        g.v[b]=2*n*(g.gap[b]+sign*1.e-9)*norm*sqrt(n)*envelope<sign>(.5*n*sq(g.x[b]));
                } else g.move(tmp[1-j%2],n);
                g.weight();
            }
            prev[side]=tmp[(n-1)%2];
        }
    }
    double mass(double t,bool changed=false) const {
        const bool tube=t>0;
        double B[129],C[129],A=3*sqrt(3.)/4;
        for(int i=0;i<=n;i++) {
            const double h=sqrt(1-.25*sq(1-double(i)/n)), r=1-.1*A*h;
            const double p=changed ? 2*t/(r+sqrt(r*r+.2*t)) : t;
            C[i]=h*(p-A*h)+(sign>0?.30:-1.2)/(8*n*n);
            B[i]=-h*(t+A*h)-(sign>0?1.6:0.)/(8*n*n);
        }
        Row<sign> fin[2]{};
        for(int side=0;side<2;side++){
            Row<sign> tmp[2]{};
            auto wall=U[side]+n;
            for(int i=0;i<=n;i++) {
                auto& g=i==n?fin[side]:tmp[i%2];
                double roof=wall[i];
                if(i==n)roof=min(U[0][2*n],U[1][2*n]);
                if(tube)roof=min(roof,C[i]);
                if(tube)assert(roof-B[i]>=1.15);
                g.init(n,roof,.125,tube?B[i]:-tail);
                if(!i) {
                    g.gaps(wall[i]);
                    g.move(prev[side],n);
                    if(tube)g.gaps(roof);
                } else {
                    auto& old=tmp[1-i%2];
                    if(tube) {
                        const double a=min(C[i-1],wall[i-1]),b=min(C[i],wall[i]);
                        bool take=wall[i-1]+wall[i]<C[i-1]+C[i];
                        const double x=sign<0?a:take?wall[i-1]:C[i-1],y=sign<0?b:take?wall[i]:C[i];
                        assert(abs(x-y)<.12 && abs(B[i]-B[i-1])<.12);
                        old.gaps(x);
                        g.gaps(y);
                        g.strip(old,n,B[i-1],B[i]);
                    } else {
                        g.gaps(wall[i]);
                        g.move(old,n);
                    }
                }
                if(i<n)g.weight();
            }
        }
        auto& l=fin[0];auto& r=fin[1];
        assert(l.n==r.n);
        double mass=0;
        for(int i=0;i<l.n;i++)mass+=l.v[i]*r.v[i]*l.wt[i];
        return mass*(1+sign*1.e-9);
    }
};
void saving(int kind) {
    assert(kind==12 || kind==24 || kind==48);
    constexpr int n=64,q=100;
    Tube<-1> lo(n,kind,true);
    Tube<1> hi(n,kind,true),den(n,kind,false);
    printf("%d %d %d %.12f\n",n,q,kind,den.mass(0));
    #pragma omp parallel for schedule(dynamic)
    for(int i=3*q/4-1;i<=9*q/4+1;i++) {
        double t=double(i)/q;
        double x=lo.mass(t),y=hi.mass(t),z=lo.mass(t,true);
        printf("%d %.12f %.12f %.12f\n",i,x,y,z);
    }
}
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
    else if(argc==2 && !strcmp(argv[1],"--six-old")) Tilt::six(1);
    else if(argc==2 && !strcmp(argv[1],"--six-new")) Tilt::six(2);
    else if(argc==3 && !strcmp(argv[1],"--saving")) Tilt::saving(atoi(argv[2]));
    else return 1;
}
