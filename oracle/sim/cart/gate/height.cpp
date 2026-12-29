// Directed conditional prices by signed winning location. See cart-walls.md.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <cstdint>
#include "../two/gauss.h"
#ifdef NDEBUG
#error Enable assertions
#endif
using namespace std;

constexpr double norm=.398942280401433, epsilon=1e-8;
constexpr int lim=512;
// One inherited line on the left or on the right of the search.
constexpr int H=4, states=2*H+1;
using Walls=array<double,H>;
constexpr Walls levels={-.5,0,.5,1.};
constexpr int levels_cdf=6; // z <= -1.5, -1, ..., 1
using Counts=array<array<long long,1+levels_cdf>,states>;
using Prices=array<double,states>;
double sq(double x){return x*x;}
double cube(double x){return x*x*x;}
inline double falloff(double x){
    double y=-min(x,40.)/4096;
    double a=1+y*(1+y*(.5+y*(1./6+y*(1./24+y*(1./120+y/720)))));
    for(int i=0;i<12;i++) a*=a;
    return a;
}

struct Box{double l,h;};
Box mul(Box a,Box b){
    return {min({a.l*b.l,a.l*b.h,a.h*b.l,a.h*b.h}),
            max({a.l*b.l,a.l*b.h,a.h*b.l,a.h*b.h})};
}
struct Grid{
    int n=0;
    double x[lim],mass[lim];
};
struct Segment{
    double a,b,L,R,A,B;
};

struct Side{
    Box p,u,q,k,m;
    double v;
    Side(Box f,Box a,Box h):p(f),u{4*p.l-1,4*p.h-1},q{1-p.h,1-p.l},
      k{2*a.l*p.l*sqrt(p.l),2*a.h*p.h*sqrt(p.h)},m(h),
      v(max(h.h,a.h/sqrt(12.))){}
    Box roof(double t)const{
        // B(t) <= sqrt(U)*t*(m/(sqrt(q+Ut)+sqrt(q))-k/(1+Ut))
        if(!t)return {0,0};
        double s0=q.l+u.l*t,s1=q.h+u.h*t;
        Box g=mul(m,{1/(sqrt(s1)+sqrt(q.h)),1/(sqrt(s0)+sqrt(q.l))});
        return mul({t*sqrt(u.l),t*sqrt(u.h)},{g.l-k.h/(1+u.l*t),g.h-k.l/(1+u.h*t)});
    }
    double bottom(double t,double x)const{
        // A tangent at x to a convex lower envelope. Ignore a distant
        // lower wall on the whole side in the degenerate endpoint box.
        assert(u.l>0);
        double w=q.h+u.h*x;
        double z=max(m.h*sqrt(q.h),m.h*sqrt(q.l));
        return -(v*(sqrt(w)+(t-x)*u.h/(2*sqrt(w)))+z)/sqrt(u.l)
            -k.h*sqrt(u.h)*(x/(1+u.l*x)+(t-x)/sq(1+u.l*x));
    }
    template<bool up,bool two>
    Segment make(double a,double b)const{
        // Second derivative of the roof in normalized time.
        Box e=mul(m,{.25/pow15(q.h+u.h*b),.25/pow15(q.l+u.l*a)});
        double pad=up ? e.h-2*k.l/cube(1+u.h*b) : 2*k.h/cube(1+u.l*a)-e.l;
        pad=max(0.,pad)*pow15(u.h)*sq(b-a)*(a==0?.5:.125)+epsilon;
        Box x=roof(a),y=roof(b);
        double L=a==0 ? 0 : (up?x.h+pad:x.l-pad);
        double R=up?y.h+pad:y.l-pad;
        double A=-100,B=-100;
        if(two && u.l>0 && m.h>=-v){
            A=bottom(a,(a+b)/2)-epsilon;
            B=bottom(b,(a+b)/2)-epsilon;
            if(max(A,B)<-10 || abs(B-A)>3*sqrt(b-a)) A=B=-100;
        }
        return {a,b,L,R,A,B};
    }
    static double pow15(double x){return x*sqrt(x);}

    // Endpoint tilting. Conditional on the pin and its height band,
    // the weight for a line h is proportional to (c-B(1))_+.
    double intercept(Box z,double h)const{
        return 2*h*sqrt(h>=0?p.h:p.l)-z.l*sqrt(z.l>=0?q.l:q.h);
    }
    Walls edges(Box z)const{
        Walls out;
        for(int h=0;h<H;h++){
            double c=intercept(z,levels[h])+epsilon;
            double s=sqrt(c>=0?u.l:u.h);
            out[h]=s==0?10.:clamp(c/s+epsilon,-10.,10.);
        }
        return out;
    }
    double rate(Box z,double h)const{
        double d=(m.l>=0?m.l/(sqrt(q.h+u.h)+sqrt(q.h)):m.l/(2*sqrt(q.l)))-k.h;
        double span=max(0.,intercept(z,h))+1.254*sqrt(u.h)+max(0.,-d)*u.h;
        return max(0.,min(1.,sqrt(q.l)/(span+epsilon))-epsilon);
    }
    double shift(double t,double extra)const{
        if(t==0)return 0;
        return t*sqrt(u.h)/(sqrt(q.l+u.h*t)+sqrt(q.l))+extra;
    }
    double padding(int n)const{
        double extra=0;
        for(int i=0;i<n;i++){
            double a=sq(double(i)/n),b=sq(double(i+1)/n);
            double size=.25*pow15(u.h)/pow15(q.l+u.h*a);
            extra=max(extra,sq(b-a)*size*(i?.125:.5));
        }
        return extra+epsilon;
    }
    template<bool up,bool two,bool bound>
    double mass(int n,double delta=0.,const Walls *edge=nullptr,Walls *result=nullptr)const{
        if(edge)result->fill(up?1.e6:0.);
        double extra=bound ? padding(n):0.;
        Segment w[16];
        for(int i=0;i<n;i++){
            double a=sq(double(i)/n),b=sq(double(i+1)/n);
            w[i]=make<!bound,two>(a,b);
            // The same exact polygon is used in the upper and lower sums.
            if(bound){
                if(a)w[i].L+=(up?2*epsilon:0)-delta*shift(a,extra);
                w[i].R+=(up?2*epsilon:0)-delta*shift(b,extra);
            }
        }
        Grid grids[2];
        for(int i=0;i<n;i++){
            auto [a,b,L,R,A,B]=w[i];
            bool low=A!=-100;
            double d=b-a,s=sqrt(d),f=1/d;
            double sd=i+1<n?min(s,sqrt(w[i+1].b-b)):s;
            double x=max(B,-7.00000001*sqrt(b)),y=min(R,7.00000001*sqrt(b));
            if(i+1<n){
                x=max(x,w[i+1].A);
                y=min(y,w[i+1].L);
            }
            if(y<=x){
                if(edge)result->fill(up?.0001*n:0.);
                return up?.000002*n:0;
            }
            double change=max(abs(R-L),abs(B-A))/s;
            assert(change<=8 && abs(R)<=24 && abs(L)<=24);
            assert(!low || (abs(A)<=24 && abs(B)<=24 && (i || A<0)));
            double width=change<1.6?3.49:change<3?2.70:1.5;
            if(i+1<n){
                auto t=w[i+1];
                double last=max(abs(t.R-t.L),abs(t.A-t.B))/sqrt(t.b-t.a);
                width=min(width,last<1.6?3.49:last<3?2.70:1.5);
            }
            Grid &z=grids[i%2],&prev=grids[1-i%2];
            z.n=0;
            double start=x;
            int stops=(edge && i+1==n)?H:0;
            for(int cut=0;cut<=stops;cut++){
              double end=cut<stops?min(y,(*edge)[cut]):y;
              if(end<=start)continue;
              int panels=max(1,(int)ceil((end-start)/(width*sd)));
              double dx=(end-start)/panels;
              assert(z.n+panels*22<=lim);
              for(int u0=0;u0<panels*22;u0++){
                int j=z.n++;
                double t=start+dx*(u0/22+pts[u0%22]);
                z.x[j]=t;
                double dot=0;
                double k=2*(R-t)*f;
                double lowK=2*(t-B)*f;
                constexpr double sign=up?1:-1;
                if(!i){
                    double g=max(0.,falloff(.5*t*t*f)+sign*1e-10);
                    dot=g*max(0.,k+sign*1e-9);
                    if(low)dot*=max(0.,1-falloff(-A*lowK)+1e-8);
                }else{
                    if(low){
                        #pragma omp simd reduction(+:dot)
                        for(int r=0;r<prev.n;r++){
                            double h=prev.x[r];
                            double g=falloff(.5*sq(t-h)*f)+1e-10;
                            double pr=1-falloff((L-h)*k)+1e-8;
                            double pl=1-falloff((h-A)*lowK)+1e-8;
                            dot+=g*pr*pl*prev.mass[r];
                        }
                    }else{
                        #pragma omp simd reduction(+:dot)
                        for(int r=0;r<prev.n;r++){
                            double h=prev.x[r];
                            double g=max(0.,falloff(.5*sq(t-h)*f)+sign*1e-10);
                            double pr=max(0.,1-falloff((L-h)*k)+sign*1e-8);
                            dot+=g*pr*prev.mass[r];
                        }
                    }
                }
                z.mass[j]=dot*dx*wts[j%22]*norm/s*(1+sign*1e-10);
              }
              start=end;
            }
        }
        double total=0;
        auto &z=grids[(n-1)%2];
        for(int j=0;j<z.n;j++) total+=z.mass[j];
        if(edge){
            for(int h=0;h<H;h++){
                double sum=0;
                for(int j=0;j<z.n;j++){
                    double gap=(*edge)[h]-z.x[j];
                    sum+=max(0.,gap+(up?1e-10:-1e-10))*z.mass[j];
                }
                (*result)[h]=up?sum*(1+1e-9)+.0001*n:max(0.,sum*(1-1e-9)-.0001*n);
            }
        }
        assert(total>=0 && total<1000);
        return up?total*(1+1e-9)+.000002*n:max(0.,total*(1-1e-9)-.000002*n);
    }
};

constexpr long long W=1000000000, S=1000000;
struct Band{
    long long a,b,d;
};
long long price(vector<Band> const& rows,long long gain){
    long long l=0,h=min(gain,S)+1;
    while(l+1<h){
        auto v=(l+h)/2;
        __int128_t integral=0;
        for(auto [a,b,d]:rows){
            integral+=(__int128_t)(d>=v?a:b)*(d-v);
            if(integral<0)break;
        }
        (integral<0?h:l)=v;
    }
    return l;
}

Counts check(Box len,Box p,int step,int pan){
    assert(len.l>=1 && len.h<=8);
    Box A{Side::pow15(len.l)/4,Side::pow15(len.h)/4};
    Box S0{2*A.l*sqrt(p.l*(1-p.l)),2*A.h*sqrt(p.h*(1-p.h))};
    // On any small negative switch with m<=tau, the noise has
    // magnitude at least sqrt(3/4)*A+|m|.
    double G=sq(S0.l);
    long long gain=max(0LL,(long long)((G-epsilon)*S));
    array<vector<Band>,states> rows;
    Prices tilt{};
    int start=-(int)ceil(min(4.,S0.h+A.h/sqrt(12.))*step)-1;
    int end=step;
    Box q{1-p.h,1-p.l};
    Box peak{S0.l+1,S0.h+1};
    Side L(p,A,peak),R(q,A,peak);
    for(int j=start;j<end;j++){
        Box z{double(j)/step,double(j+1)/step};
        Box m{S0.l+z.l,S0.h+z.h};
        double near=max({0.,z.l,-z.h}),far=max(-z.l,z.h);
        double floor=min(G,sq(near));
        bool test=m.h>=-A.h/sqrt(12.)-epsilon;
        if(!test)floor=G;
        else if(m.l<=A.h/sqrt(12.)+epsilon){
            double D=sqrt(.75)*A.l+max({0.,m.l,-m.h});
            floor=min(floor,G-max(0.,cube(len.h)/12-D*D));
        }
        long long d=max(0LL,(long long)((floor-epsilon)*S));
        Side left(p,A,m),right(q,A,m);
        // Use opposite ends for the monotone entrance coefficients.
        double wa=max(0.,falloff(.5*sq(far))-1e-10);
        double a=wa*L.mass<false,false,true>(pan,1-z.l)*R.mass<false,false,true>(pan,1-z.l);
        double wb=falloff(.5*sq(near))+1e-10;
        double b=wb*L.mass<true,false,true>(pan,1-z.h)*R.mass<true,false,true>(pan,1-z.h);
        // Compare miss probabilities under the same relaxed roof.
        Walls bound[2];
        double any[2];
        for(int i=0;i<2;i++){
            const Side &side=i?right:left;
            any[i]=1;
            bound[i].fill(1);
            if(d==gain || len.l>=4.75)continue;
            Walls edge=side.edges(z),lower,upper;
            double lo=side.mass<false,false,false>(pan,0,&edge,&lower);
            double hi=side.mass<true,true,false>(pan,0,&edge,&upper);
            if(lo>0)any[i]=min(1.,hi/lo);
            for(int h=0;h<H;h++){
                bound[i][h]=any[i];
                if(edge[h]<10 && lower[h]>0)
                    bound[i][h]=min(any[i],upper[h]/lower[h]);
            }
        }
        for(int v=0;v<states;v++){
            int side=v/H,h=v%H;
            double ratio=any[0]*any[1], rate=0.;
            if(v!=2*H){
                ratio=any[1-side]*bound[side][h];
                rate=(side?right:left).rate(z,levels[h]);
            }
            double pay=gain-(gain-d)*ratio;
            long long e=max(d,(long long)(pay-.01));
            long long hi=1+(long long)(b*(W+1)*(falloff(tilt[v])+1e-10));
            tilt[v]+=rate/step;
            long long lo=max(0LL,(long long)(a*(W-1)*(falloff(tilt[v])-1e-10)));
            assert(lo<=hi && d<=e && e<=gain);
            rows[v].push_back({lo,hi,e});
        }
    }
    Counts out;
    for(int i=0;i<states;i++){
        auto &r=rows[i];
        out[i][0]=price(r,gain);
        // The central probability below each edge is smallest
        // when the mass below is low and the mass above is high.
        for(int t=0;t<levels_cdf;t++){
            long long l=0,h=0;
            for(int j=start;j<end;j++){
                if(2*(j+1)<=step*(t-3))l+=r[j-start].a;
                else h+=r[j-start].b;
            }
            assert(l>=0 && h>=0);
            out[i][t+1]=l?(__int128_t)S*l/(l+h):0;
        }
    }
    return out;
}

// With flat roof, the entrance law has density -2x phi(x) on x<0.
// The integrator uses the slightly lifted polygon in this diagnostic.
void check_flat(){
    Side arm({.5,.5},{0,0},{0,0});
    Walls edge={-1,0,1,1.5}, weighted;
    double total=arm.mass<false,false,false>(6,0,&edge,&weighted);
    assert(abs(total-2*norm)<.00002);
    Walls exact={.317310507862914,1,1+2*norm,1+3*norm};
    for(int h=0;h<H;h++)assert(abs(weighted[h]-exact[h])<.0007);
    // The third band cannot rescue the negative prefix at price 2.
    assert(price({{1,2,4},{2,3,0},{20,20,100}},100)==1);
}

// Upper bounds on all prices in the pointwise two-line relaxation.
// The extra cap on the winning height need not occur in a real history.
struct Block{
    Walls h;
    array<Walls,H> price{};
    double at(double x,double y,double b)const{
        double ans=b;
        for(int i=0;i<H;i++)for(int j=0;j<H;j++)
            if(x>=h[i] && y>=h[j])ans=min(ans,price[i][j]);
        return ans;
    }
};
Block obstruction(int l,Walls grid,Block const& child,int n,int k,int top){
    Block out{grid};
    array<Walls,H> den{},num{},abs_sum{};
    double base=l==4?1.3333333:l==8?4.4:10;
    double b=cube(l)/12, A=Side::pow15(l)/4;
    for(int j=-8*k;j<top;j++){
        double a=double(j)/k,c=double(j+1)/k;
        Box m{A+a,A+c};
        Side arm({.5,.5},{A,A},m);
        Walls low,high,x,y,bad;
        for(int i=0;i<H;i++){
            x[i]=sqrt(2.)*grid[i]-c/sqrt(2.)-epsilon;
            y[i]=sqrt(2.)*grid[i]-a/sqrt(2.)+epsilon;
            assert(-10<x[i] && y[i]<10);
        }
        arm.mass<false,false,true>(n,0,&x,&low);
        arm.mass<true,false,false>(n,0,&y,&high);
        double r=falloff(.5*sq(max(abs(a),abs(c))))-1e-10;
        double R=falloff(.5*sq(min(abs(a),abs(c))))+1e-10;
        double t=sq(max(abs(a),abs(c)));
        // Union bound for a negative win. Tilt toward a crossing on
        // one arm, majorize its roof by a line and use reflection.
        bad=high;
        if(m.l>epsilon){
            double alpha=1.414*m.l-epsilon;
            double beta=.517*m.l+.353*A-epsilon;
            double v=beta+max(beta,alpha);
            double d=.165*A+max(.708*c,.517*c)+epsilon+v;
            double h=v*alpha+min(0.,v*beta-.5*sq(v));
            double decay=falloff(max(0.,h-epsilon))+1e-10;
            for(int i=0;i<H;i++){
                double e=y[i]+v;
                assert(d>=0 && e>=0);
                double two=2*(1+d*e+.4*max(d,e));
                bad[i]=min(bad[i],decay*two);
            }
        }
        // No line at the new endpoint can lie below the actual
        // cap at one quarter. Round this necessary slope down.
        double cut=.12298*(A/sqrt(8.))+min(.30865*a,.30864*a)-epsilon;
        Walls kids;
        for(int i=0;i<H;i++){
            double old=(grid[i]-.5*c)/sqrt(2.)-epsilon;
            kids[i]=child.at(cut,old,b/8);
        }
        for(int i=0;i<H;i++)for(int j=0;j<H;j++){
            double d=min(b,t+kids[i]+kids[j]);
            double w=high[i]*high[j];
            double loss=min(w,bad[i]*high[j]+bad[j]*high[i]);
            den[i][j]+=r*low[i]*low[j];
            num[i][j]+=(d-base)*(d>base?R*w:r*low[i]*low[j])+R*(b-d)*loss;
            abs_sum[i][j]+=R*b*w;
        }
    }
    for(int i=0;i<H;i++)for(int j=0;j<H;j++){
        assert(den[i][j]/k>.01 && abs_sum[i][j]<10000*den[i][j]);
        out.price[i][j]=base+max(0.,num[i][j]/den[i][j])+.00001;
    }
    for(int i=0;i<H;i++){
        for(int j=0;j<H;j++)
            out.price[i][j]=out.price[j][i]=max(out.price[i][j],out.price[j][i]);
        printf("length %d slope %6.3f upper diagonal %.6f\n",l,grid[i],out.price[i][i]);
    }
    return out;
}

void limit_test(){
    Block b{{10,10,10,10}};
    int k=128,n=10;
    auto d=obstruction(4,{-.375,-.125,.075,.25},b,n,k,96);
    auto e=obstruction(8,{-.25,.125,.375,.625},d,n,k,96);
    auto f=obstruction(16,{.25,.625,1.,1.5},e,n,k,96);
    assert(f.price[1][1]<11.30);
}

int main(int argc,char**argv){
    check_flat();
    if(argc==2 && !strcmp(argv[1],"--obstruction")){
        limit_test();
        return 0;
    }
    assert(argc==7);
    int n=atoi(argv[1]),m=atoi(argv[2]),k=atoi(argv[3]),pan=atoi(argv[4]);
    int first=atoi(argv[5]),end=atoi(argv[6]);
    assert(n>0 && m>0 && k>0 && n<=128 && m<=512 && k<=256 &&
        n*1<=first && end<=n*12 && first<end && 2<=pan && pan<=10);
    assert(!(n&(n-1)) && !(m&(m-1)) && !(k&(k-1)));
    #pragma omp parallel for schedule(dynamic) ordered
    for(int i=first;i<end;i++){
        vector<Counts> vals;
        for(int j=0;j<m;j++){
            Box p{.25+.25*j/m,.25+.25*(j+1)/m};
            vals.push_back(check({double(i)/n,double(i+1)/n},p,k,pan));
        }
        #pragma omp ordered
        {
            printf("%d",i);
            for(auto &col:vals)for(auto &row:col)for(auto x:row)printf(" %lld",x);
            puts("");
            fflush(stdout);
        }
    }
}
