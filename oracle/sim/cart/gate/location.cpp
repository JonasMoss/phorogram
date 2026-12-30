// CART prices averaged over signed locations. See cart-walls.md.
#include "height_kernel.h"
#include "height_profile.h"
#include "height_flux.h"
#include "height_parabola.h"

struct Arm{
    Values low,miss;
    Arm()=default;
    Arm(Box p,Box A,Box t,Box z,int n,bool two){
        Side side(p,A,{A.l+t.l,A.h+t.h});
        Box bounds[12];
        for(int i=0;i<=n;i++)bounds[i]=side.tight(sq(double(i)/n),A,t);
        Weights lo(p,z,false),hi(p,z,true);
        low[NS]=side.mass<false,false,false>(n,0,nullptr,nullptr,&lo,&low,bounds);
        miss[NS]=two?side.mass<true,true,false>(n,0,nullptr,nullptr,&hi,&miss,bounds):
                     side.mass<true,false,false>(n,0,nullptr,nullptr,&hi,&miss,bounds);
    }
};
// Compare conditional miss probabilities using the same upper polygon.
struct Ratios{
    Values a;
    Ratios(){a.fill(1);}
    Ratios(Box p,Box A,Box t,Box z,int n){
        Side side(p,A,{A.l+t.l,A.h+t.h});
        Box bounds[12];
        for(int i=0;i<=n;i++)bounds[i]=side.tight(sq(double(i)/n),A,t);
        Weights edge(p,z,true);
        edge.left=edge.right=1;
        for(int i=0;i<NS;i++){
            double c=side.intercept(z,slopes[i])+epsilon;
            double s=sqrt(c>=0?side.u.l:side.u.h);
            edge.knots[i]=edge.intercept[i]=s?clamp(c/s+epsilon,-10.,10.):10.;
        }
        sort(edge.knots.begin(),edge.knots.end());
        Values lo,hi;
        lo[NS]=side.mass<false,false,false>(n,0,nullptr,nullptr,&edge,&lo,bounds,true);
        hi[NS]=side.mass<true,true,false>(n,0,nullptr,nullptr,&edge,&hi,bounds);
        a[NS]=lo[NS]?min(1.,hi[NS]/lo[NS]+1e-10):1.;
        for(int h=0;h<NS;h++){
            a[h]=a[NS];
            if(lo[h] && edge.intercept[h]<10.)a[h]=min(a[h],hi[h]/lo[h]+1e-10);
        }
    }
};
Box fractions(int j,int count){
    return {.25+.25*sq(double(j)/count),.25+.25*sq(double(j+1)/count)};
}
double signal(double length){return length*sqrt(length)/4;}
struct Region{
    Box p,z;
    Arm a,b;
    double lo,hi,d,g;
    Region()=default;
    Region(Box p,Box A,Box t,int n,int j,int count):
        p(p),
        z{t.l+A.l*(1-2*sqrt(p.h*(1-p.h))),t.h+A.h*(1-2*sqrt(p.l*(1-p.l)))},
        a(p,A,t,z,n,A.l<2.6),
        b({1-p.h,1-p.l},A,t,z,n,A.l<2.6){
        refine(A,t,j,count);
    }
    void refine(Box A,Box t,int j,int count){
        z={t.l+A.l*(1-2*sqrt(p.h*(1-p.h))),t.h+A.h*(1-2*sqrt(p.l*(1-p.l)))};
        double near=max({0.,z.l,-z.h}),far=max(-z.l,z.h);
        lo=max(0.,falloff(.5*sq(far))-1e-10)
             /sqrt(p.h*(1-p.h)*(2-sq(double(j)/count)));
        hi=(falloff(.5*sq(near))+1e-10)
             /sqrt(p.l*(1-p.l)*(2-sq(double(j+1)/count)));
        g=4*A.l*A.l*p.l*(1-p.l);
        d=min(g,sq(near));
        if(A.h+t.h < -A.h/sqrt(12.)-epsilon)d=g;
        else if(A.l+t.l <= A.h/sqrt(12.)+epsilon)
            d=min(d,g-max(0.,4*sq(A.h)/3-sq(sqrt(.75)*A.l+max({0.,A.l+t.l,-A.h-t.h}))));
        d=max(0.,d-epsilon);g=max(0.,g-epsilon);
        assert(d<=g && z.l<=z.h);
    }
};
int start(Box A,int k){return -(int)ceil(min(4.,1.289*A.h)*k)-1;}
// Direct mass below the signed ceiling on [1,3] for all line pairs.
// No entrance derivative is required on this interval.
using Matrix=array<Values,NS+1>;
template<bool upper>Matrix cumulative(double A,double t,int pan=8){
    constexpr double pad=upper?1:-1;
    double m=A+t;
    auto roof=[&](double u){
        double h=sqrt(u*(4-u))*.5;
        return m*h-A*h*h;
    };
    double d=2./pan,s=sqrt(d);
    double bend=upper?.25*m/(m>0?.649:1)-.5*A:
                        .5*A-.25*m/(m>0?1:.649);
    double delta=pad*(max(bend,0.)*sq(d)*.125+epsilon);
    constexpr int limit=768;
    struct Nodes{int n;double x[limit];Values val[limit];};
    Nodes arr[2];
    double L=0;
    Matrix ans{};
    for(int step=0;step<=pan/2;step++){
        auto &g=arr[step%2],&old=arr[1-step%2];
        g.n=0;
        double R=roof(1+step*d)+delta;
        if(step)assert(abs(R-L)<=3*s);
        assert(-7<R && R<7);
        int cuts=step==0?NS:0;
        double bottom=-7.00000001;
        for(int i=0;i<=cuts;i++){
            double end=i<cuts?min(R,slopes[i]):R;
            if(end<=bottom)continue;
            int panels=max(1,int(ceil((end-bottom)/(2.70*s))));
            double width=(end-bottom)/panels;
            assert(g.n+panels*22<=limit);
            for(int j=0;j<panels*22;j++){
                int r=g.n++;
                double y=g.x[r]=bottom+width*(j/22+pts[j%22]);
                double wt=width*wts[j%22]*(1+pad*1e-10);
                if(step==0)
                    wt*=norm*max(0.,falloff(.5*y*y)+pad*1e-10);
                auto &v=g.val[r];
                if(!step){
                    for(int h=0;h<NS;h++)v[h]=wt*max(0.,slopes[h]-y+pad*1e-10);
                    v[NS]=wt;
                    continue;
                }
                v.fill(0);
                for(int b=0;b<old.n;b++){
                    double x=old.x[b];
                    if(!upper && abs(y-x)>8*s)continue;
                    double tr=max(0.,falloff(.5*sq(y-x)/d)+pad*1e-10)
                                *max(0.,1-falloff(2*(R-y)*(L-x)/d)+pad*1e-8);
                    for(int h=0;h<=NS;h++)v[h]+=tr*old.val[b][h];
                }
                if(step==pan/2){
                    for(int h=0;h<=NS;h++)for(int k=0;k<=h;k++)
                        ans[h][k]+=v[h]*v[k]*wt*sq(norm/s);
                }else for(double &a:v)a*=wt*norm/s;
            }
            bottom=end;
        }
        L=R;
    }
    for(int h=0;h<=NS;h++)for(int k=0;k<=h;k++)
        ans[h][k]=ans[k][h]=max(0.,ans[h][k]*2/norm*(1+pad*1e-9)+pad*2e-7);
    return ans;
}

constexpr int unit=1000000;
constexpr long long scale=1000000000;
bool expanded=true;
// Twenty line slopes and a free endpoint. Extra labels keep a
// guaranteed continuation into the middle half.
constexpr int extra=13,lastSlope=NS+extra;
constexpr double reachEnd=15./32;
// In pressure mode keep the twelve original slopes, padding with
// repeated final knots. Price only one copy of that last line.
constexpr int legacy=12;
bool skip(int h){return !expanded && h>=legacy && h<NS;}
int basic(int h){return h>NS?h-NS-1:h;}
int farther(int h){return h<extra?h+NS+1:h;}
using Pair=array<int,lastSlope+1>;
using Table=array<Pair,lastSlope+1>;
using History=vector<Table>;
using Wide=__int128_t;
using Count=long long;
struct Atom{ Count mass; int price; };

// For lengths above four require the parabolic endpoint constraint
// in cart-walls.md. In pressure mode retain the original slopes and tail prices.
int bucket(double H){
    return lower_bound(slopes.begin(),slopes.end(),H+epsilon)-slopes.begin();
}
double ceiling(Box p,Box z,Box A,bool extend=false){
    double r=1/p.l-1.75;
    double t=.5*r*(r>=0?A.h*Side::pow15(p.h):A.l*Side::pow15(p.l));
    // Also enclose the exact ratio Y(u)/u on eight subintervals.
    double old=t+max(.25*z.h,.25*z.h/sqrt(1-p.h));
    if(extend)return old;
    double curvature=expanded && A.h*Side::pow15(p.h)>=2-epsilon ? .5 : 0.;
    double alt=-100;
    double a=sqrt(1-p.h),b=sqrt(1-p.l);
    for(int j=0;j<=8;j++){
        double x=j/32.,w=x/(1-x);
        double g=b/(p.l*(b+sqrt(1-p.l+w)))-1+x+curvature*(.25-x);
        double q=z.h>0?a:b;
        double val=g*(g>=0?A.h*Side::pow15(p.h):A.l*Side::pow15(p.l))
                    +.5*z.h/(q+sqrt(q*q+w));
        alt=max(alt,val);
    }
    alt+=max(0.,A.h+z.h)*2.4/(8*32*32);
    return min(old,alt);
}
int cut(Box p,Box z,Box A){
    return p.l<1./3?NS:bucket(ceiling(p,z,A));
}
int remote(Box p,Box z,int h,Box A){
    if(h==NS)return NS;
    double drop=expanded && A.l>2+epsilon ? .125*A.l*sqrt(p.l)*(1-p.h) : 0.;
    return bucket(slopes[h]*sqrt(slopes[h]>=0?p.h:p.l)-
                  .5*z.l*sqrt(z.l>=0?1-p.h:1-p.l)-drop);
}
// Conditional credits from an endpoint line shorter than one quarter.
// Only use reaches which cover the outer quarter of either grandchild.
struct Partial{
    int first=NS;
    Pair cdf{};
    Partial(Box p,Box z,Box A,bool partial_line){
        if(!partial_line || p.l>=1./3 || 13*p.l<4)return;
        double H=max(0.,ceiling(p,z,A)+epsilon);
        double r=4-1/p.l;
        double sd=sqrt(1/r-1)+epsilon;
        double den=max(H,.345+.5*H);
        for(int h=0;h<NS;h++){
            if(slopes[h]<H)continue;
            first=min(first,h);
            double x=(slopes[h]-H)/sd;
            double tail=(min(.5,.4/max(x,.5))+.4*sd/den)*falloff(.5*sq(x));
            cdf[h]=max(0,int(unit*(1-tail-epsilon)));
        }
    }
    int value(const Table &a,int k)const{
        Count money=Count(unit)*a[NS][k];
        for(int h=first;h<NS;h++)money+=Count(cdf[h])*(a[h][k]-a[h+1][k]);
        return int(money/unit);
    }
};
// A ceiling extending into the search excludes some signed pins.
// Only the shorter arm can end inside this support.
int feasible(Box p,Box z,Box A){
    if(!expanded || p.h>reachEnd)return 0;
    double edge=.5*z.l*sqrt((1-(z.l>=0?p.h:p.l))/(z.l>=0?p.h:p.l));
    double value=edge-.5*A.h*(p.h-.25);
    return lower_bound(slopes.begin(),slopes.end(),value-epsilon)-slopes.begin();
}
int longer(Box p,Box z,Box A,int fallback){
    if(!expanded || 4*(1-reachEnd)*p.l<1)return fallback;
    return farther(bucket(ceiling(p,z,A,true)));
}
int carry(Box p,int h,int x){
    // Even in a short-line mixture the parent controls at least
    // 3/16 of its length at the old endpoint.
    return h>NS || (expanded && p.h*reachEnd<=3./16)?farther(x):x;
}
// Lower envelopes for stopping or splitting. See cart-walls.md.
// Entries are in cost units until the last conversion to millionths.
struct Chord {
    double b,c,s,n,keep,loss;
    Chord(Box A,Box t,const Region &r){
        b=4*sq(A.l)/3-epsilon;
        c=4*sq(A.h)/3-r.g+epsilon;
        s=min(b,sq(sqrt(.75)*A.l+max({0.,A.l+t.l,-A.h-t.h}))-epsilon);
        n=max(0.,sq(max({0.,r.z.l,-r.z.h}))-epsilon);
        keep=clamp((s-n)/c,0.,1.);
        double mx=min(b,sq(sqrt(.75)*A.h+max(A.h+t.h,-A.l-t.l))+epsilon);
        loss=clamp((mx-n)/c,0.,1.);
    }
    int value(int credit,int full,double miss)const{
        double x=double(credit)/unit;
        double all=max(double(full)/unit,b-loss*(c-x));
        double part=min(all,keep*x+min(n,s));
        double v=all-miss*(all-part);
        return int((v-epsilon)*unit);
    }
};
struct Children {
    Partial reach;
    Pair a,b;
    int lo,hi,i;
    int first,second,farL,farR,threshold;
    const History &tab;
    Children(int i,const Region &r,Box A,const History &tab,bool partial_line):
         reach(r.p,r.z,A,partial_line),lo(int(i*r.p.l)),hi(min(i/2,int((i+1)*r.p.h))),i(i),tab(tab){
        Box q{1-r.p.h,1-r.p.l};
        first=cut(r.p,r.z,A);
        second=cut(q,r.z,A);
        threshold=feasible(r.p,r.z,A);
        farL=longer(r.p,r.z,A,first);
        farR=longer(q,r.z,A,second);
        for(int h=0;h<=(expanded?lastSlope:NS);h++){
            a[h]=carry(r.p,h,remote(r.p,r.z,basic(h),A));
            b[h]=carry(q,h,remote(q,r.z,basic(h),A));
        }
    }
    int value(int h,int k)const{
        int x=a[h],y=b[k];
        int ans=1000000000;
        for(int j=lo;j<=hi;j++){
            int t=i-j;
            int left=reach.first<NS?reach.value(tab[j],x):max(tab[j][first][x],tab[j][farL][x]);
            int z=left+min(max(tab[t-1][second][y],tab[t-1][farR][y]),
                           max(tab[t][second][y],tab[t][farR][y]));
            ans=min(ans,z);
        }
        return ans;
    }
};
// Starting at the preceding price, successively remove unaffordable
// atoms. At most n removals. Only the final quotient is rounded down.
int advance(int old,Wide den,Atom *a,int n){
    if(!den){
        for(int j=0;j<n;j++)old=min(old,a[j].price);
        return old;
    }
    int u=n;
    for(;;){
        Wide d=den,p=den*old;
        for(int j=0;j<u;j++){
            d+=a[j].mass;
            p+=Wide(a[j].mass)*a[j].price;
        }
        int next=0;
        for(int j=0;j<u;j++)if(d*a[j].price<p)a[next++]=a[j];
        if(u==next || !u)return int(p/d);
        u=next;
    }
}
// The five slopes for (R) use raw, two-orientation masses.
// loss[h] includes the adverse part only, so any tighter test is allowed.
constexpr int CRED=5;
struct Credit{
    int direct,selected,lambda[CRED];
    Wide loss[NS][CRED]{};
    int bound(int h,int v,Count rate)const{
        if(h==NS || !rate)return v;
        for(int j=0;j<CRED;j++){
            if(lambda[j]<=v)continue;
            Wide a=loss[h][j];
            if(a<Wide(lambda[j]-v)*rate)v=lambda[j]-int((a+rate-1)/rate);
        }
        return v;
    }
};
Credit credits[2304];
// Arm entrance derivative in the same units as loss, rounded down.
Count amount(double f,double U){
    assert(U>0);
    double a=2.50662827*32*64*scale*f/sqrt(U);
    assert(a>=0 && a<1.e18);
    return Count(a);
}
int improve(int j,int h,Count rate,int base){
    return j<288?base:credits[j].bound(h,base,rate);
}
int selected(const Children &s,const Region &r){
    Count l=amount(r.a.low[NS],4*r.p.h-1),h=amount(r.b.low[NS],3-4*r.p.l);
    int v=1000000000;
    auto cost=[&](int i,int label,Count weight){
        return improve(i,label,weight,s.tab[i][label][NS]);
    };
    for(int j=s.lo;j<=s.hi;j++){
        int t=s.i-j;
        v=min(v,cost(j,s.first,l)+min(cost(t,s.second,h),cost(t-1,s.second,h)));
    }
    return v;
}
// Additional child prices under the free parent at a specified pin.
// Take minima of the two increases separately over possible lengths.
void pressure_row(int j,int step,int top,const Children &s,const Region &r,
                  Count F,Count B,int price){
    Count l=amount(r.a.low[NS],4*r.p.h-1),h=amount(r.b.low[NS],3-4*r.p.l);
    auto extra=[&](int i,int label,Count weight){
        int base=s.tab[i][label][NS];
        return improve(i,label,weight,base)-base;
    };
    int a=1000000000,b=a;
    for(int u=s.lo;u<=s.hi;u++){
        int t=s.i-u;
        a=min(a,extra(u,s.first,l));
        b=min({b,extra(t,s.second,h),extra(t-1,s.second,h)});
    }
    Box A{signal(double(s.i)/192),signal(double(s.i+1)/192)};
    Children alt(s.i,r,A,s.tab,true);
    int modified=price+alt.value(NS,NS)-s.value(NS,NS);
    printf("%d %d %d %lld %lld %d %d %d %d\n",j,step,top,F,B,price,a,b,modified);
}
// The fresh root has total probability one. Sum the two signed
// parts about a separate center in each band and telescope using
// the CDF at band edges. Both orientations coincide.
struct Root{
    int prior;
    Wide diff=0,weighted=0,mass=0;
    int e[64];
    Count f[64],b[64];
    Root(int p):prior(p){}
    void add(int j,int price,Count low,Count high){
        e[j]=price;f[j]=low;b[j]=high;
        weighted+=Wide(price)*low;
        mass+=low;
    }
    void finish(int top,double lower,double upper){
        int y=mass?min(top,int(weighted/mass)):top;
        diff+=Wide(prior-y)*(prior>=y?Count(lower*2.50662827*2*32*64*scale):
                            1+Count(upper*2.50662829*2*32*64*scale));
        prior=y;
        for(int j=0;j<64;j++)diff+=Wide(e[j]-y)*(e[j]>=y?f[j]:b[j]);
        weighted=mass=0;
    }
    int result(int top,double upper)const{
        Wide d=diff+Wide(prior-top)*(1+Count(upper*2.50662829*2*32*64*scale));
        Count total=(d>=0?2506628290LL:2506628270LL)*2*32*64;
        return top+int(d/total)-(d<0);
    }
};

// Four equal steps in T and two equal steps in the square-root
// location coordinate. The arm integrals use the containing box.
struct PaymentCells{
    static constexpr int m=8;
    int floors[m];
    PaymentCells(Box A,int step,int steps,int j,int count,int gain){
        for(int a=0;a<2;a++)for(int b=0;b<4;b++){
            Region q;
            q.p=fractions(2*j+a,2*count);
            q.refine(A,{double(4*step+b)/(4*steps),double(4*step+b+1)/(4*steps)},2*j+a,2*count);
            floors[4*a+b]=min(gain,int(q.d*unit));
        }
    }
};

Table price(int n,int m,int steps,int i,const vector<Matrix>&cdf,
            vector<vector<Region>>&data,const History &tab,
            const vector<vector<array<Ratios,2>>> &ratio, const vector<Matrix>&upper,bool trace=false,bool partial_line=true){
    Box A{signal(double(i)/n),signal(double(i+1)/n)};
    int top=1000000000,cap=1000000000;
    for(const auto &r:data.front()){
        for(int j=int(i*r.p.l);j<=min(i/2,int((i+1)*r.p.h));j++){
            int kids=tab[j][NS][NS]+min(tab[i-j][NS][NS],tab[i-j-1][NS][NS]);
            top=min(top,int(min(2.,r.g)*unit)+kids);
            cap=min(cap,int(min(expanded || A.h<=3.05 ? 4. : 2.,r.g)*unit)+kids);
        }
    }
    if(expanded){
        // At intermediate signal levels the entire left tail can be
        // paid by the actual winning noise, with no child contribution.
        if(A.h>3.05 && A.l<4.9){
            double floor=min(.75*sq(A.l),sq(4-.134*A.h))-epsilon;
            assert(cap<=floor*unit);
        }
        top=cap;
    }
    Root fresh(cap),direct(cap);
    auto &fee=credits[i];
    for(int t=0;t<CRED;t++)fee.lambda[t]=int((long long)cap*(t+4)/8);
    Table out{};
    for(auto &a:out)a.fill(top);
    Wide den[lastSlope+1][lastSlope+1]{};
    int band=-1;
    // Carry positive surplus across heights, at the
    // same location and orientation only. The reference stays fixed.
    bool joint=expanded;
    static thread_local Wide balance[lastSlope+1][lastSlope+1][128];
    assert(m==64);
    if(joint)memset(balance,0,sizeof balance);
    // In (19) the retained ratio is at most one and decreases along
    // each oriented column. Use the largest prefix loss at each lambda.
    static thread_local Wide saved[NS][CRED][128];
    if(joint)memset(saved,0,sizeof saved);
    Table center{};
    Wide lower[lastSlope+1][lastSlope+1]{};
    for(auto &row:data){
        band++;
        int step=2*steps-int(data.size())+band;
        for(int j=0;j<m;j++)row[j].refine(A,Box{double(step)/steps,double(step+1)/steps},j,m);
        vector<Children> kids;
        vector<Chord> pay;
        vector<PaymentCells> prices;
        prices.reserve(m);
        for(auto &r:row){
            if(expanded)prices.emplace_back(A,step,steps,int(kids.size()),m,int(r.g*unit));
            kids.emplace_back(i,r,A,tab,partial_line);
            pay.emplace_back(A,Box{double(step)/steps,double(step+1)/steps},r);
        }
        for(int h=0;h<=(expanded?lastSlope:NS);h++)for(int k=0;k<=h;k++){
            if(skip(h) || skip(k))continue;
            int H=basic(h),K=basic(k);
            Wide add=0;
            Atom entries[1024];
            int cnt=0;
            Atom opt[1024];
            Count wt[1024];
            Wide total=0;
            int &v=out[h][k];
            for(int j=0;j<m;j++){
                auto &r=row[j];
                int d=int(r.d*unit);
                auto apply=[&](int x,int y){
                    int l=basic(x),t=basic(y);
                    double lo=r.a.low[l]*r.b.low[t]*r.lo;
                    assert(lo>=0 && lo<1e7);
                    Count F=Count(lo*(scale-1));
                    add+=F;
                    if(h!=NS && ((!joint && d>=v) || (joint && d>=cap) || (x>NS && l<kids[j].threshold)))return;
                    double hi=r.a.miss[l]*r.b.miss[t]*r.hi;
                    assert(hi>=0 && hi<1e7);
                    Count M=1+Count(hi*(scale+1));
                    int gain=int(r.g*unit);
                    int boost=F>M?int(Wide(gain-d)*(F-M)/F):0;
                    Count mass=max(F,M);
                    double miss=double(M)/mass;
                    if(!ratio.empty()){
                        auto &rr=ratio[band][j];
                        double bad=rr[0].a[l]*rr[1].a[t];
                        int Q=min(unit,max(10000,1+int(bad*unit)));
                        int delta=Wide(gain-d)*(unit-Q)/unit;
                        if(delta>boost){
                            boost=delta;
                            miss=double(Q)/unit;
                            mass=max(F,Count((Wide(M)*unit+Q-1)/Q));
                        }
                    }
                    int credit=kids[j].value(x,y);
                    auto cost=[&](int v){
                        int a=d+boost+v;
                        if(!expanded || (a>=cap && h!=NS))return a;
                        return max(a,pay[j].value(v,v+gain,min(1.,miss+1.e-12)));
                    };
                    int money=cost(credit);
                    if(h==NS && k<NS){
                        for(int a=0;a<CRED;a++){
                            int d=money-fee.lambda[a];
                            Wide z=Wide(d)*(d>=0?F:mass);
                            if(joint){
                                auto &s=saved[k][a][j+(x==h?0:64)];
                                z+=s;
                                s=max(Wide(0),z);
                            }
                            if(z<0)fee.loss[k][a]-=z;
                        }
                    }else if(h==NS && k==NS){
                        if(trace && (j==36 || j==37))
                            pressure_row(j,step,cap,kids[j],r,F,mass,money);
                        direct.add(j,money,F,mass);
                        fresh.add(j,max(money,cost(selected(kids[j],r))),F,mass);
                    }
                    // Keep the fresh and raw mass calculations above
                    // separate. In (52) round down the shifted atom price.
                    int raw=money;
                    if(joint){
                        Wide &s=balance[h][k][j+(x==h?0:64)];
                        if(s && money<v)money+=int(min(Wide(v-money),s/mass));
                        // The old price v bounds the final trial from
                        // above, so this understates the next balance.
                        s=max(Wide(0),s+Wide(raw-v)*(raw>=v?F:mass));
                    }
                    if(money>=v)return;
                    auto store=[&](int value,Count low,Count high){
                        if(value>=v)return;
                        opt[cnt]={high,value};
                        wt[cnt]=low;
                        total+=Wide(high)*(v-value);
                        entries[cnt++]={high,value};
                    };
                    if(!expanded || d==gain){
                        store(money,F,mass);
                        return;
                    }
                    constexpr int cells=PaymentCells::m;
                    Count high=(mass+cells-1)/cells,low=(F+cells-1)/cells;
                    double prob=min(1.,miss+1.e-12);
                    for(int a:prices[j].floors){
                        int price=max(raw,credit+gain-int(prob*(gain-a))-1);
                        store(price+(money-raw),low,high);
                    }
                };
                apply(h,k);
                if(h!=k)apply(k,h);
            }
            assert(0<=cdf[band][H][K] && cdf[band][H][K]<100);
            Count alt=Count(cdf[band][H][K]*(h==k?2.:4.)*2.50662827*steps*m*scale);
            Wide D=den[h][k]=max(den[h][k],Wide(alt));
            int old=v;
            if(cnt)v=advance(v,D,entries,cnt);
            den[h][k]+=add;
            auto up=[&](int b)->Wide{
                assert(0<=upper[b][H][K] && upper[b][H][K]<100);
                return 1+Count(upper[b][H][K]*(h==k?2.:4.)*2.50662829*steps*m*scale);
            };
            int &z=center[h][k];
            auto &S=lower[h][k];
            Wide weights=0;
            for(int j=0;j<cnt;j++)weights+=opt[j].mass;
            int y=weights?min(v,max(0,old-int(total/weights))):v;
            // The surplus above y can be carried between bands.
            // Only the actual loose mass, not a sum of adverse atoms,
            // enters the change of center. See cart-walls.md.
            auto improve=[&](int y){
                Wide U=up(band),B=up(band+1);
                Wide prev=max(D*(old-y),S+(z-y)*(z>y?D:U));
                Wide rhs=prev+(v-y)*add;
                for(int j=0;j<cnt;j++)if(opt[j].price<v){
                    int e=opt[j].price;
                    rhs-=Wide(v-e)*wt[j]+Wide(max(0,y-e))*(opt[j].mass-wt[j]);
                }
                if(rhs>0)v=max(v,y+int(min(Wide(old-y),rhs/B)));
                // RHS was computed with the old lower estimate of v
                S=max(rhs,(v-y)*den[h][k]);z=y;
            };
            improve(y);
            if(h==NS && k==NS){
                direct.finish(cap,cdf[band][H][K],upper[band][H][K]);
                fresh.finish(cap,cdf[band][H][K],upper[band][H][K]);
            }
        }
    }
    // First close the short rows, then one long end, then both.
    for(int h=0;h<=(expanded?lastSlope:NS);h++)
        for(int k=0;k<h;k++)out[k][h]=out[h][k];
    auto join=[&](int h,int k){
        if(skip(h) || skip(k)){
            out[h][k]=out[k][h]=out[skip(h)?NS:h][skip(k)?NS:k];
            return;
        }
        int v=max(out[h][k],tab[i][h][k]);
        if(h<NS)v=max(v,out[h+1][k]);
        if(k<NS)v=max(v,out[h][k+1]);
        if(h>NS){
            v=max(v,out[basic(h)][k]);
            if(h<lastSlope)v=max(v,out[h+1][k]);
        }
        if(k>NS){
            v=max(v,out[h][basic(k)]);
            if(k<lastSlope)v=max(v,out[h][k+1]);
        }
        // In (29) each component must be certified on the search.
        // Require the one-step trial to win over the external seed.
        assert(v>tab[i][h][k]);
        out[h][k]=out[k][h]=v;
        assert(0<=v && v<=int(cube(double(i+1)/n)*unit/12)+1);
    };
    for(int h=NS;h>=0;h--)for(int k=h;k>=0;k--)join(h,k);
    if(expanded)for(int h=lastSlope;h>NS;h--)for(int k=NS;k>=0;k--)join(h,k);
    if(expanded)for(int h=lastSlope;h>NS;h--)for(int k=h;k>NS;k--)join(h,k);
    fee.direct=direct.result(cap,upper.back()[NS][NS]);
    fee.selected=max(fee.direct,fresh.result(cap,upper.back()[NS][NS]));
    assert(fee.selected<=int(cube(double(i+1)/n)*unit/12)+1);
    return out;
}
// Both endpoint slopes in physical coordinates above length 12.
// See cart-propagation.md §8. The final index means no constraint.
namespace Continuation {
constexpr int G=20,N=48,F=4*G+1,D=F+1;
using Row=array<int,D>;
using Pairs=array<Row,D>;
Pairs v[96*N+1];
// When entering the small table, either or both child walls may
// extend through reachEnd. The two bits refer to new and old ends.
Pairs longWall[3][12*N];
Table direct[12*N];
template<int n> Pairs &input(int j,Box p){
    if(n==N && j<12*N){
        int flags=(4*(1-reachEnd)*p.l>=1)+2*(p.h*reachEnd<=.25);
        if(flags)return longWall[flags-1][j];
    }
    return v[j];
}
constexpr int inf=1000000000;
int label(double h){
    return min(F,max(0,2*G+int(ceil(h*G+1.e-8))));
}
double slope(int i){
    return (i-2*G)/double(G);
}
int label(double L,double R,int h){
    return h==F ? NS : bucket(slope(h)*sqrt(slope(h)<0?L:R)+R*sqrt(R)/32);
}
int caps[385][2];
// The bound on each interval of winning locations in cart-walls.md.
// A complete alternative to combining a local payment with the
// minimum child sum. No price from either candidate is counted twice.
namespace Averaging {
constexpr int cells=Flux::n,initial=Flux::first,final=Flux::last,
              step=Flux::step,start=Flux::start,stop=Flux::stop;
Flux::Signals data;
constexpr int states[]={24,29,32,34,36,37,38,39,40,41,42,43,44,46,48,51,56,60,70,F};
constexpr int m=sizeof(states)/sizeof(int);
using Price=array<array<int,m>,m>;
constexpr int divisions=2,repeats=2;
// For a child shorter than 12 keep the continuous physical
// slope until conversion to the duration-four line table.
inline void refine(int j,Box x,double L,double R,Box z,int *row){
    if(j>=12*N)return;
    assert(j>=3*N);
    double s=double(j)/N,t=double(j+1)/N;
    double curve=t*sqrt(t)/32;
    auto unitLabel=[&](double v,bool far){
        int a=bucket(v*sqrt(v<0?s:t)+curve);
        return far?farther(a):a;
    };
    int left=NS;
    if(x.l>=1./3){
        bool far=4*(1-reachEnd)*x.l>=1;
        double r=far?reachEnd:.25;
        double gain=(.5-x.l)/4;
        double term=z.h>0 ? z.h/(4*sqrt(L*x.l*(1-x.h))) :
            z.h/(2*sqrt(R*x.h)*(sqrt(1-x.l)+sqrt(1-x.l+r/(1-r))));
        left=unitLabel((gain>0?R:L)*gain+term,far);
    }
    auto &r=direct[j][left];
    double shift=z.l<0?-z.l*.5*sqrt((1-x.l)/(L*x.l)):-z.l*.5*sqrt((1-x.h)/(R*x.h));
    bool far=x.h*reachEnd<=.25;
    for(int h=0;h<m;h++){
        int right=states[h]==F?NS:unitLabel(slope(states[h])+shift,far);
        row[h]=max(row[h],r[right]);
    }
}
// One term for the two child cells, with the incoming pair in short/long order.
template<int n>void charge(Price &out,int i,int j,double L,double R,Box p,Box z,int floor){
    Box q{1-p.h,1-p.l};
    double near=max({0.,z.l,-z.h});
    if(near>=2.5){
        for(auto &r:out)for(auto &val:r)val=min(val,floor+6250000);
        return;
    }
    int fee=max(0,int(unit*sq(near)-epsilon));
    auto fresh=[&](Box x){
        if(x.l<1./3)return F;
        double gain=(.5-x.l)/4;
        double c=(gain>0?R:L)*gain;
        return label(c+(z.h>0 ? z.h/(4*sqrt(L*x.l*(1-x.h))) : z.h/(4*sqrt(R*x.h))));
    };
    auto shift=[&](Box x){
        double y=z.l<0?-z.l*.5*sqrt((1-x.l)/(L*x.l)):-z.l*.5*sqrt((1-x.h)/(R*x.h));
        return int(ceil(y*G+1.e-8));
    };
    auto &a=input<n>(j,p)[fresh(p)];
    int idx=fresh(q);
    auto &b=input<n>(i-j-1,q)[idx],&c=input<n>(i-j,q)[idx];
    int ls=shift(p),rs=shift(q);
    int U[m],V[m],W[m];
    auto after=[](int u,int k){return u==F?F:clamp(u+k,0,F);};
    for(int u=0;u<m;u++){
        int w=after(states[u],rs);
        U[u]=a[after(states[u],ls)];
        V[u]=b[w];
        W[u]=c[w];
    }
    if(n==N){
        refine(j,p,L,R,z,U);
        refine(i-j-1,q,L,R,z,V);
        refine(i-j,q,L,R,z,W);
    }
    for(int u=0;u<m;u++)V[u]=min(V[u],W[u]);
    for(int h=0;h<m;h++){
        int left=fee+U[h];
        #pragma omp simd
        for(int u=0;u<m;u++)out[h][u]=min(out[h][u],left+V[u]);
    }
}
// Charge every loss in the same band at the same signal.
void improve(int i,Pairs &table,const Pairs &base,int floor){
    double L=double(i)/N,R=double(i+1)/N;
    double a=signal(L)-epsilon,b=signal(R)+epsilon;
    int left=int(a),right=int(b)+1;
    assert(initial<=left && right<=final);
    Price mean;
    for(int h=0;h<m;h++)for(int u=0;u<m;u++)
        mean[h][u]=1300000+min({floor+3187500,base[states[h]][states[u]],base[states[u]][states[h]]});
    for(int k=start;k<stop;k++)for(int part=0;part<divisions;part++){
        Price d[cells];
        for(int c=0;c<cells;c++){
            double lo=.5-(c+1.)/(4*cells),hi=.5-double(c)/(4*cells);
            for(auto &r:d[c])r.fill(inf);
            for(int j=max(i/4,int(lo*i)-1);j<=min(i/2,int(hi*(i+1))+1);j++){
                Box p{max(lo,double(j)/(i+1))-1.e-10,min(hi,(j+1.)/i)+1.e-10};
                if(p.l>p.h)continue;
                p.h=min(.5,p.h);
                auto offset=[](double x){return 1-2*sqrt(x*(1-x));};
                Box z{double(divisions*k+part)/(divisions*step)+a*offset(p.h)-epsilon,
                      double(divisions*k+part+1)/(divisions*step)+b*offset(p.l)+epsilon};
                charge<N>(d[c],i,j,L,R,p,z,floor);
            }
            assert(d[c][0][0]<inf);
        }
        for(int it=0;it<repeats;it++)
        for(int h=0;h<m;h++)for(int u=0;u<=h;u++){
            int v0=mean[h][u];
            assert(v0>=0 && v0<=1005000000);
            long long loss=0;
            for(int A=left;A<=right;A++){
                long long f=0;
                for(int c=0;c<cells;c++){
                    auto &row=d[c];
                    f+=1LL*data[A][k-start][c]*(max(0,v0-row[h][u])+max(0,v0-row[u][h]));
                }
                loss=max(loss,f);
            }
            mean[h][u]=max(0,v0-int(ceil(loss*(1.011/(step*divisions*repeats)/Flux::scale)+1.e-6)));
        }
    }
    for(int h=0;h<m;h++)for(int u=0;u<=h;u++){
        int r=states[h],s=states[u];
        table[r][s]=table[s][r]=max(table[r][s],mean[h][u]);
    }
    // A stronger incoming constraint implies every weaker one.
    for(int h=F;h>=0;h--)for(int u=F;u>=0;u--){
        if(h<F)table[h][u]=max(table[h][u],table[h+1][u]);
        if(u<F)table[h][u]=max(table[h][u],table[h][u+1]);
    }
}
// Apply the mass bounds in physical coordinates.
template<int n>void wide(int i,Pairs &table,const Pairs &base,int floor){
    constexpr int C=Parabola::central, W=Parabola::width;
    double L=double(i)/n,R=double(i+1)/n;
    static_assert(n%4==0 && step==Parabola::step && start==Parabola::first);
    double a=signal(L)-epsilon,b=signal(R)+epsilon;
    Price mean,initial;
    for(int h=0;h<m;h++)for(int u=0;u<m;u++){
        initial[h][u]=min({floor+3187500,base[states[h]][states[u]],base[states[u]][states[h]]});
        assert(0<=initial[h][u] && initial[h][u]<1004000000);
        mean[h][u]=initial[h][u]+1300000;
    }
    for(int k=start;k<19;k++)for(int part=0;part<divisions;part++){
        Parabola::Bounds row(L,R,k);
        Price d[C];
        for(int c=0;c<C;c++){
            if(!row.ratio[c])continue;
            double lo=.5-(c+1.)/(4*L),hi=.5-double(c)/(4*R);
            for(auto &v:d[c])v.fill(inf);
            for(int j=max(i/4,i/2-n*(c+1)/4-1);j<=min(i/2,(i+1)/2-n*c/4+1);j++){
                Box p{max(lo,double(j)/(i+1))-1.e-10,min(hi,(j+1.)/i)+1.e-10};
                if(p.l>p.h)continue;
                p.h=min(.5,p.h);
                auto offset=[](double x){return 1-2*sqrt(x*(1-x));};
                Box z{double(divisions*k+part)/(divisions*step)+a*offset(p.h)-epsilon,
                      double(divisions*k+part+1)/(divisions*step)+b*offset(p.l)+epsilon};
                charge<n>(d[c],i,j,L,R,p,z,floor);
            }
            assert(d[c][0][0]<inf);
        }
        for(int it=0;it<repeats;it++)
        for(int h=0;h<m;h++)for(int u=0;u<=h;u++){
            int v0=mean[h][u],v=v0-initial[h][u];
            assert(0<=v && v<=1300000);
            double loss=row.tail*v;
            for(int c=C;c<W;c++)if(row.ratio[c])
                loss+=2*row.ratio[c]*max(0.,v-unit*row.fee[c]+epsilon);
            for(int c=0;c<C;c++)if(row.ratio[c]){
                auto &p=d[c];
                int k0=max(0,int(unit*row.fee[c]-epsilon));
                loss+=row.ratio[c]*(max(0,min(v-k0,v0-p[h][u]))+max(0,min(v-k0,v0-p[u][h])));
            }
            assert(0<=loss && loss/step<1.e9);
            mean[h][u]=max(initial[h][u],v0-int(ceil(loss/(step*divisions*repeats)+1.e-5)));
        }
    }
    for(int h=0;h<m;h++)for(int u=0;u<=h;u++){
        int r=states[h],s=states[u];
        table[r][s]=table[s][r]=max(table[r][s],mean[h][u]);
    }
    for(int h=F;h>=0;h--)for(int u=F;u>=0;u--){
        if(h<F)table[h][u]=max(table[h][u],table[h+1][u]);
        if(u<F)table[h][u]=max(table[h][u],table[h][u+1]);
    }
}
}

// One length cell. For each ordered pair of incoming slopes retain
// the minimum child sum and reserve for each of three truncations.
template<int N> void propagate(int i){
    Pairs best[3];
    for(auto &a:best)for(auto &r:a)r.fill(inf);
    double L=double(i)/N,R=double(i+1)/N;
    int floor=inf;
    constexpr int threshold[3]={0,64,196};
    for(int j=i/4;j<=i/2;j++){
        int t=i-j;
        Box p{max(.25,double(j)/(i+1)-1e-10),min(.5,double(j+1)/i+1e-10)};
        Box q{1-p.h,1-p.l};
        auto &left=input<N>(j,p);
        auto &r=input<N>(t-1,q),&s=input<N>(t,q);
        floor=min(floor,left[F][F]+min(r[F][F],s[F][F]));
        for(int w=-20;w<20;w++){
            double a=w*.125,b=(w+1)*.125;
            auto fresh=[&](Box x){
                if(x.l<1./3)return F;
                double gain=(.5-x.l)/4;
                double c=(gain>0?R:L)*gain;
                return label(c+(b>0 ? b/(4*sqrt(L*x.l*(1-x.h))) : b/(4*sqrt(R*x.h))));
            };
            auto shift=[&](Box x){
                double y=a<0?-a*.5*sqrt((1-x.l)/(L*x.l)):-a*.5*sqrt((1-x.h)/(R*x.h));
                return a==0?0:int(ceil(y*G+1.e-8));
            };
            int l=fresh(p),k=fresh(q);
            int h1=shift(p),h2=shift(q);
            Row U,V;
            for(int h=0;h<D;h++){
                int u=h==F?F:clamp(h+h1,0,F);
                int z=h==F?F:clamp(h+h2,0,F);
                U[h]=left[l][u];
                V[h]=min(r[k][z],s[k][z]);
            }
            int amount=max(w,-w-1);
            amount*=amount;
            for(int x=0;x<3;x++){
                int fee=max(0,amount-threshold[x])*15625;
                for(int h=0;h<D;h++){
                    int y=U[h]+fee;
                    #pragma omp simd
                    for(int u=0;u<D;u++)best[x][h][u]=min(best[x][h][u],y+V[u]);
                }
            }
        }
    }
    for(int h=0;h<D;h++)for(int k=0;k<D;k++){
        int b=0;
        for(int x=0;x<3;x++){
            int base=x?caps[i/N][x-1]:0;
            int tail=floor+(400-threshold[x])*15625;
            b=max(b,base+min({tail,best[x][h][k],best[x][k][h]}));
        }
        assert(0<=b && b<500*unit);
        v[i][h][k]=b;
    }
    if(N==48 && i<30*N)Averaging::improve(i,v[i],best[2],floor);
    else Averaging::wide<N>(i,v[i],best[2],floor);
}
template<int n> void sweep(int first,int last,bool report,bool paired){
    for(int a=first;a<last;a++){
        // All child lengths are below the beginning of this unit.
        #pragma omp parallel for schedule(dynamic)
        for(int i=a*n;i<(a+1)*n;i++)propagate<n>(i);
        for(int i=a*n;i<(a+1)*n;i++){
            if(!report){
                printf("%d %d %d\n",n,i,v[i][F][F]);
                continue;
            }
            int high=0;
            for(auto &r:v[i])for(int item:r)high=max(high,item);
            printf("%d %d %d %d %d %d",n,i,v[i][F][F],high,v[i][2*G][2*G],v[i][0][F]);
            if(paired){
                // Add 0.95 times each slope clipped to [-0.8,0.8].
                // The free end gets the largest possible supplement.
                static_assert(G==20 && F==81 && unit==1000000);
                auto add=[](int h){return 47500*clamp(h-2*G,-16,16);};
                // For the lower bound charge the highest credit throughout
                // each upward rounding cell, including its left limit.
                auto credit=[](int h){return clamp(30500*(2*G+1-h),-205000,860000);};
                int bound=0,base=inf;
                for(int h=0;h<D;h++)for(int k=0;k<D;k++){
                    bound=max(bound,v[i][h][k]+add(h)+add(k));
                    base=min(base,v[i][h][k]-credit(h)-credit(k));
                }
                printf(" %d %d",bound,base);
            }
            putchar('\n');
        }
        fflush(stdout);
    }
}
int extend(bool report,bool paired=false){
    static_assert(192%N==0 && N%4==0);
    for(int i=12;i<96;i++){
        assert(scanf("%d%d",&caps[i][0],&caps[i][1])==2);
        assert(0<=caps[i][0] && caps[i][0]<=caps[i][1] && caps[i][1]<unit);
    }
    // Match every intersecting quarter-unit signal interval by squaring
    // four times the signal, so d^2 <= length^3 <= (d+1)^2.
    const auto price=Profile::prices();
    for(int i=12;i<24;i++){
        int lower=inf;
        for(int d=40;d<120;d++)
            if(d*d<=(i+1)*(i+1)*(i+1) && i*i*i<=(d+1)*(d+1))
                lower=min(lower,price[d-40]);
        assert(0<lower && lower<=unit);
        for(int &value:caps[i])value=max(value,lower);
    }
    for(int i=96;i<384;i++){caps[i][0]=106122;caps[i][1]=325000;}
    for(int j=3*192;j<12*192;j++){
        Table tab;
        for(int h=0;h<=lastSlope;h++)for(int k=0;k<=h;k++){
            int z;
            assert(scanf("%d",&z)==1 && 0<=z && z<500*unit);
            tab[h][k]=tab[k][h]=z;
        }
        int i=j/(192/N);
        if(j%(192/N)==0)direct[i]=tab;
        else for(int h=0;h<=lastSlope;h++)for(int k=0;k<=lastSlope;k++)
            direct[i][h][k]=min(direct[i][h][k],tab[h][k]);
        Row id[2];
        for(int h=0;h<D;h++){
            id[0][h]=label(double(j)/192,double(j+1)/192,h);
            id[1][h]=farther(id[0][h]);
        }
        for(int flags=0;flags<4;flags++){
            auto &a=flags?longWall[flags-1][i]:v[i];
            if(j%(192/N)==0)for(auto &r:a)r.fill(inf);
            for(int h=0;h<D;h++)for(int k=0;k<D;k++)
                a[h][k]=min(a[h][k],tab[id[flags&1][h]][id[flags>>1][k]]);
        }
    }
    Parabola::build();
    Flux::build(Averaging::data);
    sweep<N>(12,96,report,paired);
    // Replace groups of four fine cells in increasing order. The
    // input and output ranges are disjoint except at their boundary.
    constexpr int n=N/4;
    for(int i=24*n;i<96*n;i++){
        for(int h=0;h<D;h++)for(int k=0;k<D;k++){
            v[i][h][k]=min({v[i*4][h][k],v[i*4+1][h][k],
                            v[i*4+2][h][k],v[i*4+3][h][k]});
        }
    }
    sweep<n>(96,384,report,paired);
    return 0;
}
} // namespace Continuation
int main(int argc,char **argv){
    if(argc==2 && !strcmp(argv[1],"--extend"))return Continuation::extend(false);
    if(argc==2 && !strcmp(argv[1],"--frontier"))return Continuation::extend(true);
    if(argc==2 && !strcmp(argv[1],"--records"))return Continuation::extend(true,true);
    if(argc==2 && !strcmp(argv[1],"--parabola")){
        Parabola::build();
        Parabola::print();
        return 0;
    }
    if(argc==2 && !strcmp(argv[1],"--flux")){
        Flux::build(Continuation::Averaging::data);
        Flux::print(Continuation::Averaging::data);
        return 0;
    }
    if(argc==2 && !strcmp(argv[1],"--profile")){
        auto v=Profile::prices();
        for(int i=0;i<80;i++)printf("%d %d\n",40+i,v[i]);
        return 0;
    }
    bool trace=argc==2 && !strcmp(argv[1],"--pressure");
    assert(argc==1 || trace);
    expanded=!trace;
    if(trace){
        slopes.fill(2.);
        const double coarse[legacy]={-1.5,-1.,-.75,-.5,-.25,0.,.25,.5,.75,1.,1.5,2.};
        copy_n(coarse,legacy,slopes.begin());
    }
    constexpr int n=16,m=64,k=32,pan=8,first=24,last=192,div=12;
    History table(last*div);
    for(auto &v:table){
        int u;
        assert(scanf("%d",&u)==1 && u>=0 && u<500*unit);
        for(auto &row:v)row.fill(u);
    }
    for(int i=first;i<last;i++){
        Box A{signal(double(i)/n),signal(double(i+1)/n)};
        int bottom=start(A,k),stop=k*2;
        vector<vector<Region>> data(stop-bottom);
        vector<Matrix> cdf(data.size()),upper(data.size()+1);
        vector<vector<array<Ratios,2>>> ratio;
        if(A.l<2.6)ratio.resize(data.size());
        #pragma omp parallel for schedule(dynamic)
        for(int h=bottom;h<stop;h++){
            auto &row=data[h-bottom];
            row.reserve(m);
            Box t{double(h)/k,double(h+1)/k};
            for(int j=0;j<m;j++)row.emplace_back(fractions(j,m),A,t,pan,j,m);
            if(!ratio.empty()){
                auto &v=ratio[h-bottom];
                v.resize(m);
                for(int j=0;j<m;j++){
                    auto &r=row[j];
                    if(r.d>=r.g-1e-7 || h>k || h< -4*k)continue;
                    Box q{1-r.p.h,1-r.p.l};
                    for(int c=0;c<2;c++)v[j][c]=Ratios(c?q:r.p,A,t,r.z,7);
                }
            }
            cdf[h-bottom]=cumulative<false>(A.l,t.l);
            upper[h-bottom]=cumulative<true>(A.h,t.l);
        }
        upper.back()=cumulative<true>(A.h,2.);
        // No child lies in this group. Make the initial tail gain
        // explicit so that the fine cells can be priced in parallel.
        #pragma omp parallel for schedule(dynamic)
        for(int t=div*i;t<div*(i+1);t++){
            auto local=data;
            if(t%div)for(auto &r:local.front())
                r.g=max(0.,4*sq(signal(double(t-1)/(n*div)))*r.p.l*(1-r.p.l)-epsilon);
            table[t]=price(div*n,m,k,t,cdf,local,table,ratio,upper,trace && t==1368,!trace);
        }
        for(int t=div*i;t<div*(i+1);t++){
            if(trace){
                if(t==1368)return 0;
                continue;
            }
            printf("%d",t);
            for(int h=0;h<=lastSlope;h++)for(int l=0;l<=h;l++)
                printf(" %d",table[t][h][l]);
            printf(" %d %d\n",credits[t].direct,credits[t].selected);
        }
        fflush(stdout);
    }
}
