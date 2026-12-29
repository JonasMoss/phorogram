// CART prices averaged over signed locations. See cart-walls.md.
#include "height_kernel.h"
#include "height_profile.h"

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
using Pair=array<int,NS+1>;
using Table=array<Pair,NS+1>;
using History=vector<Table>;
using Wide=__int128_t;
using Count=long long;
struct Atom{ Count mass; int price; };

// For lengths above four require the parabolic endpoint constraint
// in cart-walls.md. In pressure mode retain the original slopes and tail prices.
bool expanded=true;
int bucket(double H){
    return lower_bound(slopes.begin(),slopes.end(),H+epsilon)-slopes.begin();
}
double ceiling(Box p,Box z,Box A){
    double r=1/p.l-1.75;
    double t=.5*r*(r>=0?A.h*Side::pow15(p.h):A.l*Side::pow15(p.l));
    // Also enclose the exact ratio Y(u)/u on eight subintervals.
    double old=t+max(.25*z.h,.25*z.h/sqrt(1-p.h));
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
struct Children {
    Partial reach;
    Pair a,b;
    int lo,hi,i;
    int first,second;
    const History &tab;
    Children(int i,const Region &r,Box A,const History &tab,bool partial_line):
         reach(r.p,r.z,A,partial_line),lo(int(i*r.p.l)),hi(min(i/2,int((i+1)*r.p.h))),i(i),tab(tab){
        Box q{1-r.p.h,1-r.p.l};
        first=cut(r.p,r.z,A);
        second=cut(q,r.z,A);
        for(int h=0;h<=NS;h++){
            a[h]=remote(r.p,r.z,h,A);
            b[h]=remote(q,r.z,h,A);
        }
    }
    int value(int h,int k)const{
        int x=a[h],y=b[k];
        int ans=1000000000;
        for(int j=lo;j<=hi;j++){
            int t=i-j;
            int left=reach.first<NS?reach.value(tab[j],x):tab[j][first][x];
            int z=left+min(tab[t-1][second][y],tab[t][second][y]);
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
    Wide den[NS+1][NS+1]{};
    int band=-1;
    Table center{};
    Wide lower[NS+1][NS+1]{};
    for(auto &row:data){
        band++;
        int step=2*steps-int(data.size())+band;
        for(int j=0;j<m;j++)row[j].refine(A,Box{double(step)/steps,double(step+1)/steps},j,m);
        vector<Children> kids;
        for(auto &r:row)kids.emplace_back(i,r,A,tab,partial_line);
        for(int h=0;h<=NS;h++)for(int k=0;k<=h;k++){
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
                auto apply=[&](int l,int t){
                    double lo=r.a.low[l]*r.b.low[t]*r.lo;
                    double hi=r.a.miss[l]*r.b.miss[t]*r.hi;
                    assert(lo>=0 && hi>=0 && lo<1e7 && hi<1e7);
                    Count F=Count(lo*(scale-1)),M=1+Count(hi*(scale+1));
                    add+=F;
                    int gain=int(r.g*unit);
                    int boost=F>M?int(Wide(gain-d)*(F-M)/F):0;
                    Count mass=max(F,M);
                    if(!ratio.empty()){
                        auto &rr=ratio[band][j];
                        double bad=rr[0].a[l]*rr[1].a[t];
                        int Q=min(unit,max(10000,1+int(bad*unit)));
                        int delta=Wide(gain-d)*(unit-Q)/unit;
                        if(delta>boost){
                            boost=delta;
                            mass=max(F,Count((Wide(M)*unit+Q-1)/Q));
                        }
                    }
                    int money=d+boost+kids[j].value(l,t);
                    if(h==NS && k<NS){
                        for(int a=0;a<CRED;a++)if(money<fee.lambda[a])
                            fee.loss[k][a]+=Wide(fee.lambda[a]-money)*mass;
                    }else if(k==NS){
                        if(trace && (j==36 || j==37))
                            pressure_row(j,step,cap,kids[j],r,F,mass,money);
                        direct.add(j,money,F,mass);
                        fresh.add(j,max(money,d+boost+selected(kids[j],r)),F,mass);
                    }
                    if(money<v){
                        opt[cnt]={mass,money};
                        wt[cnt]=F;
                        total+=Wide(mass)*(v-money);
                        entries[cnt++]={mass,money};
                    }
                };
                apply(h,k);
                if(h!=k)apply(k,h);
            }
            assert(0<=cdf[band][h][k] && cdf[band][h][k]<100);
            Count alt=Count(cdf[band][h][k]*(h==k?2.:4.)*2.50662827*steps*m*scale);
            Wide D=den[h][k]=max(den[h][k],Wide(alt));
            int old=v;
            if(cnt)v=advance(v,D,entries,cnt);
            den[h][k]+=add;
            auto up=[&](int b)->Wide{
                assert(0<=upper[b][h][k] && upper[b][h][k]<100);
                return 1+Count(upper[b][h][k]*(h==k?2.:4.)*2.50662829*steps*m*scale);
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
            if(k==NS){
                direct.finish(cap,cdf[band][h][k],upper[band][h][k]);
                fresh.finish(cap,cdf[band][h][k],upper[band][h][k]);
            }
        }
    }
    for(int h=NS;h>=0;h--)for(int k=h;k>=0;k--){
        int v=max(out[h][k],tab[i][h][k]);
        if(h<NS)v=max(v,out[h+1][k]);
        if(k<h)v=max(v,out[h][k+1]);
        // In (29) each component must be certified on the search.
        // Require the one-step trial to win over the external seed.
        assert(v>tab[i][h][k]);
        out[h][k]=out[k][h]=v;
        assert(0<=v && v<=int(cube(double(i+1)/n)*unit/12)+1);
    }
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
        auto &left=v[j];
        auto &r=v[t-1],&s=v[t];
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
}
template<int n> void sweep(int first,int last){
    for(int a=first;a<last;a++){
        // All child lengths are below the beginning of this unit.
        #pragma omp parallel for schedule(dynamic)
        for(int i=a*n;i<(a+1)*n;i++)propagate<n>(i);
        for(int i=a*n;i<(a+1)*n;i++)printf("%d %d %d\n",n,i,v[i][F][F]);
        fflush(stdout);
    }
}
int extend(){
    static_assert(192%N==0 && N%4==0);
    for(int i=12;i<96;i++){
        assert(scanf("%d%d",&caps[i][0],&caps[i][1])==2);
        assert(0<=caps[i][0] && caps[i][0]<=caps[i][1] && caps[i][1]<unit);
    }
    for(int i=96;i<384;i++){caps[i][0]=106122;caps[i][1]=325000;}
    for(int j=3*192;j<12*192;j++){
        Table tab;
        for(int h=0;h<=NS;h++)for(int k=0;k<=h;k++){
            int z;
            assert(scanf("%d",&z)==1 && 0<=z && z<500*unit);
            tab[h][k]=tab[k][h]=z;
        }
        int i=j/(192/N);
        auto &a=v[i];
        if(j%(192/N)==0)for(auto &r:a)r.fill(inf);
        Row id;
        for(int h=0;h<D;h++)id[h]=label(double(j)/192,double(j+1)/192,h);
        for(int h=0;h<D;h++)for(int k=0;k<D;k++)
            a[h][k]=min(a[h][k],tab[id[h]][id[k]]);
    }
    sweep<N>(12,96);
    // Replace groups of four fine cells in increasing order. The
    // input and output ranges are disjoint except at their boundary.
    constexpr int n=N/4;
    for(int i=24*n;i<96*n;i++){
        for(int h=0;h<D;h++)for(int k=0;k<D;k++){
            v[i][h][k]=min({v[i*4][h][k],v[i*4+1][h][k],
                            v[i*4+2][h][k],v[i*4+3][h][k]});
        }
    }
    sweep<n>(96,384);
    return 0;
}
} // namespace Continuation
int main(int argc,char **argv){
    if(argc==2 && !strcmp(argv[1],"--extend"))return Continuation::extend();
    if(argc==2 && !strcmp(argv[1],"--profile")){
        auto v=Profile::prices();
        for(int i=0;i<80;i++)printf("%d %d\n",40+i,v[i]);
        return 0;
    }
    bool trace=argc==2 && !strcmp(argv[1],"--pressure");
    assert(argc==1 || trace);
    expanded=!trace;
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
        for(int t=div*i;t<div*(i+1);t++){
            table[t]=price(div*n,m,k,t,cdf,data,table,ratio,upper,trace && t==1368,!trace);
            if(trace){
                if(t==1368)return 0;
                continue;
            }
            printf("%d",t);
            for(int h=0;h<=NS;h++)for(int l=0;l<=h;l++)
                printf(" %d",table[t][h][l]);
            printf(" %d %d\n",credits[t].direct,credits[t].selected);
        }
        fflush(stdout);
    }
}
