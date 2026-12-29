// CART prices averaged over signed locations. See cart-walls.md.
#include "height_kernel.h"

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
Matrix cumulative(double A,double t){
    constexpr int pan=8;
    double m=A+t;
    auto roof=[&](double u){
        double h=sqrt(u*(4-u))*.5;
        return m*h-A*h*h;
    };
    double d=2./pan,s=sqrt(d);
    double bend=.5*A-.25*m/(m>0?1:.649);
    double delta=-(max(bend,0.)*sq(d)*.125+epsilon);
    constexpr int limit=512;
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
                double wt=width*wts[j%22]*(1-1e-10);
                if(step==0)
                    wt*=norm*max(0.,falloff(.5*y*y)-1e-10);
                auto &v=g.val[r];
                if(!step){
                    for(int h=0;h<NS;h++)v[h]=wt*max(0.,slopes[h]-y-1e-10);
                    v[NS]=wt;
                    continue;
                }
                v.fill(0);
                for(int b=0;b<old.n;b++){
                    double x=old.x[b];
                    if(abs(y-x)>8*s)continue;
                    double tr=max(0.,falloff(.5*sq(y-x)/d)-1e-10)
                                *max(0.,1-falloff(2*(R-y)*(L-x)/d)-1e-8);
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
        ans[h][k]=ans[k][h]=max(0.,ans[h][k]*2/norm*(1-1e-9)-1e-7);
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

int bucket(double H){
    return lower_bound(slopes.begin(),slopes.end(),H+epsilon)-slopes.begin();
}
int cut(Box p,Box z,Box A){
    if(p.l<1./3)return NS;
    double r=1/p.l-1.75;
    double t=.5*r*(r>=0?A.h*Side::pow15(p.h):A.l*Side::pow15(p.l));
    return bucket(t+max(.25*z.h,.25*z.h/sqrt(1-p.h)));
}
int remote(Box p,Box z,int h){
    if(h==NS)return NS;
    return bucket(slopes[h]*sqrt(slopes[h]>=0?p.h:p.l)-
                  .5*z.l*sqrt(z.l>=0?1-p.h:1-p.l));
}
struct Children {
    Pair a,b;
    int lo,hi,i;
    int first,second;
    const History &tab;
    Children(int i,const Region &r,Box A,const History &tab):
         lo(int(i*r.p.l)),hi(min(i/2,int((i+1)*r.p.h))),i(i),tab(tab){
        Box q{1-r.p.h,1-r.p.l};
        first=cut(r.p,r.z,A);
        second=cut(q,r.z,A);
        for(int h=0;h<=NS;h++){
            a[h]=remote(r.p,r.z,h);
            b[h]=remote(q,r.z,h);
        }
    }
    int value(int h,int k)const{
        int x=a[h],y=b[k];
        int ans=1000000000;
        for(int j=lo;j<=hi;j++){
            int t=i-j;
            int z=tab[j][first][x]+min(tab[t-1][second][y],tab[t][second][y]);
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
Table price(int n,int m,int steps,int i,const vector<Matrix>&cdf,const vector<vector<Region>>&data,const History &tab){
    Box A{signal(double(i)/n),signal(double(i+1)/n)};
    int top=1000000000;
    for(const auto &r:data.front()){
        for(int j=int(i*r.p.l);j<=min(i/2,int((i+1)*r.p.h));j++)
            top=min(top,int(min(2.,r.g)*unit)+tab[j][NS][NS]+
                           min(tab[i-j][NS][NS],tab[i-j-1][NS][NS]));
    }
    Table out{};
    for(auto &a:out)a.fill(top);
    Wide den[NS+1][NS+1]{};
    int band=-1;
    for(auto &row:data){
        band++;
        vector<Children> kids;
        for(auto &r:row)kids.emplace_back(i,r,A,tab);
        for(int h=0;h<=NS;h++)for(int k=0;k<=h;k++){
            Wide add=0;
            Atom entries[1024];
            int cnt=0;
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
                    int money=d+boost+kids[j].value(l,t);
                    if(money<v)entries[cnt++]={max(F,M),money};
                };
                apply(h,k);
                if(h!=k)apply(k,h);
            }
            assert(0<=cdf[band][h][k] && cdf[band][h][k]<100);
            Count alt=Count(cdf[band][h][k]*(h==k?2.:4.)*2.50662827*steps*m*scale);
            if(cnt)v=advance(v,max(den[h][k],Wide(alt)),entries,cnt);
            den[h][k]+=add;
        }
    }
    for(int h=NS;h>=0;h--)for(int k=h;k>=0;k--){
        int v=max(out[h][k],tab[i][h][k]);
        if(h<NS)v=max(v,out[h+1][k]);
        if(k<h)v=max(v,out[h][k+1]);
        out[h][k]=out[k][h]=v;
        assert(0<=v && v<=int(cube(double(i+1)/n)*unit/12)+1);
    }
    return out;
}
int main(){
    // Fine length cells share one enclosure of all the arm masses.
    constexpr int n=16,m=64,k=32,pan=8,first=24,last=192,div=4;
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
        vector<Matrix> cdf(data.size());
        #pragma omp parallel for schedule(dynamic)
        for(int h=bottom;h<stop;h++){
            auto &row=data[h-bottom];
            row.reserve(m);
            for(int j=0;j<m;j++)
                row.emplace_back(fractions(j,m),A,Box{double(h)/k,double(h+1)/k},pan,j,m);
            cdf[h-bottom]=cumulative(A.l,double(h)/k);
        }
        for(int t=div*i;t<div*(i+1);t++){
            table[t]=price(div*n,m,k,t,cdf,data,table);
            printf("%d",t);
            for(int j=0;j<=NS;j++)printf(" %d",table[t][j][j]);
            puts("");
        }
        fflush(stdout);
    }
}
