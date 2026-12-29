// Directed conditional prices by signed winning location. See cart-walls.md.
#include "height_kernel.h"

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
