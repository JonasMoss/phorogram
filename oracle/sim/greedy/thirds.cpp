// Two greedy starts and linear-time recombination of their finished paths.
// Compile and run as in ../../notes/greedy-thirds.md. The old cut solver
// works for a fitted positive slope b upon dilating the x axis by sqrt(b).
#define CHECK_CUTS
#include "affine.cpp"
#include <array>
#include <numeric>
#include <utility>

double loss(Knot a,Knot b,int n,double slope){
    assert(a.x<b.x && a.k<=b.k);
    double w=b.x-a.x;
    double d=(b.k-a.k)/double(n)-w*(1+slope*(a.x+b.x-1)/2);
    return w*w*w*slope*slope/12+d*d/w;
}

double loss(const Fit& p,int n,double slope){
    double v=0;
    for(size_t i=1;i<p.size();++i)v+=loss(p[i-1],p[i],n,slope);
    return v;
}

array<Fit,2> grow_pair(const vector<double>& x,double slope){
    Trial t;
    t.n=int(x.size()); t.T=cbrt(t.n);
    t.x=x;
    const double factor=sqrt(slope);
    for(double &a:t.x)a*=factor;
    array<Fit,2> paths;
    for(int i=0;i<2;++i){
        Fit roots{{0,0}};
        if(i)for(int j=1;j<=2;++j){
            double a=j/3.;
            roots.push_back({a*factor,int(lower_bound(x.begin(),x.end(),a)-x.begin())});
        }
        roots.push_back({factor,t.n});
        paths[i]=t.grow(roots,0);
        for(auto &a:paths[i]){
            // Restore exact observation coordinates after changing units.
            if(a.k<t.n && a.x==t.x[a.k])a.x=x[a.k];
            else if(a.k>0 && a.x==t.x[a.k-1])a.x=x[a.k-1];
            else a.x/=factor;
        }
    }
    return paths;
}

// For each old knot include cross-edges to the first later and from the
// last earlier knot of the other path beyond each of these distances.
constexpr array<double,4> offsets{0.,.125,.25,.5};
struct Vertex { int p=0, i=0; };

Fit splice(const array<Fit,2>& paths,int n,double slope){
    struct State {
        double value=INFINITY;
        Vertex prev{};
        vector<Vertex> out;
    };
    const double T=cbrt(n);
    array<vector<State>,2> dp;
    for(int p:{0,1}){
        dp[p].resize(paths[p].size());
        dp[p][0].value=0;
        for(int i=1;i<int(paths[p].size());++i)
            dp[p][i-1].out.push_back({p,i});
    }
    for(int p:{0,1})for(double offset:offsets){
        const auto &a=paths[p], &b=paths[1-p];
        int l=0,r=0;
        for(int i=0;i<int(a.size());++i){
            while(l<int(b.size()) && b[l].x<a[i].x-offset/T)++l;
            while(r<int(b.size()) && b[r].x<=a[i].x+offset/T)++r;
            if(l>0)dp[1-p][l-1].out.push_back({p,i});
            if(r<int(b.size()))dp[p][i].out.push_back({1-p,r});
        }
    }
    int i[2]={};
    auto next=[&](int p){return i[p]<int(paths[p].size())?paths[p][i[p]].x:INFINITY;};
    while(next(0)<=1 || next(1)<=1){
        int p=next(0)<=next(1)?0:1;
        Vertex u{p,i[p]++};
        State& current=dp[p][u.i];
        const Knot a=paths[p][u.i];
        for(auto v:current.out){
            State& dest=dp[v.p][v.i];
            double value=current.value+loss(a,paths[v.p][v.i],n,slope);
            if(value<dest.value){dest.value=value;dest.prev=u;}
        }
    }
    int p=dp[0].back().value<=dp[1].back().value?0:1;
    Fit result;
    for(Vertex v{p,int(paths[p].size())-1};;v=dp[v.p][v.i].prev){
        result.push_back(paths[v.p][v.i]);
        if(!v.i)break;
    }
    reverse(result.begin(),result.end());
    return result;
}

#ifndef CHECK_THIRDS
int main(int argc,char** argv){
    if(argc!=4)return 1;
    int n=atoi(argv[1]),reps=atoi(argv[2]),seed=atoi(argv[3]);
    if(n<2 || reps<1)return 1;
    puts("n,rep,target,one,three,splice,bins_one,bins_three,bins_splice");
    #pragma omp parallel for schedule(dynamic)
    for(int rep=0;rep<reps;++rep){
        mt19937_64 gen(seed+1000003LL*rep+1000000007LL*n);
        uniform_real_distribution<double> U;
        vector<double> x(n);
        for(auto &a:x)a=(sqrt(1+8*U(gen))-1)/2;
        sort(x.begin(),x.end());
        double b=clamp(12*(accumulate(x.begin(),x.end(),0.)/n-.5),.25,1.75);
        const double scale=cbrt(n)*cbrt(n)/(.6*(pow(1.5,5./3)-pow(.5,5./3)));
        for(int fit:{0,1}){
            double target=fit?b:1.;
            auto paths=grow_pair(x,target);
            auto h=splice(paths,n,target);
            assert(loss(h,n,target)<=min(loss(paths[0],n,target),loss(paths[1],n,target))+1e-12);
            printf("%d,%d,%s,%.14g,%.14g,%.14g,%zu,%zu,%zu\n",
                n,rep,fit?"estimated":"known",scale*loss(paths[0],n,1),
                scale*loss(paths[1],n,1),scale*loss(h,n,1),
                paths[0].size()-1,paths[1].size()-1,h.size()-1);
        }
    }
}
#endif
