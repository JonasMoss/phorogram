// Multi-start linear-density histograms. See ../../notes/greedy-many.md.
#define CHECK_THIRDS
#include "thirds.cpp"
#include <map>
#include <string>

using Paths=map<int,Fit>;
using Menu=vector<int>;

// Use the original optimizer at slope one on the dilated support.
// Only restore the coordinates after all splits have been selected.
Paths grow_many(const vector<double>& x,double slope,const Menu& starts){
    Trial t;
    t.n=int(x.size()); t.T=cbrt(t.n);
    t.x=x;
    const double factor=sqrt(slope);
    for(double &a:t.x)a*=factor;
    Paths result;
    for(int j:starts){
        Fit roots{{0,0}};
        for(int k=1;k<j;++k){
            double a=double(k)/j;
            roots.push_back({a*factor,int(lower_bound(x.begin(),x.end(),a)-x.begin())});
        }
        roots.push_back({factor,t.n});
        auto fit=t.grow(roots,0);
        for(auto &a:fit){
            if(a.k<t.n && a.x==t.x[a.k])a.x=x[a.k];
            else if(a.k>0 && a.x==t.x[a.k-1])a.x=x[a.k-1];
            else a.x/=factor;
        }
        result.emplace(j,move(fit));
    }
    return result;
}

double distance2(const Fit& p,const Fit& q,int n){
    size_t i=1,j=1;
    double s=0;
    while(i<p.size() && j<q.size()){
        const double w=min(p[i].x,q[j].x)-max(p[i-1].x,q[j-1].x);
        const double d=((p[i].k-p[i-1].k)/(p[i].x-p[i-1].x)
                       -(q[j].k-q[j-1].k)/(q[j].x-q[j-1].x))/n;
        s+=w*d*d;
        if(p[i].x<q[j].x)++i;
        else if(p[i].x>q[j].x)++j;
        else {++i;++j;}
    }
    return s;
}

Fit sparse(const Paths& paths,const Menu& starts,int n,double slope,bool self=false){
    struct Node { Knot a; int p; vector<int> out; double cost=INFINITY; int prev=-1; };
    vector<Node> g;
    for(int p:starts)
        for(auto a:paths.at(p))g.push_back({a,p,{}});
    sort(g.begin(),g.end(),[](const Node& u,const Node& v){return u.a.x<v.a.x;});
    map<int,vector<int>> chains;
    for(int i=0;i<int(g.size());++i){
        auto& ids=chains[g[i].p];
        if(ids.empty())g[i].cost=0;
        else g[ids.back()].out.push_back(i);
        ids.push_back(i);
    }
    const double T=cbrt(n);
    for(int p:starts)for(int q:starts)if(self || p!=q){
        const auto& other=chains.at(q);
        for(double z:offsets){
            int lo=0,hi=0;
            for(int i:chains.at(p)){
                const auto x=g[i].a.x;
                while(lo<int(other.size()) && g[other[lo]].a.x<x-z/T)++lo;
                while(hi<int(other.size()) && g[other[hi]].a.x<=x+z/T)++hi;
                if(lo>0)g[other[lo-1]].out.push_back(i);
                if(hi<int(other.size()))g[i].out.push_back(other[hi]);
            }
        }
    }
    int end=-1;
    for(int i=0;i<int(g.size());++i){
        if(g[i].a.x==1 && (end<0 || g[i].cost<g[end].cost))end=i;
        for(int j:g[i].out){
            double d=g[i].cost+loss(g[i].a,g[j].a,n,slope);
            if(d<g[j].cost){g[j].cost=d;g[j].prev=i;}
        }
    }
    Fit fit;
    for(int i=end;i!=-1;i=g[i].prev)fit.push_back(g[i].a);
    reverse(fit.begin(),fit.end());
    return fit;
}

Fit pool(const Paths& paths,const Menu& starts,bool remove_forced=false){
    Fit all;
    for(int p:starts){
        for(auto a:paths.at(p)){
            // Interior forced points were divided back after dilation.
            const double u=p*a.x;
            if(remove_forced && a.x>0 && a.x<1 && abs(u-round(u))<1e-13)continue;
            all.push_back(a);
        }
    }
    sort(all.begin(),all.end(),[](Knot a,Knot b){
        return a.x==b.x?a.k<b.k:a.x<b.x;
    });
    all.erase(unique(all.begin(),all.end(),[](Knot a,Knot b){
        return a.x==b.x && a.k==b.k;
    }),all.end());
    return all;
}

// Exact shortest path. Every earlier predecessor has at least this
// much approximation loss and previous costs are nonnegative.
Fit optimize(const Fit& points,int n,double slope){
    int m=int(points.size());
    vector<double> best(m,INFINITY);
    vector<int> pred(m,-1);
    best[0]=0;
    for(int j=1;j<m;++j){
        for(int i=j-1;i>=0;--i){
            double w=points[j].x-points[i].x;
            if(w==0)continue;
            if(w*w*w*slope*slope/12>best[j])break;
            if(best[i]>=best[j])continue;
            double d=best[i]+loss(points[i],points[j],n,slope);
            if(d<best[j]){best[j]=d;pred[j]=i;}
        }
    }
    Fit fit;
    for(int i=m-1;i!=-1;i=pred[i])fit.push_back(points[i]);
    reverse(fit.begin(),fit.end());
    return fit;
}

Fit regular(const vector<double>& x,int m){
    Fit p;
    for(int i=0;i<=m;++i){
        double a=double(i)/m;
        p.push_back({a,i==m?int(x.size()):int(lower_bound(x.begin(),x.end(),a)-x.begin())});
    }
    return p;
}

#ifndef CHECK_MANY
int main(int argc,char** argv){
    if(argc!=4)return 1;
    int n=atoi(argv[1]), reps=atoi(argv[2]), seed=atoi(argv[3]);
    if(n<2 || reps<1)return 1;
    puts("n,rep,method,ise,pilot,bins,points,dist_one,dist_three");
    #pragma omp parallel for schedule(dynamic)
    for(int rep=0;rep<reps;++rep){
        mt19937_64 gen(seed+rep*1000003LL+n*1000000007LL);
        vector<double> x(n);
        uniform_real_distribution<double> U;
        for(double &a:x)a=(sqrt(1+8*U(gen))-1)/2;
        sort(x.begin(),x.end());
        double slope=clamp(12*(accumulate(x.begin(),x.end(),0.)/n-.5),.25,1.75);
        auto paths=grow_many(x,slope,{1,2,3,4,5,6,7,8,9,11,13,15});
        double scale=cbrt(n)*cbrt(n)/(.6*(pow(1.5,5./3)-pow(.5,5./3)));
        auto record=[&](const string& method,const Fit& p,int m){
            printf("%d,%d,%s,%.14g,%.14g,%zu,%d,%.14g,%.14g\n",n,rep,method.c_str(),
                scale*loss(p,n,1),scale*loss(p,n,slope),p.size()-1,m,
                scale*distance2(p,paths.at(1),n),scale*distance2(p,paths.at(3),n));
        };
        for(auto& [j,p]:paths)record("start"+to_string(j),p,int(p.size()));
        for(auto [name,ids]:vector<pair<string,Menu>>{
                {"one",{1}},{"dy2",{1,2}},{"dy4",{1,2,4,8}},
                {"odd2",{1,3}},{"odd3",{1,3,5}},{"odd4",{1,3,5,7}},
                {"odd8",{1,3,5,7,9,11,13,15}}}){
            auto all=pool(paths,ids);
            int m=int(all.size());
            auto s=sparse(paths,ids,n,slope,ids.size()==1);
            auto f=optimize(all,n,slope);
            assert(loss(f,n,slope)<=loss(s,n,slope)+1e-12);
            for(int j:ids)assert(loss(s,n,slope)<=loss(paths.at(j),n,slope)+1e-12);
            record(name+"_switch",s,m);
            record(name+"_full",f,m);
            if(name=="one"||name=="odd4"||name=="odd8"||name=="dy4")
                record(name+"_grid",optimize(regular(x,m-1),n,slope),m);
            if(name=="odd8"){
                auto a=pool(paths,ids,true);
                record(name+"_freeonly",optimize(a,n,slope),int(a.size()));
            }
        }
    }
}
#endif
