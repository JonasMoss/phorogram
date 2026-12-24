#define CHECK_THIRDS
#include "thirds.cpp"

// Quadratic independent check. For every pair, exclude edges where an
// intervening vertex on the appropriate path would have priority.
double reference(const array<Fit,2>& paths,int n,double b){
    vector<Vertex> order;
    array<vector<double>,2> dist;
    auto point=[&](Vertex v){return paths[v.p][v.i];};
    for(int p:{0,1}){
        dist[p].assign(paths[p].size(),INFINITY);
        dist[p][0]=0;
        for(int i=0;i<int(paths[p].size());i++)order.push_back({p,i});
    }
    sort(order.begin(),order.end(),[&](Vertex u,Vertex v){return point(u).x<point(v).x;});
    for(auto v:order)for(auto u:order){
        auto l=point(u), r=point(v);
        if(l.x>=r.x)continue;
        bool allowed=(u.p==v.p && u.i+1==v.i);
        if(u.p!=v.p)for(double offset:offsets){
            double after=l.x+offset/cbrt(n), before=r.x-offset/cbrt(n);
            bool outgoing=r.x>after && paths[v.p][v.i-1].x<=after;
            bool incoming=l.x<before && paths[u.p][u.i+1].x>=before;
            allowed|=outgoing || incoming;
        }
        if(!allowed)continue;
        // Simpson's rule on the squared line is exact.
        auto err=[&](double z){
            double e=(r.k-l.k)/(n*(r.x-l.x))-1-b*(z-.5);
            return e*e;
        };
        double value=dist[u.p][u.i]+(r.x-l.x)*(err(l.x)+4*err((l.x+r.x)/2)+err(r.x))/6;
        dist[v.p][v.i]=min(dist[v.p][v.i],value);
    }
    return min(dist[0].back(),dist[1].back());
}

int main(){
    mt19937_64 gen(8513);
    uniform_real_distribution<double> U;
    for(int rep=0;rep<1500;++rep){
        int n=2+gen()%150;
        vector<double> x(n);
        for(double& a:x)a=(sqrt(1+8*U(gen))-1)/2;
        sort(x.begin(),x.end());
        const double b=rep%2?1:.25+1.5*U(gen);
        auto p=grow_pair(x,b);
        auto q=splice(p,n,b);
        for(auto fit:{p[0],p[1],q}){
            assert(fit.front().x==0 && fit.front().k==0);
            assert(fit.back().x==1 && fit.back().k==n);
            for(auto t:fit){
                assert(t.k==0 || x[t.k-1]<=t.x);
                assert(t.k==n || x[t.k]>=t.x);
            }
            assert(loss(q,n,b)<=loss(fit,n,b)+1e-12);
        }
        assert(abs(reference(p,n,b)-loss(q,n,b))<1e-12);
        for(int j:{1,3}){
            Fit base{{0,0}};
            for(int i=1;i<j;++i){
                double a=double(i)/j;
                base.push_back({a,int(lower_bound(x.begin(),x.end(),a)-x.begin())});
            }
            base.push_back({1,n});
            assert(loss(p[j==3],n,b)<=loss(base,n,b)+1e-12);
        }
    }
    puts("1500 comparisons against an all-pairs search passed");
}
