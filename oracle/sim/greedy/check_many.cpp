// g++ -std=c++17 -O2 check_many.cpp -o /tmp/check_many && /tmp/check_many
#define CHECK_FAST
#include "fast_many.cpp"

void near(double x,double y,double tolerance=1e-10){
    assert(isfinite(x) && isfinite(y) && abs(x-y)<=tolerance*(1+abs(x)+abs(y)));
}

double exhaustive(const Fit& p,int n,double c){
    assert(p.size()>=2 && p.size()<=17);
    double best=INFINITY;
    for(int mask=0;mask<(1<<(p.size()-2));++mask){
        double cost=0;
        Knot a=p.front();
        for(size_t i=1;i<p.size();++i){
            if(i+1<p.size() && !(mask & (1<<(i-1))))continue;
            auto b=p[i];
            if(b.x==a.x){cost=INFINITY;break;}
            double w=b.x-a.x;
            double residual=(b.k-a.k)/(n*w)-1-c*((a.x+b.x)/2-.5);
            cost+=w*(residual*residual+c*c*w*w/12);
            a=b;
        }
        best=min(best,cost);
    }
    return best;
}

double brute_distance(const Fit& a,const Fit& b,int n){
    double total=0;
    for(size_t i=1;i<a.size();++i)for(size_t j=1;j<b.size();++j){
        double l=max(a[i-1].x,b[j-1].x),r=min(a[i].x,b[j].x);
        double h=(a[i].k-a[i-1].k)/((a[i].x-a[i-1].x)*n);
        double g=(b[j].k-b[j-1].k)/((b[j].x-b[j-1].x)*n);
        if(l<r)total+=(r-l)*(h-g)*(h-g);
    }
    return total;
}

void check_band(const vector<double>& x, double c, Knot a, Knot b, const Trial& t){
    auto u=band_cut(x,c,a,b);
    double d=sqrt(c);
    auto v=t.cut({d*a.x,a.k},{d*b.x,b.k});
    assert((u.x==b.x)==(v.x==d*b.x));
    if(u.x!=b.x){
        assert(u.k==v.k);
        near(u.x,v.x/d);
    }
}

int main(){
    mt19937_64 gen(843726);
    uniform_real_distribution<double> U;
    for(int rep=0;rep<500;++rep){
        int n=2+int(gen()%4000);
        vector<double> x(n);
        for(double& a:x)a=(sqrt(1+8*U(gen))-1)/2;
        sort(x.begin(),x.end());
        double c=rep%2?.01+1.99*U(gen):1;
        Trial t{n,cbrt(n),x};
        for(double &y:t.x)y*=sqrt(c);
        check_band(x,c,{0,0},{1,n},t);
        for(int r=1;r<=15;r++){
            auto p=regular(x,r);
            int i=int(gen()%r);
            check_band(x,c,p[i],p[i+1],t);
        }
        Fit small=regular(x,2+int(gen()%10));
        // The same observed location can have either cumulative count.
        int i=int(gen()%n);
        small.push_back({x[i],i}); small.push_back({x[i],i+1});
        sort(small.begin(),small.end(),[](Knot a,Knot b){return a.x==b.x?a.k<b.k:a.x<b.x;});
        near(exhaustive(small,n,c),loss(optimize(small,n,c),n,c));
        auto paths=grow_many(x,c,{1,2,3,5});
        auto old=grow_pair(x,c);
        near(distance2(old[0],paths.at(1),n),0);
        near(distance2(old[1],paths.at(3),n),0);
        near(loss(splice(old,n,c),n,c),loss(sparse(paths,{1,3},n,c),n,c));
        near(distance2(old[0],old[1],n),brute_distance(old[0],old[1],n));
        for(Menu ids:vector<Menu>{{1},{1,3},{1,2,3,5}}){
            auto all=pool(paths,ids);
            auto fit=optimize(all,n,c);
            auto graph=sparse(paths,ids,n,c,ids.size()==1);
            assert(loss(fit,n,c)<=loss(graph,n,c)+1e-12);
            for(int k:ids)assert(loss(graph,n,c)<=loss(paths.at(k),n,c)+1e-12);
            if(all.size()<=17)near(loss(fit,n,c),exhaustive(all,n,c));
        }
        double slope=estimate_slope(x);
        auto fast=truncated_pool(x,{1,3,5},slope);
        for(auto a:fast){
            assert((a.k==0 || x[a.k-1]<=a.x) && (a.k==n || x[a.k]>=a.x));
            if(a.x>0 && a.x<1)for(int j:{3,5})assert(abs(j*a.x-round(j*a.x))>1e-13);
        }
        auto fit=optimize(fast,n,slope);
        shuffle(x.begin(),x.end(),gen);
        near(distance2(fit,fit_odd(x,3),n),0);
    }
    assert(fit_odd({.1,.2,.3},2).size()==2);
    puts("500 paired samples passed, including 8000 midpoint-band comparisons.");
}
