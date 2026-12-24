// Empirical bins for an affine density on [0,1]. Allow one-sided knot limits.
// g++ -O3 -std=c++17 -fopenmp affine.cpp -o affine && ./affine 10000 100 11
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <limits>
#include <random>
#include <vector>
using namespace std;
struct Knot { double x; int k; };
using Fit=vector<Knot>;
struct Trial {
    int n;
    double T;
    vector<double> x;
    double cost(Knot a,Knot b) const {
        double w=b.x-a.x, e=(b.k-a.k)/double(n)-w*(1+a.x+b.x)/2;
        return w*w*w/12+e*e/w;
    }
    // Concave improvement at a fixed left count. Search only when the
    // stationary point falls strictly inside this observation gap.
    Knot cut(Knot a,Knot b) const {
        double w=b.x-a.x, m=(b.k-a.k)/double(n), best=0;
        Knot ans=b;
        if(m==0) return b;
        double h=w*w/m;
        for(int i=a.k;i<=b.k;i++){
            double z=double(i-a.k)/(b.k-a.k);
            double lo=i==a.k?0:(x[i-1]-a.x)/w, hi=i==b.k?1:(x[i]-a.x)/w;
            // Positive gain requires t>z and t-z<h*t*(1-t).
            if(hi<=z || lo-z>=h/4 || hi<=lo) continue;
            lo=max(lo,z);
            auto deriv=[&](double t){
                if(t==0) return h-1;
                if(t==1) return -numeric_limits<double>::infinity();
                return h-(t-z)/(t*(1-t))*((1-z)/(1-t)+z/t);
            };
            double t;
            if(deriv(lo)<=0) t=lo;
            else if(deriv(hi)>=0) t=hi;
            else {
                for(int j=0;j<52;j++){
                    double u=(lo+hi)/2;
                    if(deriv(u)>0) lo=u; else hi=u;
                }
                t=(lo+hi)/2;
            }
            if(t<=z || t>=1) continue;
            double gain=(t-z)*(h-(t-z)/(t*(1-t)));
            if(gain>best){
                double pos=clamp(a.x+w*t,i==a.k?a.x:x[i-1],i==b.k?b.x:x[i]);
                if(pos>a.x && pos<b.x){best=gain;ans={pos,i};}
            }
        }
        return ans;
    }
    double length(Knot a,Knot b) const {
        return 1.5*T*(pow(.5+b.x,2./3)-pow(.5+a.x,2./3));
    }
    void split(Fit &k,Knot a,Knot b,double stop) const {
        if(length(a,b)>stop){
            Knot s=cut(a,b);
            if(s.x<b.x){ split(k,a,s,stop); split(k,s,b,stop); return; }
        }
        k.push_back(b);
    }
    Fit grow(const Fit& in,double stop) const {
        Fit k{in.front()};
        for(size_t i=1;i<in.size();i++) split(k,in[i-1],in[i],stop);
        return k;
    }
    // Refit each pair, allowing deletion. One forward pass.
    Fit sweep(const Fit& in) const {
        Fit k{in.front()};
        for(size_t i=1;i+1<in.size();i++){
            Knot a=k.back(),b=in[i+1],s=cut(a,b);
            if(s.x<b.x) k.push_back(s);
        }
        k.push_back(in.back());
        return k;
    }
    Fit grid(double r) const {
        int G=ceil(r*T);
        Fit g;
        vector<int> prev(G+1);
        vector<double> v(G+1,INFINITY);
        v[0]=0;
        for(int i=0;i<=G;i++){
            double u=double(i)/G;
            g.push_back({u,int(lower_bound(x.begin(),x.end(),u)-x.begin())});
            for(int j=0;j<i;j++){
                double y=v[j]+cost(g[j],g[i]);
                if(y<v[i]){v[i]=y;prev[i]=j;}
            }
        }
        Fit k;
        for(int i=G;i>0;i=prev[i]) k.push_back(g[i]);
        k.push_back(g[0]);
        reverse(k.begin(),k.end());
        return k;
    }
    void report(const Fit& k,const char* rule,int rep) const {
        if(getenv("GREEDY_DUMP") && rep==0)
            for(auto t:k) fprintf(stderr,"%s,%.17g,%d\n",rule,t.x,t.k);
        int count=0,one=0,small=0,longs=0;
        double width=0,tiny=0,bias=0,err=0,large=0;
        for(size_t i=1;i<k.size();i++){
            Knot a=k[i-1],b=k[i];
            int d=b.k-a.k;
            assert(b.x>a.x && d>=0);
            assert((b.k==0 || x[b.k-1]<=b.x) && (b.k==n || x[b.k]>=b.x));
            double w=b.x-a.x,l=length(a,b),c=cost(a,b);
            err+=c;bias+=w*w*w/12;
            count+=d>0;one+=d==1;
            if(l<.1){small+=d>0;width+=w;tiny+=c;}
            if(l>.5){longs+=d>0;large+=c;}
        }
        double scale=T*T/(.6*(pow(1.5,5./3)-pow(.5,5./3)));
        printf("%d,%d,%s,%d,%d,%d,%d,%.10g,%.10g,%.10g,%.10g,%.10g\n",
               n,rep,rule,count,one,small,longs,width,tiny*scale,large*scale,bias*scale,err*scale);
    }
    void run(int rep,int seed){
        T=cbrt(n);
        mt19937_64 rnd(seed+rep*1000003LL+n);
        uniform_real_distribution<double> U;
        x.resize(n);
        for(double& t:x)t=(sqrt(1+8*U(rnd))-1)/2;
        sort(x.begin(),x.end());
        Fit base{{0,0},{1,n}};
        report(grow(base,0),"split",rep);
        Fit s=grow(base,.5);
        report(s,"stop",rep);
        report(grow(sweep(s),.5),"stop_move",rep);
        Fit g=grid(8);
        report(g,"grid8",rep);
        report(grow(g,0),"grid8_split",rep);
        Fit p=grow(sweep(g),.5);
        report(p,"grid8_move",rep);
        report(grow(p,0),"grid8_move_split",rep);
        report(grid(32),"grid32",rep);
    }
};
#ifndef CHECK_CUTS
int main(int argc,char** argv){
    if(argc!=4) return 1;
    int n=atoi(argv[1]), reps=atoi(argv[2]), seed=atoi(argv[3]);
    printf("n,rep,rule,count,one,small,longs,width,tiny,large,bias,loss\n");
    #pragma omp parallel for
    for(int rep=0;rep<reps;rep++){
        Trial t; t.n=n; t.run(rep,seed);
    }
}
#endif
