#pragma once
// Reverse hazards for the location of a continuous signed CART cut.
// See cart-walls.md, "A bound on each interval of winning locations".
#include "height_kernel.h"

namespace Flux {
constexpr int n=24, first=10,last=42, step=16, start=-56,stop=32;
constexpr double d=1./n, tail=9., scale=1.e8;
using Row=array<int,n>;
struct Grid {
    int size;
    double y[1024],gap[1024],gain[1024],wt[1024],upper[1024],lower[1024];
    void setup(double roof,double rise,double slope) {
        double sd=sqrt(d);
        // Each incident kernel on a Bernstein ellipse of parameter 3.5.
        double b=.9*(rise/sd+.001),w=9.6/(b+sqrt(b*b+4*.4*4.8));
        int panels=ceil((roof+tail)/(sd*w));
        double dy=(roof+tail)/panels;
        size=22*panels;
        assert(size>0 && size<=1024 && roof>-4 && roof<7);
        assert(.4*sq(dy/sd)+b*dy/sd<4.801 && rise<.55);
        for(int i=0;i<size;i++){
            y[i]=dy*(i/22+pts[i%22])-tail;
            gap[i]=roof-y[i];
            assert(gap[i]>0);
            gain[i]=(1+1.e-8)/falloff(slope*gap[i]);
            wt[i]=dy*wts[i%22];
        }
    }
};
Row calculate(int A,int k) {
    double t=double(k)/step;
    assert(first<=A && A<=last && start<=k && k<stop);
    const double K=(A-t)/4;
    double roof[n+1],h[n+1],sd=sqrt(d);
    for(int i=0;i<=n;i++){
        h[i]=sqrt(1-.25*sq(i*d));
        roof[i]=(A+t)*h[i]-A*sq(h[i]);
    }
    // The lower polygon is a translation of the upper one. Both
    // transitions use the same gaps. Only the initial density changes.
    vector<Grid> grids(n+3);
    auto id=[](int s){return s<=n?s:n+1+(s%2);};
    double denom=0;
    Row result{};
    for(int s=0;s<=2*n;s++){
        int u=abs(n-s);
        auto &g=grids[id(s)];
        double rise=max(abs(roof[u]-roof[max(u-1,0)]),
                        abs(roof[u]-roof[min(u+1,n)]));
        g.setup(roof[u],rise,K*d/2);
        if(!s){
            for(int i=0;i<g.size;i++){
                g.upper[i]=(falloff(.5*sq(g.y[i]))+1.e-10)*norm*g.wt[i]*(1+1.e-10);
                g.lower[i]=max(0.,falloff(.5*sq(g.y[i]-K*d*d/8))-1.e-10)*norm*g.wt[i]*(1-1.e-10);
            }
            continue;
        }
        auto &b=grids[id(s-1)];
        double flux=0;
        for(int j=0;j<g.size;j++){
            double y=g.y[j],a=g.gap[j],high=0,low=0,edge=0;
            if(s<=n){
                #pragma omp simd reduction(+:high,low)
                for(int i=0;i<b.size;i++){
                    double f=falloff(.5*n*sq(y-b.y[i]));
                    double z=1-falloff(2*n*a*b.gap[i]);
                    high+=(f+1.e-10)*(z+1.e-8)*b.upper[i];
                    low+=max(0.,f-1.e-10)*max(0.,z-1.e-8)*b.lower[i];
                }
                low*=norm/sd;
                g.lower[j]=low*g.wt[j]*(1-1.e-10);
                if(s==n)denom+=low*g.lower[j];
            }else{
                const auto &other=grids[n-u];
                assert(other.size==g.size && other.y[j]==y);
                #pragma omp simd reduction(+:high,edge)
                for(int i=0;i<b.size;i++){
                    double f=falloff(.5*n*sq(y-b.y[i]))+1.e-10;
                    double z=falloff(2*n*a*b.gap[i]);
                    high+=f*(1-z+1.e-8)*b.upper[i];
                    edge+=f*(z+1.e-10)*(a+b.gap[i]+1.e-10)*b.gain[i]*b.upper[i];
                }
                flux+=edge*g.gain[j]*other.upper[j];
            }
            g.upper[j]=high*(norm/sd)*g.wt[j]*(1+1.e-10);
        }
        if(s==n){
            denom=denom*(2/norm)*(1-1.e-9)-1.e-9;
            assert(denom>1.e-6);
        }
        if(s>n){
            double top=flux*(2*n)*(norm/sd)*(2/norm)*h[u-1]*(1+1.e-9)+1.e-8;
            double ratio=top/denom;
            assert(ratio>0 && ratio<20);
            result[u-1]=int(ceil(scale*ratio+1.e-5));
        }
    }
    long long total=0;
    for(int v:result)total+=v;
    assert(total<400000000);
    return result;
}
using Signals=array<array<Row,stop-start>,last+1>;
void build(Signals &data){
    #pragma omp parallel for schedule(dynamic)
    for(int i=0;i<(last-first+1)*(stop-start);i++){
        int a=first+i/(stop-start),k=i%(stop-start);
        data[a][k]=calculate(a,k+start);
    }
}
void print(const Signals &data){
    for(int a=first;a<=last;a++)for(int k=start;k<stop;k++){
        printf("%d %d",a,k);
        for(int v:data[a][k-start])printf(" %d",v);
        puts("");
    }
}
} // namespace Flux
