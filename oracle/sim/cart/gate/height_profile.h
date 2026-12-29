#pragma once
#include "height_kernel.h"

// A simultaneous loss bound for a whole height band by perturbing
// the search ceiling. See cart-walls.md, "A ceiling for cheap pins".
namespace Profile {
constexpr int N=28, steps=16;
struct Nodes {
    int n=0;
    double y[1024],p[1024];
};
template<int sign> double cap(double A,double t,double low=0,double high=0,double price=0){
    auto roof=[&](double x){
        double h=sqrt(1-x*x/4);
        return (A+t)*h-A*h*h;
    };
    assert(10<=A && A<=30 && t>=-3.5 && t<=1);

    double d=1./N,sd=sqrt(d);
    double delta=sign*epsilon;
    if(sign<0)delta-=(A-t)*sq(d)/32;
    double R[N+1],limit[N+1],loss[N+1]{};
    if(price>0){
        auto h=[](double x){return sqrt(1-.25*x*x);};
        for(int k=0;k<N;k++){
            double a=h((N-k-1)*d),b=h((N-k)*d);
            auto value=[&](double l,double r) {
                double z=max({0.,t+low*(1-l),-t-1./steps-high*(1-r)});
                return clamp(1-sq(z)/price,0.,1.);
            };
            double top=value(a,b);
            double gap=sq(d)/(4*price)*(sq(high*(N-k)*d/(4*b))+sqrt(price)*high/(4*cube(b)));
            // The constant and the lifted chord both dominate the
            // profile. Choose one for the entire segment.
            double l=value(b,b)+gap,r=value(a,a)+gap;
            if(l+r>2*top)l=r=top;
            loss[k]=max(loss[k],l);
            loss[k+1]=max(loss[k+1],r);
        }
    }
    for(int k=0;k<=N;k++){
        R[k]=roof((N-k)*d)+delta-.125*loss[k];
        assert(-4<R[k] && R[k]<5);
        limit[k]=k?abs(R[k]-R[k-1])/sd:0.;
        if(k)limit[k-1]=max(limit[k-1],limit[k]);
    }
    Nodes v[2];
    double ans=0.;
    for(int k=0;k<=N;k++){
        double start=-7,end=R[k];
        // With this panel width the scaled ellipse bound is below 2000.
        double L=limit[k]+.001;
        double w=14/(.90*L+sqrt(sq(.90*L)+4*.40*7.));
        int panels=ceil((end-start)/(w*sd));
        double width=(end-start)/panels;
        assert(width>0 && .40*sq(width/sd)+.90*L*width/sd<7.01);
        auto &a=v[k%2],&b=v[(k+1)%2];
        a.n=panels*22;assert(a.n<=1024);
        for(int j=0;j<a.n;j++){
            double y=a.y[j]=start+width*(j/22+pts[j%22]);
            double weight=width*wts[j%22]*(1+sign*1.e-10);
            if(!k){
                a.p[j]=weight*norm*max(0.,falloff(.5*sq(y))+sign*1.e-10);
                continue;
            }
            double f=2*(R[k]-y)/d,q=0;
            #pragma omp simd reduction(+:q)
            for(int i=0;i<b.n;i++){
                double x=b.y[i];
                double g=max(0.,falloff(.5*sq(x-y)/d)+sign*1.e-10);
                double h=max(0.,1-falloff(f*(R[k-1]-x))+sign*1.e-8);
                q+=g*h*b.p[i];
            }
            q*=norm/sd;
            if(k==N)ans+=q*q*weight;
            else a.p[j]=q*weight;
        }
    }
    return clamp(ans*(2/norm)*(1+sign*1.e-9)+sign*1.e-8,0.,1.);
}
// Lower prices in millionths on signal intervals of width 1/4.
array<int,80> prices(){
    array<int,80> result;
    #pragma omp parallel for schedule(dynamic)
    for(int i=0;i<80;i++){
        double l=10+i*.25,r=l+.25;
        int v=750000;
        if(.134*r+1<=3.5)v=1000000;
        for(int k=-56;k<16;k++){
            double t=double(k)/steps;
            if(sq(max({0.,t,-t-1./steps-.134*r}))>=v*1.e-6+epsilon)continue;
            double q=v*1.e-6;
            auto ratio=[&](double A){
                double d=cap<1>(A,t);
                double p=cap<-1>(A,t,l,r,q);
                return p/d;
            };
            // The width .25 costs at most .08*(.25)^2/8 in log probability.
            double z=min(ratio(l),ratio(r));
            assert(z>0 && z<=1.);
            v=int(v*sqrt((1-.000625)*z)-1.e-6);
            assert(v>=50000);
        }
        result[i]=v;
    }
    return result;
}
} // namespace Profile
