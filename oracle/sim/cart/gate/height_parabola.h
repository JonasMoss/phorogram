#pragma once
#include "height_kernel.h"

// See cart-walls.md, "Parabolic bounds in physical distance".

// Middle-half search on physical lengths 30 to 384.
namespace Parabola {
constexpr int low=-192,high=160,dx=64,scale=100000000;
constexpr int first=-56,last=8,step=16;
constexpr int len[]={30,36,42,50,60,72,86,96,115,138,165,198,237,284,340};
constexpr int groups=sizeof(len)/sizeof(int);
constexpr double sd=.5,dt=sd*sd;
double exits[1+high-low],den[groups][1+last-first];

template<int panels,bool upper>struct Path {
    static constexpr int n=22*panels;
    array<double,n> g,weight,a,b;
    Path(){
        for(int j=0;j<n;j++){
            g[j]=j/22+pts[j%22];
            weight[j]=wts[j%22]*(1+(upper?1:-1)*1.e-10);
        }
    }
    // Advance the gap distribution under a line with rise D.
    void move(double D){
        assert(abs(D)<1.16);
        for(int i=0;i<n;i++){
            double x=g[i],sum=0;
            #pragma omp simd reduction(+:sum)
            for(int j=0;j<n;j++){
                double y=g[j];
                double f=falloff(2*sq(x-y-D)),z=falloff(8*x*y);
                if(upper)sum+=a[j]*(f+1e-10)*(1-z+1e-8);
                else sum+=a[j]*max(0.,f-1e-10)*max(0.,1-z-1e-8);
            }
            b[i]=sum*(norm/sd)*weight[i];
        }
        a=b;
    }
};
double entrance(int i){
    // Upper polygon on [0,4] for the two arms of the winning pin.
    Path<32,true> p;
    double m=double(i)/dx;
    auto roof=[&](int k){double t=k*dt; return t*(m+.272*t);};
    for(int j=0;j<p.n;j++){
        double x=p.g[j];
        p.a[j]=8*x*(norm/sd)*(falloff(2*sq(x-roof(1)))+1e-10)*p.weight[j];
    }
    for(int k=2;k<=16;k++)p.move(roof(k)-roof(k-1));
    double f=0;
    for(double v:p.a)f+=v;
    return ceil((f*(1+1e-9)+1e-8)*scale)/scale;
}
double cap(int L,int k){
    // Lower polygon to distance 4, then a supporting line to the pin.
    Path<30,false> p;
    double t=double(k)/step;
    auto roof=[&](int i){return sqrt(L)*t*.5+.228*(sq(i*dt)-dt*dt/4);};
    double s=L*.5-4, edge=roof(16), rate=1.824+edge/s;
    assert(rate>1 && rate<2.7);
    for(int j=0;j<p.n;j++){
        double g=p.g[j];
        double start=max(0.,falloff(.5*sq(edge-g)/s)-1e-10);
        double pass=max(0.,1-falloff(2*rate*g)-1e-8);
        p.a[j]=(norm/sqrt(s))*start*pass*p.weight[j];
    }
    for(int i=15;i>=0;i--)p.move(roof(i)-roof(i+1));
    double f=0;
    for(int j=0;j<p.n;j++)f+=sq(p.a[j])/p.weight[j];
    f=f*(sqrt(L)/norm)*(1-1e-9)-1e-9;
    assert(f>1.e-5 && f<1);
    return floor(f*scale)/scale;
}
void build(){
    #pragma omp parallel for schedule(dynamic)
    for(int i=low;i<=high;i++)exits[i-low]=entrance(i);
    #pragma omp parallel for schedule(dynamic)
    for(int j=0;j<groups*(last-first+1);j++){
        int i=j/(last-first+1),k=j%(last-first+1);
        den[i][k]=cap(len[i],first+k);
    }
    for(auto &row:den)for(int j=1;j<=last-first;j++)row[j]=max(row[j],row[j-1]);
}
void print(){
    for(int i=low;i<=high;i++)printf("%d %.8f\n",i,exits[i-low]);
    for(int i=0;i<groups;i++){
        printf("%d",len[i]);
        for(double v:den[i])printf(" %.8f",v);
        puts("");
    }
}

// Group four displacement subintervals, each of width 1/16.
constexpr int central=18,extra=8,width=central+extra;
struct Bounds{
    double ratio[width],fee[width],tail;
    Bounds(double L,double R,int k){
        const double t=double(k)/step;
        int i=groups-1;
        while(i>0 && len[i]>L)i--;
        double F=den[i][min(k,last)-first];
        assert(30<=L && L<R && R<=384 && F>1.e-5);
        fill_n(ratio,width,0.);
        fill_n(fee,width,1.30);
        for(int j=0;j<4*width;j++){
            double x=j/16.,y=(j+1)/16.;
            double h=sqrt(1-sq(2*y/L));
            double a=t+sq(x)/(sqrt(R)*(1+sqrt(1-sq(2*x/R))))-epsilon,
                   b=min(1.15,t+sq(y)/(sqrt(L)*(1+h))+epsilon);
            if(a>=1.15 || b+1./step<=-1.15) continue;
            double z=max({0.,a,-b});
            double v=b/(b>0?sqrt(L)*h:sqrt(R));
            auto bound=[](double q){
                int idx=max(low,(int)ceil(dx*q+epsilon));
                assert(idx<=high);
                return exits[idx-low];
            };
            double u=bound(-x/2+v);
            double w=j<4*central?bound(y/2+v):y+3;
            double num=(norm*.5/16)*(falloff(.5*sq(z))+1.e-9)*u*w;
            ratio[j/4]+=num*(1+1e-8)/F;
            fee[j/4]=min(fee[j/4],sq(max({0.,a,-b-1./step})));
        }
        tail=1.70*exits[0]/F;
    }
};
} // namespace Parabola
