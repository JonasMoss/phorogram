#pragma once
// Directed conditional prices by signed winning location. See cart-walls.md.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <cstdint>
#include "../two/gauss.h"
#ifdef NDEBUG
#error Enable assertions
#endif
using namespace std;

constexpr double norm=.398942280401433, epsilon=1e-8;
constexpr int lim=768;
// One inherited line on the left or on the right of the search.
constexpr int H=4, states=2*H+1;
using Walls=array<double,H>;
constexpr Walls levels={-.5,0,.5,1.};
constexpr int levels_cdf=6; // z <= -1.5, -1, ..., 1
using Counts=array<array<long long,1+levels_cdf>,states>;
using Prices=array<double,states>;
double sq(double x){return x*x;}
double cube(double x){return x*x*x;}
inline double falloff(double x){
    double y=-min(x,40.)/4096;
    double a=1+y*(1+y*(.5+y*(1./6+y*(1./24+y*(1./120+y/720)))));
    for(int i=0;i<12;i++) a*=a;
    return a;
}

struct Box{double l,h;};
Box mul(Box a,Box b){
    return {min({a.l*b.l,a.l*b.h,a.h*b.l,a.h*b.h}),
            max({a.l*b.l,a.l*b.h,a.h*b.l,a.h*b.h})};
}
struct Grid{
    int n=0;
    double x[lim],mass[lim];
};
struct Segment{
    double a,b,L,R,A,B;
};

// For the location comparison, affine terminal factors are clipped at
// zero. Use the right slope bound on each side of zero.
constexpr int NS=20;
inline array<double,NS> slopes={-1.5,-1.,-.875,-.75,-.625,-.5,-.375,-.25,-.125,0.,.125,.25,.375,.5,.625,.75,.875,1.,1.5,2.};
using Values=array<double,NS+1>;
struct Weights{
    Values intercept;
    double left,right;
    array<double,NS+1> knots;
    Weights(Box p,Box z,bool up){
        double a=sqrt(p.l),b=sqrt(p.h);
        Box alpha=mul(z,{sqrt(1-p.h)/(2*b),sqrt(1-p.l)/(2*a)});
        double lo=sqrt(4*p.l-1)/(2*a),hi=sqrt(4*p.h-1)/(2*b);
        left=up?hi:lo;
        right=up?lo:hi;
        for(int i=0;i<NS;i++){
            double c=intercept[i]=slopes[i]-(up?alpha.l-epsilon:alpha.h+epsilon);
            double slope=c>=0?right:left;
            knots[i]=slope?c/slope:(c>=0?10.:-10.);
        }
        knots[NS]=0;
        sort(knots.begin(),knots.end());
    }
};

struct Side{
    Box p,u,q,k,m;
    double v;
    Side(Box f,Box a,Box h):p(f),u{4*p.l-1,4*p.h-1},q{1-p.h,1-p.l},
      k{2*a.l*p.l*sqrt(p.l),2*a.h*p.h*sqrt(p.h)},m(h),
      v(max(h.h,a.h/sqrt(12.))){}
    Box roof(double t)const{
        // B(t) <= sqrt(U)*t*(m/(sqrt(q+Ut)+sqrt(q))-k/(1+Ut))
        if(!t)return {0,0};
        double s0=q.l+u.l*t,s1=q.h+u.h*t;
        Box g=mul(m,{1/(sqrt(s1)+sqrt(q.h)),1/(sqrt(s0)+sqrt(q.l))});
        return mul({t*sqrt(u.l),t*sqrt(u.h)},{g.l-k.h/(1+u.l*t),g.h-k.l/(1+u.h*t)});
    }
    Box tight(double t,Box A,Box offset)const{
        if(t==0)return {0,0};
        Box out{10000,-10000};
        for(int j=0;j<8;j++){
            double a=p.l+(p.h-p.l)*j/8,b=p.l+(p.h-p.l)*(j+1)/8;
            double l=4*a-1,r=4*b-1;
            double s=1-a+l*t,w=1-b+r*t;
            Box phi{1/(sqrt(max(s,w))+sqrt(1-a)),1/(sqrt(min(s,w))+sqrt(1-b))};
            Box r0=mul(offset,phi);
            Box r1=mul(A,{phi.l-2*pow15(b)/(1+r*t),phi.h-2*pow15(a)/(1+l*t)});
            Box val=mul({t*sqrt(l),t*sqrt(r)},{r0.l+r1.l,r0.h+r1.h});
            out.l=min(out.l,val.l);
            out.h=max(out.h,val.h);
        }
        return out;
    }
    double bottom(double t,double x)const{
        // A tangent at x to a convex lower envelope. Ignore a distant
        // lower wall on the whole side in the degenerate endpoint box.
        assert(u.l>0);
        double w=q.h+u.h*x;
        double z=max(m.h*sqrt(q.h),m.h*sqrt(q.l));
        return -(v*(sqrt(w)+(t-x)*u.h/(2*sqrt(w)))+z)/sqrt(u.l)
            -k.h*sqrt(u.h)*(x/(1+u.l*x)+(t-x)/sq(1+u.l*x));
    }
    template<bool up,bool two>
    Segment make(double a,double b,const Box* exact=nullptr)const{
        // Second derivative of the roof in normalized time.
        Box e=mul(m,{.25/pow15(q.h+u.h*b),.25/pow15(q.l+u.l*a)});
        double pad=up ? e.h-2*k.l/cube(1+u.h*b) : 2*k.h/cube(1+u.l*a)-e.l;
        pad=max(0.,pad)*pow15(u.h)*sq(b-a)*(a==0?.5:.125)+epsilon;
        Box x=exact?exact[0]:roof(a),y=exact?exact[1]:roof(b);
        double L=a==0 ? 0 : (up?x.h+pad:x.l-pad);
        double R=up?y.h+pad:y.l-pad;
        double A=-100,B=-100;
        if(two && u.l>0 && m.h>=-v){
            A=bottom(a,(a+b)/2)-epsilon;
            B=bottom(b,(a+b)/2)-epsilon;
            if(max(A,B)<-10 || abs(B-A)>3*sqrt(b-a)) A=B=-100;
        }
        return {a,b,L,R,A,B};
    }
    static double pow15(double x){return x*sqrt(x);}

    // Endpoint tilting. Conditional on the pin and its height band,
    // the weight for a line h is proportional to (c-B(1))_+.
    double intercept(Box z,double h)const{
        return 2*h*sqrt(h>=0?p.h:p.l)-z.l*sqrt(z.l>=0?q.l:q.h);
    }
    Walls edges(Box z)const{
        Walls out;
        for(int h=0;h<H;h++){
            double c=intercept(z,levels[h])+epsilon;
            double s=sqrt(c>=0?u.l:u.h);
            out[h]=s==0?10.:clamp(c/s+epsilon,-10.,10.);
        }
        return out;
    }
    double rate(Box z,double h)const{
        double d=(m.l>=0?m.l/(sqrt(q.h+u.h)+sqrt(q.h)):m.l/(2*sqrt(q.l)))-k.h;
        double span=max(0.,intercept(z,h))+1.254*sqrt(u.h)+max(0.,-d)*u.h;
        return max(0.,min(1.,sqrt(q.l)/(span+epsilon))-epsilon);
    }
    double shift(double t,double extra)const{
        if(t==0)return 0;
        return t*sqrt(u.h)/(sqrt(q.l+u.h*t)+sqrt(q.l))+extra;
    }
    double padding(int n)const{
        double extra=0;
        for(int i=0;i<n;i++){
            double a=sq(double(i)/n),b=sq(double(i+1)/n);
            double size=.25*pow15(u.h)/pow15(q.l+u.h*a);
            extra=max(extra,sq(b-a)*size*(i?.125:.5));
        }
        return extra+epsilon;
    }
    template<bool up,bool two,bool bound>
    double mass(int n,double delta=0.,const Walls *edge=nullptr,Walls *result=nullptr,
                const Weights *line=nullptr,Values *weights=nullptr,const Box *exact=nullptr,bool relaxed=false)const{
        if(edge)result->fill(up?1.e6:0.);
        if(line)weights->fill(up?.0001*n:0.);
        double extra=bound ? padding(n):0.;
        Segment w[16];
        for(int i=0;i<n;i++){
            double a=sq(double(i)/n),b=sq(double(i+1)/n);
            auto range=exact?exact+i:nullptr;
            if(line && !up && !relaxed)w[i]=make<false,false>(a,b,range);
            else w[i]=make<!bound,two>(a,b,range);
            // The same exact polygon is used in the upper and lower sums.
            if(bound){
                if(a)w[i].L+=(up?2*epsilon:0)-delta*shift(a,extra);
                w[i].R+=(up?2*epsilon:0)-delta*shift(b,extra);
            }
        }
        Grid grids[2];
        for(int i=0;i<n;i++){
            auto [a,b,L,R,A,B]=w[i];
            bool low=A!=-100;
            double d=b-a,s=sqrt(d),f=1/d;
            double sd=i+1<n?min(s,sqrt(w[i+1].b-b)):s;
            double x=max(B,-7.00000001*sqrt(b)),y=min(R,7.00000001*sqrt(b));
            if(i+1<n){
                x=max(x,w[i+1].A);
                y=min(y,w[i+1].L);
            }
            if(y<=x){
                if(edge)result->fill(up?.0001*n:0.);
                return up?.000002*n:0;
            }
            double change=max(abs(R-L),abs(B-A))/s;
            assert(change<=8 && abs(R)<=24 && abs(L)<=24);
            assert(!low || (abs(A)<=24 && abs(B)<=24 && (i || A<0)));
            double width=change<1.6?3.49:change<3?2.70:1.5;
            if(i+1<n){
                auto t=w[i+1];
                double last=max(abs(t.R-t.L),abs(t.A-t.B))/sqrt(t.b-t.a);
                width=min(width,last<1.6?3.49:last<3?2.70:1.5);
            }
            Grid &z=grids[i%2],&prev=grids[1-i%2];
            z.n=0;
            double start=x;
            int stops=i+1==n ? (line?NS+1:(edge?H:0)):0;
            for(int cut=0;cut<=stops;cut++){
              double end=cut<stops?min(y,line?line->knots[cut]:(*edge)[cut]):y;
              if(end<=start)continue;
              int panels=max(1,(int)ceil((end-start)/(width*sd)));
              double dx=(end-start)/panels;
              assert(z.n+panels*22<=lim);
              for(int u0=0;u0<panels*22;u0++){
                int j=z.n++;
                double t=start+dx*(u0/22+pts[u0%22]);
                z.x[j]=t;
                double dot=0;
                double k=2*(R-t)*f;
                double lowK=2*(t-B)*f;
                constexpr double sign=up?1:-1;
                if(!i){
                    double g=max(0.,falloff(.5*t*t*f)+sign*1e-10);
                    dot=g*max(0.,k+sign*1e-9);
                    if(low)dot*=max(0.,1-falloff(-A*lowK)+1e-8);
                }else{
                    if(low){
                        #pragma omp simd reduction(+:dot)
                        for(int r=0;r<prev.n;r++){
                            double h=prev.x[r];
                            double g=falloff(.5*sq(t-h)*f)+1e-10;
                            double pr=1-falloff((L-h)*k)+1e-8;
                            double pl=1-falloff((h-A)*lowK)+1e-8;
                            dot+=g*pr*pl*prev.mass[r];
                        }
                    }else{
                        #pragma omp simd reduction(+:dot)
                        for(int r=0;r<prev.n;r++){
                            double h=prev.x[r];
                            double g=max(0.,falloff(.5*sq(t-h)*f)+sign*1e-10);
                            double pr=max(0.,1-falloff((L-h)*k)+sign*1e-8);
                            dot+=g*pr*prev.mass[r];
                        }
                    }
                }
                z.mass[j]=dot*dx*wts[j%22]*norm/s*(1+sign*1e-10);
              }
              start=end;
            }
        }
        double total=0;
        auto &z=grids[(n-1)%2];
        for(int j=0;j<z.n;j++) total+=z.mass[j];
        if(edge){
            for(int h=0;h<H;h++){
                double sum=0;
                for(int j=0;j<z.n;j++){
                    double gap=(*edge)[h]-z.x[j];
                    sum+=max(0.,gap+(up?1e-10:-1e-10))*z.mass[j];
                }
                (*result)[h]=up?sum*(1+1e-9)+.0001*n:max(0.,sum*(1-1e-9)-.0001*n);
            }
        }
        if(line){
            for(int h=0;h<NS;h++){
                double sum=0;
                for(int j=0;j<z.n;j++){
                    double t=z.x[j];
                    double gap=line->intercept[h]-t*(t<0?line->left:line->right);
                    sum+=max(0.,gap+(up?1e-10:-1e-10))*z.mass[j];
                }
                (*weights)[h]=up?sum*(1+1e-9)+.0001*n:max(0.,sum*(1-1e-9)-.0001*n);
            }
        }
        assert(total>=0 && total<1000);
        return up?total*(1+1e-9)+.000002*n:max(0.,total*(1-1e-9)-.000002*n);
    }
};
