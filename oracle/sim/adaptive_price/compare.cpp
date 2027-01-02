// Paired cost and score in dS=x dx+dW. Build all candidate intervals once.
// Both fits see exactly the same Brownian path. The floor restricts both children.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdlib>
#include <cstdio>
#include <random>
#include <vector>
#include <cassert>
using namespace std;
constexpr int P=5;
constexpr array<double,P> price{0,2,4,6,9};
struct Cut{int l,r; double p,sigma,drift;};
struct Node{int l,r; double bias; vector<Cut> options;};
struct Fit{double gain=0,cost=0; int count=1;};
using Row=array<array<Fit,P>,2>;
vector<Node> nodes;
vector<double> x;
vector<Row> fit;
vector<double> fractions;
int build(double a,double b,double floor){
    int i=nodes.size();
    double h=b-a;
    nodes.push_back({0,0,h*h*h/12,{}});
    for(double p:fractions)if(min(p,1-p)*h>=floor-1e-12){
        double c=a+h*p;
        int l=build(a,c,floor),r=build(c,b,floor);
        nodes[i].options.push_back({l,r,p,sqrt(h*p*(1-p)),sqrt(h*h*h*p*(1-p)/4)});
        x.push_back(c);
    }
    return i;
}
void indexNode(int i,int a,int b){
    auto &n=nodes[i]; n.l=a;n.r=b;
    for(auto c:n.options){
        int j=lower_bound(x.begin(),x.end(),x[a]+c.p*(x[b]-x[a])-1e-10)-x.begin();
        assert(a<j && j<b);
        indexNode(c.l,a,j);indexNode(c.r,j,b);
    }
}
struct Stat{double s=0,ss=0;void add(double a){s+=a;ss+=a*a;}};
#ifndef SAMPLE_TEST
int main(int argc,char **argv){
    if(argc<7){fprintf(stderr,"compare length floor reps seed p1 p2 ...\n");return 1;}
    double h=atof(argv[1]),floor=atof(argv[2]);
    int reps=atoi(argv[3]); mt19937_64 rng(atoi(argv[4])); normal_distribution<double> z;
    for(int j=5;j<argc;j++)fractions.push_back(atof(argv[j]));
    assert(h>floor&&floor>0&&reps>=2&&fractions.front()>0&&fractions.back()<1&&is_sorted(fractions.begin(),fractions.end()));
    x={0,h};build(0,h,floor);sort(x.begin(),x.end());
    x.erase(unique(x.begin(),x.end(),[](double a,double b){return b-a<1e-11;}),x.end());
    indexNode(0,0,x.size()-1);fit.resize(nodes.size());
    vector<double> w(x.size()),sd(x.size());
    for(size_t i=1;i<x.size();++i)sd[i]=sqrt(x[i]-x[i-1]);
    array<array<Stat,6>,P> stat{};
    for(int j=0;j<reps;++j){
        for(size_t i=1;i<x.size();++i)w[i]=w[i-1]+sd[i]*z(rng);
        for(int i=int(nodes.size())-1;i>=0;--i){
            const auto &n=nodes[i];auto &f=fit[i];
            for(auto &row:f)for(auto &e:row)e={0,n.bias,1};
            double best=-1;
            for(auto c:n.options){
                double noise=(w[nodes[c.l].r]-w[n.l]-c.p*(w[n.r]-w[n.l]))/c.sigma;
                double g=(noise-c.drift)*(noise-c.drift);
                for(int m=0;m<2;++m){
                    if(m==1 && g<=best)continue;
                    for(int k=0;k<P;++k){
                        Fit a=fit[c.l][m][k],b=fit[c.r][m][k];
                        double gain=g-price[k]+a.gain+b.gain;
                        if(m==1) f[m][k]={0,n.bias,1};
                        if(gain>f[m][k].gain)f[m][k]={gain,noise*noise+a.cost+b.cost,a.count+b.count};
                    }
                }
                best=max(best,g);
            }
        }
        for(int k=0;k<P;k++){
            Fit a=fit[0][0][k],b=fit[0][1][k];
            assert(a.gain+1e-8>=b.gain);
            double r=(a.cost+1)/h,s=(b.cost+1)/h;
            double results[]={r,s,s-r,(a.gain-b.gain)/h,a.count/h,b.count/h};
            for(int i=0;i<6;i++)stat[k][i].add(results[i]);
        }
    }
    for(int k=0;k<P;++k){
        printf("%g %g %g %g %d %s %g",fractions.front(),fractions.back(),h,floor,reps,argv[4],price[k]);
        for(auto t:stat[k]){
            double m=t.s/reps;
            printf(" %.7f %.7f",m,sqrt(max(0.,t.ss/reps-m*m)/(reps-1)));
        }
        puts("");
    }
}
#endif
