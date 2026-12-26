// Same topology as compare.cpp, independent exact count simulation for f=1/2+x.
#define SAMPLE_TEST
#include "compare.cpp"
using CountRow=array<array<int,P>,2>;
int main(int argc,char **argv){
    if(argc!=7){fprintf(stderr,"samples n scaledFloor reps seed p q\n");return 1;}
    int n=atoi(argv[1]), reps=atoi(argv[3]); double T=cbrt(n), d=atof(argv[2]);
    mt19937_64 rng(atoi(argv[4]));
    fractions={atof(argv[5]),atof(argv[6])};
    assert(n>0 && d>0 && d<T && reps>1 && 0<fractions[0] && fractions[0]<fractions[1] && fractions[1]<1);
    x={0,1};build(0,1,d/T);sort(x.begin(),x.end());
    x.erase(unique(x.begin(),x.end(),[](double a,double b){return b-a<1e-11;}),x.end());
    indexNode(0,0,x.size()-1);fit.resize(nodes.size());
    vector<double> prob(x.size());
    vector<int> y(x.size());vector<CountRow> mass(nodes.size());
    auto F=[](double a){return a*(1+a)/2;};
    for(size_t i=1;i<x.size();i++)
        prob[i]=(F(x[i])-F(x[i-1]))/(1-F(x[i-1]));
    double J=.6*(pow(1.5,5./3)-pow(.5,5./3));
    array<array<Stat,3>,P> stat{};
    for(int j=0;j<reps;++j){
        for(size_t i=1;i+1<x.size();++i)y[i]=y[i-1]+binomial_distribution<int>(n-y[i-1],prob[i])(rng);
        y.back()=n;
        for(int i=int(nodes.size())-1;i>=0;--i){
            const auto &v=nodes[i];auto &f=fit[i];
            int count=y[v.r]-y[v.l]; double h=x[v.r]-x[v.l];
            double e=count/(n*h)-(.5+(x[v.l]+x[v.r])/2);
            Fit leaf{0,h*(e*e+h*h/12),1};
            for(auto &row:f)for(auto &a:row)a=leaf;
            for(auto &row:mass[i])row.fill(count);
            if(!count)continue;
            long double best=-1;
            for(auto c:v.options){
                int l=y[nodes[c.l].r]-y[v.l],r=count-l;
                long double p=round(c.p*100)/100.L;
                long double g=2*((l?l*log(l/(p*count)):0)+(r?r*log(r/((1-p)*count)):0));
                for(int m=0;m<2;++m){
                    if(m==1 && g<=best+1e-12L)continue;
                    for(int k=0;k<P;++k){
                        Fit a=fit[c.l][m][k],b=fit[c.r][m][k];
                        double gain=g-price[k]+a.gain+b.gain;
                        if(m==1){f[m][k]=leaf;mass[i][m][k]=count;}
                        if(gain>f[m][k].gain+1e-12){
                            f[m][k]={gain,a.cost+b.cost,a.count+b.count};
                            mass[i][m][k]=mass[c.l][m][k]+mass[c.r][m][k];
                        }
                    }
                }
                best=max(best,g);
            }
        }
        for(int k=0;k<P;k++){
            Fit a=fit[0][0][k],b=fit[0][1][k];
            assert(a.gain+1e-7>=b.gain && mass[0][0][k]==n && mass[0][1][k]==n);
            double results[]={a.cost,b.cost,b.cost-a.cost};
            for(int i=0;i<3;i++)stat[k][i].add(results[i]*T*T/J);
        }
    }
    for(int k=0;k<P;++k){
        printf("%g %g %d %g %d %s %g",fractions.front(),fractions.back(),n,d,reps,argv[4],price[k]);
        for(auto t:stat[k]){
            double m=t.s/reps;
            printf(" %.7f %.7f",m,sqrt(max(0.,t.ss/reps-m*m)/(reps-1)));
        }
        puts("");
    }
}
