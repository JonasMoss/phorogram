// Reconstruct the leading curve for f(x)=1/2+x from two ordinary greedy fits.
// g++ -std=c++17 -O3 -fopenmp amise_curve.cpp -o amise_curve
// ./amise_curve n replicates phases seed > curve.csv
#define CHECK_CUTS
#include "affine.cpp"
#include <complex>

const double I = .6*(pow(1.5,5./3)-pow(.5,5./3));
const double xmax = sqrt(2.)-.5;
const double log8 = log(8.);

// integrate(l,r) returns the *unscaled* squared-error integral over [l,r].
template<class Integral>
double push(int j, double s, Integral integrate){
    const double shift = log(double(j))/log8 - s;
    const int center = int(floor(shift));
    double value = 0;
    for(int k=center-1;k<=center+2;k++){
        const double factor = exp(log8*(shift-k));
        const double l = max(0.,.5*factor-.5);
        const double r = min(xmax,1.5*factor-.5);
        if(l<r) value += exp(5./3*log8*(s+k))*integrate(l,r)/(I*j);
    }
    return value;
}

// A continuum synthetic input with P(u)=1+cos(2*pi*h*u). This check
// isolates the phase, sign and normalization from histogram estimation.
void check(){
    using C = complex<double>;
    for(int h: {1,2,7}){
        const double omega = 2*acos(-1.)*h;
        const C z(5./3,-omega/log8);
        auto primitive = [z](double x){return pow(.5+x,z)/z;};
        const C multiplier = (primitive(1)-primitive(0))/I;
        const int n = 1000000000, m=int(n/sqrt(8.));
        for(int i=0;i<101;i++){
            double s=i/101., estimate=0;
            for(int j:{n,m}){
                const C rot = polar(1.,omega*log(double(j))/log8);
                estimate += push(j,s,[&](double l,double r){
                    double base=.6*(pow(.5+r,5./3)-pow(.5+l,5./3));
                    return (base+real(rot*(primitive(r)-primitive(l))))/pow(j,2./3);
                });
            }
            // A tiny overlap or gap comes from rounding the prefix size.
            assert(abs(estimate-1-real(polar(1.,omega*s)*multiplier))<1e-7);
        }
    }
}

struct Loss {
    vector<double> edge{0}, height, cumulative{0};
    Loss(const Trial& t, const Fit& fit){
        for(size_t i=1;i<fit.size();i++){
            auto a=fit[i-1], b=fit[i];
            edge.push_back(b.x);
            height.push_back((b.k-a.k)/(double(t.n)*(b.x-a.x)));
            cumulative.push_back(cumulative.back()+t.cost(a,b));
        }
    }
    double operator()(double x) const {
        if(x>=1) return cumulative.back();
        auto i=upper_bound(edge.begin(),edge.end(),x)-edge.begin()-1;
        const double w=x-edge[i], e=height[i]-.5-(x+edge[i])/2;
        return cumulative[i]+w*(e*e+w*w/12);
    }
};

int main(int argc,char** argv){
    check();
    if(argc==1){puts("Synthetic harmonic checks passed"); return 0;}
    if(argc!=5) return 1;
    int n=atoi(argv[1]), reps=atoi(argv[2]), phases=atoi(argv[3]), seed=atoi(argv[4]);
    if(n<8||reps<1||phases<2) return 1;
    puts("n,rep,s,estimate");
    #pragma omp parallel for schedule(dynamic)
    for(int rep=0;rep<reps;rep++){
        mt19937_64 gen(seed+rep*1000003LL+n);
        uniform_real_distribution<double> U;
        vector<double> data(n), curve(phases);
        for(double& x:data)x=(sqrt(1+8*U(gen))-1)/2;
        for(int j:{n,int(n/sqrt(8.))}){
            Trial t;
            t.n=j; t.T=cbrt(j);
            t.x.assign(data.begin(),data.begin()+j);
            sort(t.x.begin(),t.x.end());
            Loss loss(t,t.grow({{0,0},{1,j}},0));
            for(int k=0;k<phases;k++){
                curve[k]+=push(j,k/double(phases),[&](double l,double r){
                    return loss(r)-loss(l);
                });
            }
        }
        for(int k=0;k<phases;k++)
            printf("%d,%d,%.12g,%.12g\n",n,rep,k/double(phases),curve[k]);
    }
}
