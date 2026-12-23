// C++17. Prefix arrays are indexed by grid edges. Only evaluate() sees the truth.
#include <algorithm>
#include <cassert>
#include <cmath>
#include <iostream>
#include <random>
#include <vector>
using namespace std;
using Cuts = vector<int>;
using Vec = vector<double>;

Cuts blocks(const Cuts& p, int k, bool warped) {
    int g = p.size()-1;
    Vec mass(g/2+1);
    for (int j=0; j<g; j+=2) {
        int a = (8*j/g)*(g/8), b = a+g/8;
        double diff = p[b]+p[a]-2*p[(a+b)/2];
        double weight = warped ? cbrt(diff*diff/(p[b]-p[a]+1.0)) : 1;
        mass[j/2+1] = mass[j/2]+weight;
    }
    Cuts out{0};
    for (int i=1; i<k; ++i) {
        double q = mass.back()*i/k;
        int t = lower_bound(mass.begin(), mass.end(), q)-mass.begin();
        if (t && mass[t]-q > q-mass[t-1]) --t;
        out.push_back(2*clamp(t, out.back()/2+1, g/2-(k-i)));
    }
    out.push_back(g);
    return out;
}

// Expand the squared distance to the block line. Drop its squared norm
// and the intercept term, both constant over partitions within a block.
Cuts fit(const Cuts& p, const Cuts& edges, const Vec* cdf=nullptr) {
    int g = p.size()-1;
    Vec dp(g+1);
    Cuts prev(g+1), out{0};
    for (size_t r=1; r<edges.size(); ++r) {
        int a=edges[r-1], b=edges[r], mid=(a+b)/2;
        double w=double(b-a)/g;
        double slope=4.0*(p[b]+p[a]-2*p[mid])/(p.back()*w*w);
        dp[a]=0;
        for (int j=a+1; j<=b; ++j) {
            dp[j]=INFINITY;
            for (int i=a; i<j; ++i) {
                double prob=double(p[j]-p[i])/p.back();
                double target=cdf ? ((*cdf)[j]-(*cdf)[i])*g/(j-i)
                                  : slope*(i+j-a-b)/(2*g);
                double cost=dp[i]+prob*(prob*g/(j-i)-2*target);
                if (cost<dp[j]) { dp[j]=cost; prev[j]=i; }
            }
        }
        size_t start=out.size();
        for (int j=b; j>a; j=prev[j]) out.push_back(j);
        reverse(out.begin()+start,out.end());
    }
    return out;
}

double contrast(const Cuts& cuts,const Cuts& p,const Vec& target) {
    double sum=0;
    for (size_t r=1; r<cuts.size(); ++r) {
        int i=cuts[r-1],j=cuts[r];
        double prob=double(p[j]-p[i])/p.back();
        sum+=prob*(prob-2*(target[j]-target[i]))*(p.size()-1)/(j-i);
    }
    return sum;
}

struct Choice { Cuts cuts, edges; double score=INFINITY; };
Choice select_fit(const Cuts& train,const Vec& valid,bool warped) {
    Choice best;
    for (int t=1; t<=cbrt(train.back())+1e-9; t*=2) {
        int k=ceil(cbrt(train.back())/t-1e-10);
        auto edges=blocks(train,k,warped);
        auto cuts=fit(train,edges);
        double score=contrast(cuts,train,valid);
        if (score<best.score) best={cuts,edges,score};
    }
    return best;
}

void evaluate(int law,int n,int reps,mt19937_64& rng) {
    int v=ceil(pow(n,5./6)), m=n-v;
    int g=16*int(ceil(cbrt(m)*log(m)/16));
    Vec F(g+1);
    for (int j=0;j<=g;++j) {
        double x=double(j)/g;
        F[j]=law ? pow(x,8) : (x+x*x)/2;
    }
    double norm=law ? 64./15 : 13./12;
    for (int r=0;r<reps;++r) {
        Cuts train(g+1),all(g+1);
        Vec valid(g+1);
        for (int i=0;i<n;++i) {
            double u=generate_canonical<double,53>(rng);
            int j=upper_bound(F.begin(),F.end(),u)-F.begin();
            if (i<m) ++train[j];
            ++all[j];
        }
        for (int j=1;j<=g;++j) {
            train[j]+=train[j-1]; all[j]+=all[j-1];
            valid[j]=double(all[j]-train[j])/v;
        }
        auto equal=select_fit(train,valid,false), warp=select_fit(train,valid,true);
        auto& chosen=warp.score<equal.score ? warp : equal;
        auto loss=[&](const Cuts& cuts) {return norm+contrast(cuts,all,F);};
        double oracle=loss(fit(all,{0,g},&F));
        double pinned=loss(fit(all,chosen.edges,&F));
        assert(oracle>=-1e-10 && oracle<=pinned+1e-10 && pinned<=loss(chosen.cuts)+1e-10);
        cout<<law<<','<<n<<','<<g<<','<<r<<','<<oracle<<','<<pinned<<','
            <<loss(equal.cuts)<<','<<loss(warp.cuts)<<','<<loss(chosen.cuts)<<','
            <<(warp.score<equal.score)<<','<<chosen.edges.size()-1<<'\n';
    }
}
int main(int argc,char** argv) {
    mt19937_64 rng(81477);
    cout.precision(14);
    cout<<"law,n,grid,rep,oracle,pinned,equal,warped,selected,warp_won,blocks\n";
    for (int law : {0,1}) for (int n : {512,4096,32768,262144})
        evaluate(law,n,argc>1 ? stoi(argv[1]) : 200,rng);
    return 0;
}
