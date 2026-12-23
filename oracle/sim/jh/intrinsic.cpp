// Include the existing empirical grid scoring and oracle only for evaluation.
#define main original_block_study
#include "../block_counts.cpp"
#undef main
#include <functional>
#include <limits>

// Pair statistic for the energy captured at resolution k.
// This stage returns a dimension only.
double scale_score(const Cuts& p,int k){
    int g=p.size()-1, q=g/k;
    double d=(1-1./(q*q))/12,n=p.back(),pairs=0;
    for(int a=0;a<g;a+=q){
        double N=p[a+q]-p[a],s=0,t=0;
        for(int j=0;j<q;j++){
            double z=(j+.5)/q-.5,c=p[a+j+1]-p[a+j];
            s+=c*z; t+=c*z*z;
        }
        pairs+=k*(N*(N-1)+(s*s-t)/d);
    }
    return 2*k/n-pairs/(n*(n-1));
}

struct Path {
    double energy=0,moment=0;
    Cuts ends;
    double score() const {return energy-12*moment*moment;}
};

// Within a block normalize mass and width to one. Each path gives a line
// E - 2*b*M. The minimum of E - 12*M^2 occurs on the lower envelope.
Path solve_block(const Cuts& p,int a,int b,int s){
    int q=b-a, step=q/s, N=p[b]-p[a];
    assert(q%s==0 && step>0);
    if(!N){
        Path empty;
        for(int i=a+step;i<=b;i+=step)empty.ends.push_back(i);
        return empty;
    }
    auto solve=[&](double beta){
        Vec dp(q+1);
        Cuts prev(q+1);
        for(int j=1;j<=q;j++){
            dp[j]=INFINITY;
            for(int i=(j-1)/step*step;i<j;i++){
                double mass=double(p[a+j]-p[a+i])/N;
                double cost=dp[i]+mass*(mass*q/(j-i)-beta*(i+j-q)/q);
                if(cost<dp[j]){dp[j]=cost; prev[j]=i;}
            }
        }
        Path path;
        for(int j=q;j>0;j=prev[j]){
            int i=prev[j];
            double mass=double(p[a+j]-p[a+i])/N;
            path.energy+=mass*mass*q/(j-i);
            path.moment+=mass*(i+j-q)/(2*q);
            path.ends.push_back(a+j);
        }
        reverse(path.ends.begin(),path.ends.end());
        return path;
    };
    auto left=solve(-6),right=solve(6);
    Path best=left.score()<right.score()?left:right;
    function<void(const Path&,const Path&)> search=[&](const Path& l,const Path& r){
        if(r.moment-l.moment<1e-14)return;
        double beta=(r.energy-l.energy)/(2*(r.moment-l.moment));
        auto mid=solve(beta);
        if(mid.score()<best.score())best=mid;
        double gap=l.energy-mid.energy-2*beta*(l.moment-mid.moment);
        if(gap<=1e-12 || mid.moment<=l.moment || mid.moment>=r.moment)return;
        search(l,mid);
        search(mid,r);
    };
    search(left,right);
    return best;
}

Cuts intrinsic(const Cuts& p,int k,int s){
    int g=p.size()-1,q=g/k;
    Cuts out{0};
    for(int a=0;a<g;a+=q){
        auto m=solve_block(p,a,a+q,s);
        out.insert(out.end(),m.ends.begin(),m.ends.end());
    }
    return out;
}

extern "C" void trial_intrinsic(int* G,int* full,double* truth,double* norm,double* ans){
    int g=*G,K=1;
    Cuts p(full,full+g+1);
    while(1LL*K*K*K<p.back())K*=2;
    int k=1;
    double score=INFINITY;
    for(int t=1;t<=K/2;t*=2){
        double c=scale_score(p,t);
        if(c<score){k=t;score=c;}
    }
    int s=2;
    while(4*k*s*s<=K)s*=2;
    auto path=intrinsic(p,k,s);
    auto unsafe=intrinsic(p,k,1);
    Vec F(truth,truth+g+1);
    ans[0]=*norm+contrast(fit(p,{0,g},&F),p,F);
    ans[1]=*norm+contrast(path,p,F);
    ans[2]=*norm+contrast(unsafe,p,F);
    ans[3]=k;
    ans[4]=s;
    ans[5]=path.size()-1;
}
