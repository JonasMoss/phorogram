#define main oldmain
#include "../block_counts.cpp"
#undef main

// Independent nonnegative ISE recurrence for a line on each block.
// The cubic term alone bounds all earlier starts when scanning backwards.
Cuts line_dp(const Cuts& p,const Cuts& edges,const Vec* population=nullptr){
    int g=p.size()-1;
    Cuts ans{0},prev(g+1);
    Vec d(g+1);
    for(size_t r=1;r<edges.size();r++){
        int a=edges[r-1], b=edges[r], mid=(a+b)/2;
        double w=double(b-a)/g;
        auto mass=[&](int j){return population?population->at(j):double(p[j])/p.back();};
        double slope=4*((mass(b)-mass(mid))-(mass(mid)-mass(a)))/(w*w);
        double center=(p[b]-p[a])/(p.back()*w);
        d[a]=0;
        for(int j=a+1;j<=b;j++){
            d[j]=INFINITY;
            for(int i=j-1;i>=a;i--){
                double h=double(j-i)/g;
                double bias=h*h*h*slope*slope/12;
                if(bias>d[j])break;
                double e=(p[j]-p[i])/(p.back()*h)-center-slope*((i-a)+(j-b))/(2*g);
                double val=d[i]+bias+h*e*e;
                if(val<d[j]){prev[j]=i;d[j]=val;}
            }
        }
        auto last=ans.size();
        for(int j=b;j>a;j=prev[j])ans.push_back(j);
        reverse(ans.begin()+last,ans.end());
    }
    return ans;
}

extern "C" void audit(int* G,int* tr,int* full,double* cdf,double* norm,double* out){
    int g=*G;
    Cuts p(tr,tr+g+1), q(full,full+g+1);
    Vec F(cdf,cdf+g+1),V(g+1);
    for(int i=0;i<=g;i++) V[i]=double(q[i]-p[i])/(q.back()-p.back());
    auto best=select_fit(p,V,false),w=select_fit(p,V,true);
    if(w.score<best.score) best=w;
    auto loss=[&](const Cuts& c){return *norm+contrast(c,q,F);};
    out[0]=loss(best.cuts);
    out[1]=loss(fit(q,best.edges,&F));
    out[2]=loss(line_dp(q,best.edges,&F));
    out[3]=loss(line_dp(q,best.edges));
    out[4]=best.edges.size()-1;
    out[5]=0;
    out[6]=INFINITY;
    for(bool warped:{false,true})for(int t=1;t<=cbrt(p.back())+1e-9;t*=2){
        auto e=blocks(p,ceil(cbrt(p.back())/t-1e-10),warped);
        auto alt=line_dp(p,e), orig=fit(p,e);
        // Check optimal objective even if the two paths break ties differently.
        Vec target(g+1);
        for(size_t r=1;r<e.size();r++){
            int a=e[r-1],b=e[r],u=(a+b)/2;
            double diff=double((p[b]-p[u])-(p[u]-p[a]))/p.back();
            for(int j=a+1;j<=b;j++){
                double x=double(j-a)/(b-a);
                target[j]=target[a]+2*diff*x*(x-1);
            }
        }
        out[5]=max(out[5],abs(contrast(alt,p,target)-contrast(orig,p,target)));
        out[6]=min(out[6],loss(orig));
    }
}
