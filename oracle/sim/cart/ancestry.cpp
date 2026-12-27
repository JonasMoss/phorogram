// Finite-window CART tests. Lengths in blocks except inside Tree.
#define CART_SWEEP
#include "blocks.cpp"
#include <cassert>
#include <unordered_map>

// Binary decomposition of search ranges. Each piece keeps both hulls
// of the integrated data W(x)+x^2/2. See the endpoint sweep.
struct Search {
    const Tree& t;
    static constexpr int chunk=32;
    std::vector<std::vector<std::vector<int>>> hull;
    Search(const Tree& tree,int maxD):t(tree){
        for(int d=chunk;d<=maxD;d*=2){
            hull.emplace_back(t.w.size()/d);
            for(int i=0;i<int(hull.back().size());i++){
                auto& v=hull.back()[i];
                for(int sign:{-1,1}){
                    size_t base=v.size();
                    for(int k=i*d;k<(i+1)*d;k++){
                        while(v.size()>=base+2){
                            int a=v[v.size()-2],b=v.back();
                            double gap=(t.w[b]-t.w[a])/(b-a)-(t.w[k]-t.w[b])/(k-b)
                                       -0.5*t.mesh*t.mesh*(k-a);
                            if(sign*gap<=1e-12) break;
                            v.pop_back();
                        }
                        v.push_back(k);
                    }
                }
            }
        }
    }
    struct Best {
        int a,b,cut=-1;
        const Tree& t;
        double slope,coeff,num=0,den=1;
        Best(int i,int j,const Tree& tree):a(i),b(j),t(tree),
            slope((t.w[b]-t.w[a])/(b-a)),coeff(0.5*t.mesh*t.mesh){}
        void test(int k){
            double w=double(k-a)*(b-k);
            double u=(k-a)*slope-(t.w[k]-t.w[a])+coeff*w;
            double diff=u*u*den-num*w;
            if(diff>0 || (diff==0 && (cut<0 || k<cut))){
                cut=k; num=u*u; den=w;
            }
        }
    };
    int query(int a,int b) const {
        Best z(a,b,t);
        int i=a+(b-a+3)/4,j=b-(b-a+3)/4+1;
        while(i<j && i%chunk) z.test(i++);
        while(i<j && j%chunk) z.test(--j);
        int l=i/chunk, r=j/chunk;
        for(int d=0;l<r;d++){
            if(l%2) for(int k:hull[d][l++]) z.test(k);
            if(r%2) for(int k:hull[d][--r]) z.test(k);
            l/=2; r/=2;
        }
        return z.cut;
    }
};

struct Window {
    int m, T, R, H, start, end;
    Tree& t;
    Search search;
    std::vector<int> pts;
    std::vector<int> index;
    std::vector<int> first;
    std::unordered_map<uint64_t,double> memo;

    // A supporting line through x for W + 1.82 x^2 (block coordinates).
    bool contact(int x) const {
        double lower=-INFINITY,upper=INFINITY;
        const double q=1.82*std::sqrt(2*std::cbrt(6.))/(double(m)*m);
        for(int i=1;i<=m;i++){
            lower=std::max(lower,(t.w[x]-t.w[x-i])/i-q*i);
            upper=std::min(upper,(t.w[x+i]-t.w[x])/i+q*i);
            if(lower>upper+1e-13) return false;
        }
        return true;
    }
    Window(int cells,int width,int radius,int horizon,Tree& tree):
        m(cells),T(width),R(radius),H(horizon),start((1+H)*m),end(start+T*m),t(tree),search(tree,R*m),
        index(t.w.size(),-1),first(t.w.size()){
        for(int x=m;x<=end+H*m;x++){
            first[x]=pts.size();
            if(contact(x)){
                index[x]=pts.size();
                pts.push_back(x);
            }
        }
    }
    double residual(int a,int b){
        int n=b-a;
        if(n<=m/8) return 0;
        uint64_t key=(uint64_t(a)<<32)|unsigned(b);
        auto it=memo.find(key);
        if(it!=memo.end()) return it->second;
        double r=t.mesh*n, bias=r*r*r/12;
        int k=search.query(a,b);
        double p=double(k-a)/n,x=p*(t.w[b]-t.w[a])-(t.w[k]-t.w[a]);
        double noise=x*x/(r*p*(1-p));
        double v=bias;
        if(noise<bias) v=std::min(bias,noise+residual(a,k)+residual(k,b));
        memo.emplace(key,v);
        return v;
    }

    // Above R every successful split is required to be a contact.
    // Compare to all candidate contacts, with no presumption of a midpoint cut.
    int winner(int a,int b) const {
        int lo=(b-a+3)/4;
        Search::Best z(a,b,t);
        for(int i=first[a+lo];i<int(pts.size()) && pts[i]<=b-lo;i++)
            z.test(pts[i]);
        return z.cut<0 ? -1 : index[z.cut];
    }

    // Only the grouped statistic. Memoize projections of subtrees which
    // intersect [start,end] and reuse any tile reached by several parents.
    double confirm(bool verify){
        const int N=pts.size();
        const auto bounds=std::minmax_element(t.w.begin(),t.w.end());
        const double span=*bounds.second-*bounds.first;
        if(span/std::sqrt(2*std::cbrt(6.))>R*R/25.) return 0;
        std::vector<std::vector<double>> cache(N);
        auto project=[&](auto&& self,int i,int j)->double{
            int a=pts[i], b=pts[j], n=b-a;
            if(b<=start || a>=end) return 0;
            double& out=cache[j][i];
            if(out>=0) return out;
            if(n<=R*m){
                double x=t.w[b]-t.w[a];
                double k=residual(a,b);
                double v=std::min(8.*n/m,k+x*x/(t.mesh*n));
                return out=v*(std::min(b,end)-std::max(a,start))/n;
            }
            // Compare with a central contact. The range bound excludes
            // farther challengers, even for the absolute contrast.
            int lo=a+(n+3)/4,hi=b-(n+3)/4;
            int near=first[a+n/2];
            if(near>=N || pts[near]>hi) --near;
            if(near<0 || pts[near]<lo) return out=INFINITY;
            double delta=pts[near]-(a+n/2.);
            int radius=2+int(std::sqrt(2*delta*delta+2*span*m*m));
            lo=std::max(lo,a+n/2-radius);
            hi=std::min(hi,a+n/2+radius);
            Search::Best z(a,b,t);
            for(int h=first[lo];h<N && pts[h]<=hi;h++) z.test(pts[h]);
            int k=index[z.cut];
            if(verify) assert(k==winner(a,b));
            return out=self(self,i,k)+self(self,k,j);
        };
        std::vector<double> dp(N,INFINITY);
        double best=8.*T;
        for(int j=0;j<N;j++){
            int b=pts[j];
            if(b<=start){dp[j]=0;continue;}
            cache[j].assign(j,-1.);
            for(int i=j-1;i>=0 && b-pts[i]<=H*m;i--){
                if(pts[i]>=end || 4*(b-pts[i])<H*m || b-pts[i]<=R*m) continue;
                dp[j]=std::min(dp[j],dp[i]+project(project,i,j));
            }
            if(b>=end) best=std::min(best,dp[j]);
        }
        return best/T;
    }

    // Columns are contact endpoints, a parent witness, and consistent groups.
    std::array<double,4> run(bool check){
        int N=pts.size();
        std::vector<std::vector<double>> weight(N);
        std::vector<std::vector<bool>> child(N);
        std::vector<std::vector<double>> full(N);
        for(int j=0;j<N;j++){
            int b=pts[j];
            weight[j].assign(j,0.);
            child[j].resize(j);
            full[j].resize(j);

            for(int i=j-1;i>=0 && b-pts[i]<=R*m;i--){
                int a=pts[i], d=b-a;
                if(4*d<R*m) continue;
                double x=t.w[b]-t.w[a];
                double k=residual(a,b);
                if(check) assert(std::abs(k-t.visit(a,b,0).lower)<1e-8);
                full[j][i]=k+x*x/(t.mesh*d);
                if(a>=end || b<=start) continue;
                double v=std::min(8.*d/m,full[j][i]);
                weight[j][i]=v*(std::min(b,end)-std::max(a,start))/d;
            }
        }
        // A group edge pays all its frontier tiles, with partial overlaps
        // charged only for the pieces inside the observation window.
        std::vector<std::vector<double>> group=weight;
        for(int j=0;j<N;j++){
            int b=pts[j];
            for(int i=j-1;i>=0 && b-pts[i]<=H*m;i--){
                int a=pts[i];
                if(b-a<=R*m) continue;
                int k=winner(a,b);
                if(check){
                    double r=t.mesh*(b-a);
                    assert(k>=0 && t.winner(a,b,r,r*r*r/12).cut==pts[k]);
                }
                if(k<0){full[j][i]=group[j][i]=INFINITY; continue;}
                if(b-a<=4*R*m){
                    child[k][i]=true;
                    child[j][k]=true;
                }
                group[j][i]=group[k][i]+group[j][k];
                double x=t.w[b]-t.w[a],r=(b-a)*t.mesh;
                full[j][i]=std::min(r*r*r/12+x*x/r,full[k][i]+full[j][k]);
            }
        }
        std::array<double,4> result{};
        for(int mode=0;mode<4;mode++){
            std::vector<double> dp(N,INFINITY);
            double best=8.*T;
            for(int j=0;j<N;j++){
                int b=pts[j];
                if(b<=start){dp[j]=0;continue;}
                int maxD=(mode>=2? H:R)*m;
                for(int i=j-1;i>=0 && b-pts[i]<=maxD;i--){
                    if(pts[i]>=end || 4*(b-pts[i])<maxD) continue;
                    if(mode==1 && !child[j][i]) continue;
                    if(mode>=2 && b-pts[i]<=R*m) continue;
                    double v=mode==2 ? group[j][i] : weight[j][i];
                    if(mode==3) v=std::min(8.*(b-pts[i])/m,full[j][i])*
                        (std::min(b,end)-std::max(pts[i],start))/(b-pts[i]);
                    dp[j]=std::min(dp[j],dp[i]+v);
                }
                if(b>=end) best=std::min(best,dp[j]);
            }
            result[mode]=best/T;
        }
        assert(result[0]<=result[1]+1e-8 && result[1]<=result[2]+1e-8);
        return result;
    }
};
#ifndef CART_COMPARE
int main(int argc,char** argv){
    bool confirm=argc==8 && std::string(argv[7])=="confirm";
    bool paired=argc==8 && std::string(argv[7])=="paired";
    if(!paired && !confirm && argc!=7) return 1;
    int m=std::stoi(argv[1]),T=std::stoi(argv[2]),R=std::stoi(argv[3]),H=std::stoi(argv[4]);
    int reps=std::stoi(argv[5]),seed=std::stoi(argv[6]);
    if(paired && (m%128 || m<256)) return 1;
    if(m<8 || m%8 || T<1 || R<32 || H<4*R || reps<2) return 1;
    Tree t{2*std::cbrt(6.)/m,std::vector<double>((T+2*(H+1))*m+1)};
    t.cutoffCells=m/8;
    std::mt19937_64 rng(seed);
    std::normal_distribution<double> normal;
    std::array<Mean,8> means{};
    for(int rep=0;rep<reps;rep++){
        for(size_t j=1;j<t.w.size();j++) t.w[j]=t.w[j-1]+std::sqrt(t.mesh)*normal(rng);
        if(paired){
            for(int stride=16;stride>=1;stride/=2){
                Tree sub{t.mesh*stride,std::vector<double>((t.w.size()-1)/stride+1)};
                sub.cutoffCells=m/(8*stride);
                for(size_t j=0;j<sub.w.size();j++) sub.w[j]=t.w[j*stride];
                Window w(m/stride,T,R,H,sub);
                double val=w.confirm(false);
                std::cout<<seed<<','<<rep<<','<<m/stride<<','<<std::setprecision(17)<<val<<'\n';
            }
            continue;
        }
        Window w(m,T,R,H,t);
        if(confirm){
            double val=w.confirm(false);
            assert(val>=0 && val<=8);
            std::cout<<seed<<','<<rep<<','<<std::setprecision(17)<<val<<'\n';
            continue;
        }
        auto z=w.run(m<=16);
        double quick=w.confirm(m<=16);
        assert(quick==0 || std::abs(quick-z[2])<1e-8);
        double x=t.w[w.end]-t.w[w.start];
        double root=(t.visit(w.start,w.end,0).lower+x*x/(m*T*t.mesh))/T;
        double data[]={root,z[0],z[1],z[2],z[3],z[1]-z[0],z[2]-z[1],double(w.pts.size())/(T+2*H)};
        for(int j=0;j<8;j++) means[j].add(data[j]);
        std::cerr<<rep<<" pts="<<w.pts.size()<<" cache="<<w.memo.size()<<" "<<root<<" "<<z[0]<<" "<<z[1]<<" "<<z[2]<<" "<<z[3]<<"\n";
    }
    if(confirm || paired) return 0;
    std::cout<<m<<','<<T<<','<<R<<','<<H<<','<<reps<<','<<seed<<std::fixed<<std::setprecision(6);
    for(auto u:means)u.print(reps);
    std::cout<<'\n';
}
#endif
