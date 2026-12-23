// Linear density. Exact multinomial draws via conditional binomials.
// Compile with -fopenmp. All candidates use the same full-sample grid.
#include "audit.cpp"
int main(){
    cout<<"n,grid,reps,scaled_oracle,pinned,selected,se_selected,two_blocks,one_block,mean_blocks\n";
    for(int n:{10000,100000,1000000,10000000,100000000,1000000000}){
        int m=n-int(ceil(pow(n,5./6))),g=16*int(ceil(cbrt(m)*log(m)/16));
        Vec F(g+1);
        for(int i=0;i<=g;i++){double x=double(i)/g; F[i]=x*(1+x)/2;}
        int reps=n<=1000000?300:n<=100000000?100:50;
        vector<Vec> rows(reps);
        #pragma omp parallel for
        for(int r=0;r<reps;r++){
            mt19937_64 rng(n+41037+r);
            Cuts p(g+1),q(g+1);
            for(int j=1;j<g;j++){
                double prob=(F[j]-F[j-1])/(1-F[j-1]);
                p[j]=p[j-1]+binomial_distribution<int>(m-p[j-1],prob)(rng);
                q[j]=q[j-1]+binomial_distribution<int>(n-m-q[j-1],prob)(rng);
            }
            p[g]=m; q[g]=n-m;
            Vec V(g+1);
            for(int j=1;j<=g;j++){V[j]=double(q[j])/(n-m);q[j]+=p[j];}
            auto loss=[&](const Cuts& c){
                double total=0;
                for(size_t i=1;i<c.size();i++){
                    int a=c[i-1],b=c[i];
                    double h=double(b-a)/g;
                    double err=double(q[b]-q[a])/n-(F[b]-F[a]);
                    total+=h*h*h/12+err*err/h;
                }
                return total;
            };
            Choice best;
            double two=0;
            for(bool warped:{false,true})for(int t=1;t<=cbrt(m)+1e-9;t*=2){
                auto edges=blocks(p,ceil(cbrt(m)/t-1e-10),warped);
                auto c=line_dp(p,edges);
                double s=contrast(c,p,V);
                if(s<best.score)best={c,edges,s};
                if(!warped && edges.size()==3)two=loss(c);
            }
            double oracle=loss(line_dp(q,{0,g},&F));
            double pinned=loss(line_dp(q,best.edges,&F));
            double sel=loss(best.cuts);
            assert(two>0 && oracle<=pinned+1e-12 && pinned<=sel+1e-12);
            rows[r]={oracle,pinned,sel,two,loss(line_dp(p,{0,g})),double(best.edges.size()-1)};
        }
        Vec avg(6);
        for(auto &v:rows)for(int i=0;i<6;i++)avg[i]+=v[i]/reps;
        double se=0;
        for(auto &v:rows)se+=pow((v[2]-v[0]*avg[2]/avg[0])/avg[0],2)/(reps*(reps-1));
        cout<<n<<','<<g<<','<<reps<<','<<pow(n,2./3)*avg[0]<<','<<avg[1]/avg[0]<<','<<avg[2]/avg[0]<<','<<sqrt(se)<<','<<avg[3]/avg[0]<<','<<avg[4]/avg[0]<<','<<avg[5]<<endl;
    }
}
