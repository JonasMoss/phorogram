// Truncated, balanced affine splits. See ../../notes/greedy-many.md.
#define CHECK_MANY
#include "many.cpp"

// The same gap optimization as Trial::cut, with a midpoint bound to
// restrict the scan. Coordinates here are in the original unit interval.
Knot band_cut(const vector<double>& x, double slope, Knot a, Knot b){
    int count=b.k-a.k;
    if(!count || slope==0)return b;
    double w=b.x-a.x, h=slope*w*w/(count/double(x.size()));
    auto left=x.begin()+a.k, right=x.begin()+b.k;
    double zmid=(lower_bound(left,right,a.x+w/2)-left)/double(count);
    // At midpoint the penalty in units m^2/w is 4*(.5-zmid-h/8)^2.
    // The bias gain drops by h^2*(t-.5)^2/4. Pad for rounding.
    double rad=4*abs(.5-zmid-h/8)/h+1e-12*(1+1/h);
    int first=a.k,last=b.k;
    if(rad<.5){
        first=int(lower_bound(left,right,a.x+w*(.5-rad))-x.begin());
        last=int(upper_bound(left,right,a.x+w*(.5+rad))-x.begin());
    }
    double best=0;
    Knot ans=b;
    for(int i=first;i<=last;i++){
        double z=double(i-a.k)/(b.k-a.k);
        double lo=i==a.k?0:(x[i-1]-a.x)/w, hi=i==b.k?1:(x[i]-a.x)/w;
        // Positive gain requires t>z and t-z<h*t*(1-t).
        if(hi<=z || lo-z>=h/4 || hi<=lo) continue;
        lo=max(lo,z);
        auto deriv=[&](double t){
            if(t==0) return h-1;
            if(t==1) return -numeric_limits<double>::infinity();
            return h-(t-z)/(t*(1-t))*((1-z)/(1-t)+z/t);
        };
        double t;
        if(deriv(lo)<=0) t=lo;
        else if(deriv(hi)>=0) t=hi;
        else {
            for(int j=0;j<52;j++){
                double u=(lo+hi)/2;
                if(deriv(u)>0) lo=u; else hi=u;
            }
            t=(lo+hi)/2;
        }
        if(t<=z || t>=1) continue;
        double gain=(t-z)*(h-(t-z)/(t*(1-t)));
        if(gain>best){
            double pos=clamp(a.x+w*t,i==a.k?a.x:x[i-1],i==b.k?b.x:x[i]);
            if(pos>a.x && pos<b.x){best=gain;ans={pos,i};}
        }
    }
    return ans;
}

void collect(const vector<double>& x,double c,double minwidth,Knot a,Knot b,Fit& out){
    double w=b.x-a.x;
    if(w<minwidth)return;
    auto u=band_cut(x,c,a,b);
    if(u.x<a.x+.25*w || u.x>a.x+.75*w || u.x==b.x)return;
    collect(x,c,minwidth,a,u,out);
    out.push_back(u);
    collect(x,c,minwidth,u,b,out);
}

// Sorted observations on [0,1], fitted increasing affine target.
// The only stored vertices are successful cuts plus the two endpoints.
Fit truncated_pool(const vector<double>& x,const Menu& starts,double c,double cutoff=1.){
    Paths paths;
    for(int j:starts){
        auto grid=regular(x,j);
        Fit p{grid.front()};
        for(int i=1;i<=j;++i)collect(x,c,cutoff/cbrt(x.size()),grid[i-1],grid[i],p);
        p.push_back(grid.back());
        paths.emplace(j,move(p));
    }
    return pool(paths,starts);
}

double estimate_slope(const vector<double>& x){
    return clamp(12*(accumulate(x.begin(),x.end(),0.)/x.size()-.5),0.,2.);
}

// Callable fit. The knot counts k are cumulative. x must be nonempty.
Fit fit_odd(vector<double> x,int k,double cutoff=1.){
    assert(!x.empty() && k>0 && cutoff>0);
    sort(x.begin(),x.end());
    auto c=estimate_slope(x);
    Menu starts;
    for(int i=0;i<k;++i)starts.push_back(2*i+1);
    return optimize(truncated_pool(x,starts,c,cutoff),int(x.size()),c);
}

#ifndef CHECK_FAST
int main(int argc,char** argv){
    if(argc!=4)return 1;
    int n=atoi(argv[1]), reps=atoi(argv[2]), seed=atoi(argv[3]);
    if(n<2 || reps<1)return 1;
    puts("n,rep,method,ise,bins,points,grid");
    #pragma omp parallel for schedule(dynamic)
    for(int rep=0;rep<reps;++rep){
        mt19937_64 gen(seed+rep*1000003LL+n*1000000007LL);
        vector<double> x(n);
        uniform_real_distribution<double> U;
        for(double &a:x)a=(sqrt(1+8*U(gen))-1)/2;
        sort(x.begin(),x.end());
        double c=estimate_slope(x);
        double scale=cbrt(n)*cbrt(n)/(.6*(pow(1.5,5./3)-pow(.5,5./3)));
        Paths paths;
        Menu ids;
        for(int j=1;j<=15;j+=2){
            paths[j]=truncated_pool(x,{j},c);
            ids.push_back(j);
            if(j!=1 && j!=3 && j!=7 && j!=15)continue;
            auto p=pool(paths,ids);
            auto h=optimize(p,n,c);
            auto g=optimize(regular(x,int(p.size())-1),n,c);
            printf("%d,%d,fast%zu,%.14g,%zu,%zu,%.14g\n",n,rep,ids.size(),
                scale*loss(h,n,1),h.size()-1,p.size(),scale*loss(g,n,1));
        }
    }
}
#endif
