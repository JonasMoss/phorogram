#include "intrinsic.cpp"
int main(){
    mt19937 rng(42);
    int checked=0;
    for(int g:{4,8,12})for(int s:{1,2,4})for(int rep=0;rep<100;rep++){
        Cuts p{0};
        for(int i=0;i<g;i++)p.push_back(p.back()+rng()%7);
        if(!p.back())continue;
        auto path=solve_block(p,0,g,s);
        double best=INFINITY;
        for(int mask=0;mask<(1<<(g-1));mask++){
            int a=0;
            double e=0,m=0;
            for(int b=1;b<=g;b++){
                if(b%(g/s)!=0 && !(mask&(1<<(b-1))))continue;
                double mass=double(p[b]-p[a])/p.back();
                e+=mass*mass*g/(b-a);
                m+=mass*(double(a+b)/(2*g)-.5);
                a=b;
            }
            best=min(best,e-12*m*m);
        }
        assert(abs(path.score()-best)<1e-10);
        if(s==1)assert(abs(best-1)<1e-10);
        ++checked;
    }
    cout<<checked<<" path checks passed\n";
}
