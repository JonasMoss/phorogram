#define main original_block_study
#include "../block_counts.cpp"
#undef main

// On a block with q cells use z=(i+1/2)/q-1/2.  Estimate the
// coefficient of z by half-count contrast or least squares.
struct Model { Vec heights; double cv=INFINITY; int k=0; };
Model model(const Cuts &p,int k,int method){
    int g=p.size()-1,q=g/k,n=p.back();
    double D=(1-1./(q*q))/12, norm=0,dot=0,trace=0;
    Model m{Vec(g),0,k};
    for(int a=0;a<g;a+=q){
        double N=p[a+q]-p[a],S=0;
        for(int j=0;j<q;j++){
            double z=(j+.5)/q-.5;
            double r=method==0 ? (j<q/2?-4.:4.) : z/D;
            if(method==2)r=0; // constant model with k=1
            int c=p[a+j+1]-p[a+j];
            S+=c*r;
            trace+=c*k*(1+z*r);
        }
        double h=double(k)*N/n,s=k*S/n;
        norm+=(h*h+D*s*s)/k;
        for(int j=0;j<q;j++){
            double y=h+s*((j+.5)/q-.5);
            m.heights[a+j]=y;
            dot+=(p[a+j+1]-p[a+j])*y;
        }
    }
    m.cv=norm-2*(dot-trace/n)/(n-1);
    return m;
}
extern "C" void variants(int* G,int* full,double* truth,double* norm,double* ans){
    int g=*G;
    Cuts p(full,full+g+1);
    Vec F(truth,truth+g+1);
    auto loss=[&](const Cuts &c){return *norm+contrast(c,p,F);};
    ans[0]=loss(fit(p,{0,g},&F));
    for(int method=0;method<2;++method){
        Model best=model(p,1,2);
        for(int k=1;k<=g/2;k*=2){
            Model cand=model(p,k,method);
            if(cand.cv<best.cv) best=cand;
        }
        Vec target(g+1);
        for(int i=0;i<g;i++)target[i+1]=target[i]+best.heights[i]/g;
        Cuts edges;
        for(int i=0;i<=g;i+=g/best.k)edges.push_back(i);
        ans[1+3*method]=loss(fit(p,edges,&target));
        ans[2+3*method]=loss(fit(p,{0,g},&target));
        ans[3+3*method]=best.k;
    }
}
extern "C" void checkcv(int* G,int* p,int* k,int* method,double* ans){
    ans[0]=model(Cuts(p,p+*G+1),*k,*method).cv;
}
