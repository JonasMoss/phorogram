// Reuse both the block selector and the global grid shortest path.
#define main original_block_study
#include "../block_counts.cpp"
#undef main

extern "C" void paired(int* G, int* tr, int* full, double* targets,
                       double* norm, double* out) {
    const int g=*G;
    Cuts train(tr,tr+g+1), all(full,full+g+1);
    Vec valid(g+1), F(targets,targets+g+1);
    for(int i=0;i<=g;i++)
        valid[i]=double(all[i]-train[i])/(all.back()-train.back());
    auto equal=select_fit(train,valid,false), warp=select_fit(train,valid,true);
    auto loss=[&](const Cuts& cuts){ return *norm+contrast(cuts,all,F); };
    out[0]=loss(equal.cuts);
    out[1]=loss(warp.cuts);
    out[2]=warp.score<equal.score ? out[1] : out[0];
    for(int i=0;i<4;++i){
        Vec pilot(targets+i*(g+1),targets+(i+1)*(g+1));
        out[i+3]=loss(fit(all,{0,g},&pilot));
    }
}
