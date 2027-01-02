// The game of ../../notes/string-optimality.md, section 4: Bayes risk per unit of length against random increasing staircases.
// The steps (length d, then a jump j) are independent pairs with any joint law p(d,j). Lengths are d/M, jumps are j*D.
// Local model dY = g dt + dW. The posterior of g is exact (jumps on the mesh 1/M are a valid prior).
// Any estimator: mean posterior variance. Any histogram of the data: plus the squared distance from the posterior mean to the
// closest one, whose cuts are the places where Y - int(posterior mean) is largest and smallest in each of Q cells per unit.
// Usage: game prior.txt seed runs T Q [records.bin]. prior.txt: M D A J, then A rows of J weights (d = 1..A, j = 1..J).
// Output per run: any, histogram, string, rise, length, then the true losses of the posterior mean and of the histogram,
// which must agree in mean with the first two. Divide losses per length by slope^{2/3} to compare with the constants.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <random>
#include <algorithm>
using namespace std; typedef vector<double> V; typedef vector<float> F;
int main(int c, char** v){
  FILE* fp=fopen(v[1],"r"); int M,A,J; double D; if(fscanf(fp,"%d %lf %d %d",&M,&D,&A,&J)!=4) return 1;
  F p(A*J); double tot=0; for(auto& x:p){ if(fscanf(fp,"%f",&x)!=1) return 1; tot+=x; } for(auto& x:p) x/=tot; fclose(fp);
  int seed=atoi(v[2]), runs=atoi(v[3]), T=atoi(v[4]), Q=atoi(v[5]); const int FINE=2048, W=int(6.5/D+.5), NL=2*W+1; const double EDGE=15;
  F S(A+1); for(int a=A-1;a>=0;a--){ S[a]=S[a+1]; for(int j=0;j<J;j++) S[a]+=p[a*J+j]; }
  F pt(A*J); for(int a=0;a<A;a++) for(int j=0;j<J;j++) pt[j*A+a]=p[a*J+j];
  discrete_distribution<int> draw(p.begin(),p.end()); int n=T*M, sub=FINE/M; V out(runs*7); vector<V> rec(runs);
  #pragma omp parallel for schedule(dynamic)
  for(int run=0;run<runs;run++){
    mt19937_64 rng(seed*100003ull+run); normal_distribution<double> N01; auto dr=draw;
    vector<int> K(n+1), gs, gd, gj; for(int t=0,k=0;t<n;){ int x=dr(rng), d=x/J+1, j=x%J+1; gs.push_back(t); gd.push_back(d); gj.push_back(j);
      for(int i=0;i<d&&t<n;i++) K[t++]=k; k+=j; }
    vector<double> Y(n*sub+1); for(int t=0;t<n;t++) for(int i=0;i<sub;i++) Y[t*sub+i+1]=Y[t*sub+i]+K[t]*D/FINE+N01(rng)/sqrt(FINE);
    // emissions relative to the true level: state l means level K[t]-W+l
    vector<F> al(n, F(NL*A)); F em(n*NL); for(int t=0;t<n;t++){ double y=(Y[(t+1)*sub]-Y[t*sub])*M; for(int l=0;l<NL;l++){ double e=y-(K[t]-W+l)*D; em[t*NL+l]=-e*e/2/M; }
      float mx=*max_element(&em[t*NL],&em[t*NL]+NL); for(int l=0;l<NL;l++) em[t*NL+l]=exp(em[t*NL+l]-mx); }
    al[0][W*A]=1;
    for(int t=1;t<n;t++){ F &a=al[t], &b=al[t-1]; int sh=K[t]-K[t-1]; double z=0;   // level l at t is l+sh at t-1
      for(int l=0;l<NL;l++){ int q=l+sh; float* x=&a[l*A]; float e=em[t*NL+l]; if(q<NL){ const float* y=&b[q*A]; for(int i=1;i<A;i++) x[i]=y[i-1]*e; }
        float s=0; for(int j=0;j<J;j++){ int r=q-j-1; if(r<0||r>=NL) continue; const float *y=&b[r*A], *w=&pt[j*A]; float u=0;
          #pragma omp simd reduction(+:u)
          for(int i=0;i<A;i++) u+=y[i]*w[i]; s+=u; }
        x[0]=s*e; for(int i=0;i<A;i++) z+=x[i]; }
      float iz=1/z; for(auto& x:a) x*=iz; }
    F be(NL*A), bn(NL*A); for(int l=0;l<NL;l++) for(int i=0;i<A;i++) be[l*A+i]=S[i];
    V m(n), var(n);
    for(int t=n-1;t>=0;t--){ double z=0,m1=0,m2=0; for(int l=0;l<NL;l++){ float u=0; const float *x=&al[t][l*A], *y=&be[l*A];
        #pragma omp simd reduction(+:u)
        for(int i=0;i<A;i++) u+=x[i]*y[i]; double g=(l-W)*D; z+=u; m1+=u*g; m2+=u*g*g; }
      m1/=z; m2/=z; m[t]=K[t]*D+m1; var[t]=m2-m1*m1; if(!t) break;
      int sh=K[t]-K[t-1]; double mx=0; fill(bn.begin(),bn.end(),0.f);     // level q at t-1 is q-sh at t
      for(int q=0;q<NL;q++){ float* x=&bn[q*A]; int l=q-sh; if(l>=0&&l<NL){ float e=em[t*NL+l]; const float* y=&be[l*A]; for(int i=0;i+1<A;i++) x[i]=e*y[i+1]; }
        for(int j=0;j<J;j++){ int r=l+j+1; if(r<0||r>=NL) continue; float e=em[t*NL+r]*be[r*A]; const float* w=&pt[j*A]; for(int i=0;i<A;i++) x[i]+=e*w[i]; }
        for(int i=0;i<A;i++) mx=max(mx,(double)x[i]); }
      float iz=1/mx; for(auto& x:bn) x*=iz; swap(be,bn); }
    if(getenv("ORACLE")) for(int t=0;t<n;t++){ m[t]=K[t]*D; var[t]=0; }   // then column 2 is the best partition for g, on the same data
    // integrals of the posterior mean, and the allowed cuts
    int nf=n*sub, cell=FINE/Q; auto I1=[&](const V& P,const V& f,int i){ int t=i/sub; return P[t]+(t<n?f[t]*(i-t*sub)/FINE:0.); };
    V P1(n+1), P2(n+1), sq(n), g(n); for(int t=0;t<n;t++){ sq[t]=m[t]*m[t]; g[t]=K[t]*D; P1[t+1]=P1[t]+m[t]/M; P2[t+1]=P2[t]+sq[t]/M; }
    vector<int> cu{0}; for(int q=0;q<nf/cell;q++){ int lo=0,hi=0; double L=1e300,H=-1e300; for(int i=q*cell+1;i<=(q+1)*cell;i++){ double z=Y[i]-I1(P1,m,i); if(z<L){L=z;lo=i;} if(z>H){H=z;hi=i;} }
      cu.push_back(min(lo,hi)); if(lo!=hi) cu.push_back(max(lo,hi)); } if(cu.back()!=nf) cu.push_back(nf);
    int R=cu.size(); V x(R),y(R),a(R),b(R),co(R,1e300); vector<int> from(R); for(int i=0;i<R;i++){ x[i]=double(cu[i])/FINE; y[i]=Y[cu[i]]; a[i]=I1(P1,m,cu[i]); b[i]=I1(P2,sq,cu[i]); }
    co[0]=0; const int B=2*Q*9; V tmp(B+1);
    for(int i=1;i<R;i++){ int s=max(0,i-B); double xi=x[i],yi=y[i],ai=a[i],bi=b[i]; double *xx=&x[s],*yy=&y[s],*aa=&a[s],*bb=&b[s],*cc=&co[s],*tt=&tmp[0]; int k=i-s;
      #pragma omp simd
      for(int j=0;j<k;j++){ double h=(yi-yy[j])/(xi-xx[j]); tt[j]=cc[j]+(yi-yy[j])*h-2*h*(ai-aa[j])+bi-bb[j]; }
      int o=min_element(tt,tt+k)-tt; co[i]=tt[o]; from[i]=s+o; }
    // losses in the middle
    int t0=EDGE*M, t1=n-t0; V dH(n), dS(n); double any=0; for(int t=t0;t<t1;t++) any+=var[t]/M;
    auto add=[&](V& d,const V& f,int i,int k,double h){ for(int q=i;q<k;){ int t=q/sub, e=min(k,(t+1)*sub); d[t]+=(h-f[t])*(h-f[t])*(e-q)/FINE; q=e; } };
    for(int i=R-1;i>0;i=from[i]) add(dH,m,cu[from[i]],cu[i],(y[i]-y[from[i]])/(x[i]-x[from[i]]));
    vector<int> h; for(int i=0;i<=nf;i++){ while(h.size()>1){ int u=h[h.size()-2],w=h.back(); if((Y[w]-Y[u])*(i-w)>=(Y[i]-Y[w])*(w-u)) h.pop_back(); else break; } h.push_back(i); }
    for(size_t i=1;i<h.size();i++) add(dS,g,h[i-1],h[i],(Y[h[i]]-Y[h[i-1]])*FINE/(h[i]-h[i-1]));
    double hh=any,ss=0; for(int t=t0;t<t1;t++){ hh+=dH[t]; ss+=dS[t]; }
    double ra=0; for(int t=t0;t<t1;t++) ra+=(m[t]-g[t])*(m[t]-g[t])/M; V dT(n); for(int i=R-1;i>0;i=from[i]) add(dT,g,cu[from[i]],cu[i],(y[i]-y[from[i]])/(x[i]-x[from[i]])); double rh=0; for(int t=t0;t<t1;t++) rh+=dT[t];
    double* o=&out[run*7]; o[5]=ra; o[6]=rh; o[0]=any; o[1]=hh; o[2]=ss; o[3]=(K[t1]-K[t0])*D; o[4]=(t1-t0)/double(M);
    if(c>6) for(size_t i=0;i<gs.size();i++) if(gs[i]>=t0&&gs[i]+gd[i]<=t1){ double l=0,k=0; for(int t=gs[i];t<gs[i]+gd[i];t++){ l+=dH[t]+var[t]/M; k+=dS[t]; }
      double q[5]={double(run),double(gd[i]),double(gj[i]),l,k}; rec[run].insert(rec[run].end(),q,q+5); }
  }
  if(c>6){ FILE* f=fopen(v[6],"wb"); for(auto& r:rec) fwrite(r.data(),8,r.size(),f); fclose(f); }
  for(int r=0;r<runs;r++) { double* o=&out[r*7]; printf("%.5f %.5f %.5f %.5f %.1f %.5f %.5f\n",o[0],o[1],o[2],o[3],o[4],o[5],o[6]); }
}
