// Limit problem of ratio-one.md. Environment: Poisson points (l,z), intensity 1, on 0<l<L,
// |z|<=A(l+3)^{1.5}; tau = inverse local time of Brownian motion (stable 1/2, tau_l = l^2/N^2).
// Reduced cost of a chain from (0,x): sum (dt^3)/12 + dz^2/dt + beta - sum(increments of tau between
// consecutive points)^3/12, free right end. Exact DP up to the pruning cap C (transition cost).
// usage: limit L A reps seed cap mode Jmax  mode 0: slots = prices; mode 1: slots = starting points, beta=0
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <deque>
#include <algorithm>
#include <random>
using namespace std;
const int B=16;
struct Slab{ double lead; double T,ex; double dmax; vector<double> z,b,eb; vector<double> V; vector<int> N; vector<float> M; }; // sorted by z
int main(int argc,char**argv){
  double L=atof(argv[1]),A=atof(argv[2]); int reps=atoi(argv[3]); long seed=atol(argv[4]); double cap=atof(argv[5]); int mode=atoi(argv[6]);
  double Jm=atof(argv[7]); bool brute=argc>8;
  double beta[B],x0[B];
  double bl[B]={0,.0125,.025,.05,.1,.2,.4,.8,-.0125,-.025,-.05,-.1,-.2,-.4,-.8,0};
  for(int s=0;s<B;s++){beta[s]=mode?0:bl[s]; x0[s]=0;}
  if(mode){ double r=pow(L,1.5); double xs[B]={0,1,2,4,8,16,.05*r,.1*r,.2*r,.3*r,.4*r,.5*r,.6*r,.7*r,.8*r,1.0*r}; for(int s=0;s<B;s++)x0[s]=xs[s]; }
  int K=(int)round(log2(L)); // checkpoints L/2^j
  const int NM=7; // first knot after L/4,L/2,3L/4: ids 0-2; bins and cost up to the knots after L/4, 3L/4: 3,4 and 5,6
  for(int rep=0;rep<reps;rep++){
    mt19937_64 g(seed+rep); exponential_distribution<double> ed(1); normal_distribution<double> nd; uniform_real_distribution<double> ud(-1,1);
    deque<Slab> Q; double l=0; int id=0; double offset=0; // sum increments^3/12
    // first slab: start points
    { Slab S; S.lead=0;S.T=0;S.ex=0;S.dmax=0; vector<int> o(B); for(int s=0;s<B;s++)o[s]=s; sort(o.begin(),o.end(),[&](int a,int b){return x0[a]<x0[b];});
      for(int k=0;k<B;k++){int s=o[k]; S.z.push_back(x0[s]);S.b.push_back(0);S.eb.push_back(0); for(int r=0;r<B;r++){S.V.push_back(r==s?0:1e18);S.N.push_back(0);} for(int r=0;r<B*NM;r++)S.M.push_back(-1);} Q.push_back(S);}
    if(mode==0){ // all slots start at 0
      for(auto&v:Q[0].V)v=1e18; for(int s=0;s<B;s++)Q[0].V[s]=0; }
    int ck=K-0; double nextck=L/pow(2,6); 
    double pend=0; // carried increment
    double fbest[B]; int fN[B]; double fM[B*NM];
    double curl=0;
    while(nextck<=L*1.0001){
      for(int s=0;s<B;s++)fbest[s]=1e18;
      while(l<nextck){
        // build slab
        double W=A*pow(L,1.5)+(mode?x0[B-1]:0);
        Slab S; vector<double> z,b,eb,lz; double lead=-1,t=0,e=0,dm=0; double lstart=l;
        while(true){ double dl=ed(g)/(2*W); 
          double n=nd(g); double inc=(dl/n)*(dl/n); while(inc>Jm){n=nd(g);inc=(dl/n)*(dl/n);}
          if(z.empty()&&pend==0){ l+=dl; lead=inc; }
          else if(z.empty()){ lead=pend; pend=0; l+=dl*0; // point already placed at end of big gap
            z.push_back(W*ud(g)); b.push_back(0); eb.push_back(0); lz.push_back(l); 
            l+=dl; if(inc>1){pend=inc;break;} if(l>=nextck||l-lstart>.25){ pend=inc; break;} 
            e+=3*t*inc*(t+inc); t+=inc; dm=max(dm,inc); z.push_back(W*ud(g)); b.push_back(t); eb.push_back(e); lz.push_back(l); continue; }
          else { l+=dl; if(inc>1||l>=nextck||l-lstart>.25){ pend=inc; break; }
            e+=3*t*inc*(t+inc); t+=inc; dm=max(dm,inc); z.push_back(W*ud(g)); b.push_back(t); eb.push_back(e); lz.push_back(l); continue; }
          z.push_back(W*ud(g)); b.push_back(0); eb.push_back(0); lz.push_back(l);
        }
        int n=z.size(); vector<int> o(n),pos(n); for(int i=0;i<n;i++)o[i]=i; sort(o.begin(),o.end(),[&](int a,int c){return z[a]<z[c];});
        for(int i=0;i<n;i++)pos[o[i]]=i;
        S.lead=lead;S.T=t;S.ex=e;S.dmax=dm; S.z.resize(n);S.b.resize(n);S.eb.resize(n);
        for(int i=0;i<n;i++){S.z[i]=z[o[i]];S.b[i]=b[o[i]];S.eb[i]=eb[o[i]];}
        S.V.assign(n*B,1e18);S.N.assign(n*B,0);S.M.assign(n*B*NM,-1);
        // DP in l order
        int maxback=0;
        for(int j=0;j<n;j++){ int p=pos[j]; double zj=z[j];
          double best[B]; const double*src[B]; for(int s=0;s<B;s++)best[s]=1e18;
          int bn[B]; const float* bm[B]; for(int s=0;s<B;s++)bm[s]=nullptr;
          auto tr=[&](Slab&P,int i,double T,double ex){ double d=zj-P.z[i]; double c=ex/12+d*d/T; if(!brute&&c>1e17)return; const double*v=&P.V[i*B]; const int*nn=&P.N[i*B];
            for(int s=0;s<B;s++){ double w=v[s]+c+beta[s]; if(w<best[s]){best[s]=w;bn[s]=nn[s]+1;bm[s]=&P.M[i*B*NM];} } };
          // same slab
          { double C=cap; double r=sqrt(C*b[j]); if(brute)r=1e18;
            for(int q=p-1;q>=0&&zj-S.z[q]<=r;q--) if(S.b[q]<b[j]){ double T=b[j]-S.b[q]; tr(S,q,T,max(0.,eb[j]-S.eb[q]-3*S.b[q]*T*b[j])); }
            for(int q=p+1;q<n&&S.z[q]-zj<=r;q++) if(S.b[q]<b[j]){ double T=b[j]-S.b[q]; tr(S,q,T,max(0.,eb[j]-S.eb[q]-3*S.b[q]*T*b[j])); } }
          // earlier slabs; (T,ex) from last point of slab P to j
          double T=b[j]+lead, ex=eb[j]+3*b[j]*lead*T, dmx=max(dm,lead);
          for(int k=(int)Q.size()-1;k>=0;k--){ Slab&P=Q[k];
            double C=cap*(1+sqrt(dmx));
            if(!brute&&ex/12>C)break; maxback=max(maxback,(int)Q.size()-k);
            double r=sqrt(C*(T+P.T)); if(brute)r=1e18;
            int q=lower_bound(P.z.begin(),P.z.end(),zj-r)-P.z.begin(); int nz=P.z.size();
            for(;q<nz&&P.z[q]<=zj+r;q++){ double a=P.T-P.b[q]; double ea=max(0.,P.ex-P.eb[q]-3*P.b[q]*a*P.T); double TT=T+a; tr(P,q,TT,ex+ea+3*T*a*TT); }
            // extend through P and its lead
            double T1=T+P.T; ex=ex+P.ex+3*T*P.T*T1; T=T1; double T2=T+P.lead; ex=ex+3*T*P.lead*T2; T=T2; dmx=max(dmx,max(P.dmax,P.lead));
          }
          for(int s=0;s<B;s++){ S.V[p*B+s]=best[s]; S.N[p*B+s]=bn[s]; if(best[s]<1e17){ const float*o=bm[s]+s*NM; float*w=&S.M[(p*B+s)*NM]; for(int m=0;m<NM;m++)w[m]=o[m]; for(int m=0;m<3;m++) if(o[m]<0&&lz[j]>=L*(m+1)/4){ w[m]=(id+j)%16000000; if(m!=1){ w[3+m/2]=bn[s]; w[5+m/2]=best[s]; } } } }
        }
        id+=n;
        // free end: min over points in last part
        if(nextck-l<.5) for(int i=0;i<n;i++)for(int s=0;s<B;s++) if(S.V[i*B+s]<fbest[s]) {fbest[s]=S.V[i*B+s];}
        Q.push_back(move(S)); if(Q.size()>400&&!brute)Q.pop_front();
      }
      // end: minimal V among points in the last slab(s) with l close to nextck: use the last slab having n points
      { for(int s=0;s<B;s++)fbest[s]=1e18; Slab&P=Q.back(); double zend[B]; int n=P.z.size();
        // terminal cost: chain must reach the end time of the last slab: ex-cost of the rest, straight on
        for(int k=(int)Q.size()-1;k>=max(0,(int)Q.size()-400);k--){ static double T,ex; if(k==(int)Q.size()-1){T=0;ex=0;} Slab&R=Q[k];
          for(size_t i=0;i<R.z.size();i++){ double a=R.T-R.b[i]; double ea=max(0.,R.ex-R.eb[i]-3*R.b[i]*a*R.T); double e2=(ex+ea+3*T*a*(T+a))/12;
            for(int s=0;s<B;s++){ double w=R.V[i*B+s]+e2; if(w<fbest[s]){fbest[s]=w;fN[s]=R.N[i*B+s];zend[s]=R.z[i];for(int m=0;m<NM;m++)fM[s*NM+m]=R.M[(i*B+s)*NM+m];} } }
          double T1=T+R.T; ex=ex+R.ex+3*T*R.T*T1; T=T1; double T2=T+R.lead; ex=ex+3*T*R.lead*T2; T=T2; if(ex/12>cap*(4+4*sqrt(T)))break; }
        printf("%g %d %.4f",nextck,rep,zend[0]); for(int s=0;s<B;s++)printf(" %.9g %d",fbest[s],fN[s]);
        if(nextck>=L*.999){ for(int m=0;m<NM;m++)for(int s=0;s<B;s++)printf(" %.7g",fM[s*NM+m]); }
        printf("\n"); fflush(stdout); }
      nextck*=2; if(nextck>L&&nextck<L*1.5)nextck=L; 
    }
  }
}
