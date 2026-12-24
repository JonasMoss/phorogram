// Exact grid minimizer of int (H-f)^2, f = 1/2 + x on [0,1], grid of G cells, n points.
// Designed for G >> n (fine grids): dynamic program over gaps between occupied cells,
// with a divide-and-conquer step (the kernel N^2/(j-i) is convex, so the argmin is monotone).
// Scaled bin cost: N^2/(j-i) - theta*N*(i+j), theta = n/G^2 (exact up to an additive constant).
// After the DP adjacent bins of exactly equal height are merged (still a minimizer).
// Diagnostics per minimizer: arithmetic of the bin heights and the tube time.
//
// usage: nearknot n G reps seed [Cstar=1] [nmaxfac=4]
// Variant of finegrid.cpp (same DP). Prints per sample m/J and, for kappa = 1,2,4,...,64,
// the share of tube cells (|D_i| <= sqrt(vW), W=Cstar*qb) within kappa*qb cells of a bin end.
// output: one line per sample, see header.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <random>
#include <algorithm>
#include <numeric>
using namespace std;
typedef long double ld;
typedef long long ll;

static int n, G; static ld theta; static ld tol;
static vector<ld> V; static vector<int> CNT, PAR;

static inline bool better(ld a, int ca, ld b, int cb){
  if(a < b - tol) return true; if(b < a - tol) return false; return ca < cb; }

// for j in [jlo,jhi] (grid points), i in [ilo,ihi], N observations in the bin
static void dc(int jlo,int jhi,int ilo,int ihi,ll N){
  if(jlo>jhi) return;
  int jm=(jlo+jhi)/2; ld best=1e300L; int bc=0, bi=ilo;
  ld N2=(ld)N*(ld)N;
  for(int i=ilo;i<=ihi && i<jm;i++){
    ld v=V[i]+N2/(ld)(jm-i)-theta*(ld)N*(ld)(i+jm); int c=CNT[i]+1;
    if(better(v,c,best,bc)){best=v;bc=c;bi=i;}
  }
  if(better(best,bc,V[jm],CNT[jm])){V[jm]=best;CNT[jm]=bc;PAR[jm]=bi;}
  dc(jlo,jm-1,ilo,bi,N); dc(jm+1,jhi,bi,ihi,N);
}

int main(int argc,char**argv){
  if(argc<5){fprintf(stderr,"usage\n");return 1;}
  n=atoi(argv[1]); G=atoi(argv[2]); int reps=atoi(argv[3]); unsigned long long seed=atoll(argv[4]);
  double Cstar=argc>5?atof(argv[5]):1.0; double nmf=argc>6?atof(argv[6]):4.0;
  theta=(ld)n/((ld)G*(ld)G); tol=1e-14L*(ld)n*(ld)n/(ld)G;
  double T=cbrt((double)n), qb=pow(n,-0.2)*pow(G,0.6), J=pow(n,4./15)*pow(G,0.2);
  double W=max(1.0,Cstar*qb); double hbase=(double)theta*W*W;
  ll Nmax=(ll)(nmf*pow(n,2./3))+20;
  printf("# n=%d G=%d theta=%.3Le qb=%.1f W=%.1f h=%.3e J=%.2f Nmax=%lld\n",n,G,theta,qb,W,hbase,J,Nmax);
  printf("rep m m/J tube near_k1 near_k2 near_k4 near_k8 near_k16 near_k32 near_k64\n");
  mt19937_64 rng(seed);
  uniform_real_distribution<double> U01(0,1);
  for(int rep=0;rep<reps;rep++){
    vector<int> cells(n);
    for(int t=0;t<n;t++){double u=U01(rng); double x=(-1+sqrt(1+8*u))/2; int c=(int)floor(x*G); if(c>=G)c=G-1; if(c<0)c=0; cells[t]=c;}
    sort(cells.begin(),cells.end());
    vector<int> oc; vector<ll> cnt;
    for(int t=0;t<n;t++){ if(oc.empty()||oc.back()!=cells[t]){oc.push_back(cells[t]);cnt.push_back(1);} else cnt.back()++; }
    int M=oc.size(); vector<ll> cum(M+1,0); for(int a=0;a<M;a++)cum[a+1]=cum[a]+cnt[a];
    // gap a: grid points lo[a]..hi[a]
    vector<int> lo(M+1),hi(M+1); lo[0]=0;hi[0]=oc[0];
    for(int a=1;a<M;a++){lo[a]=oc[a-1]+1;hi[a]=oc[a];} lo[M]=oc[M-1]+1;hi[M]=G;
    V.assign(G+1,1e300L); CNT.assign(G+1,0); PAR.assign(G+1,-1);
    for(int p=lo[0];p<=hi[0];p++){V[p]=0;CNT[p]=0;PAR[p]=0;}
    for(int g=1;g<=M;g++){
      for(int h=g-1;h>=0;h--){ ll N=cum[g]-cum[h]; if(N>Nmax)break; dc(lo[g],hi[g],lo[h],hi[h],N); }
      // empty extension inside gap g
      for(int p=lo[g]+1;p<=hi[g];p++) if(better(V[p-1],CNT[p-1],V[p],CNT[p])){V[p]=V[p-1];CNT[p]=CNT[p-1];PAR[p]=p-1;}
    }
    if(argc>7 && atoi(argv[7])==1){
      vector<ll> cc(G+1,0); for(int t=0;t<n;t++) cc[cells[t]+1]++; for(int x=1;x<=G;x++) cc[x]+=cc[x-1];
      vector<ld> B(G+1,1e300L); vector<int> BC(G+1,0); B[0]=0;
      for(int j=1;j<=G;j++) for(int i=0;i<j;i++){ ll N=cc[j]-cc[i]; ld v=B[i]+(N? (ld)N*N/(ld)(j-i)-theta*(ld)N*(ld)(i+j):0); int c=BC[i]+(N>0); if(better(v,c,B[j],BC[j])){B[j]=v;BC[j]=c;} }
      fprintf(stderr,"check rep %d: dc %.15Le (%d)  brute %.15Le (%d)\n",rep,V[G],CNT[G],B[G],BC[G]);
    }
    // reconstruct knots
    vector<int> kn; int p=G; while(p>0){kn.push_back(p); int q=PAR[p]; if(q<0){fprintf(stderr,"bad parent\n");return 2;} p=q;} kn.push_back(0);
    reverse(kn.begin(),kn.end());
    // counts per bin
    auto countUpTo=[&](int x)->ll{ // observations in cells < x
      int a=lower_bound(oc.begin(),oc.end(),x)-oc.begin(); return cum[a]; };
    vector<int> L,R; vector<ll> K;
    for(size_t b=0;b+1<kn.size();b++){ if(kn[b+1]==kn[b]) continue; L.push_back(kn[b]);R.push_back(kn[b+1]);K.push_back(countUpTo(kn[b+1])-countUpTo(kn[b])); }
    // merge equal heights
    vector<int> L2,R2; vector<ll> K2;
    for(size_t b=0;b<L.size();b++){
      if(!L2.empty()){ ll q1=R2.back()-L2.back(), q2=R[b]-L[b];
        if((__int128)K2.back()*q2==(__int128)K[b]*q1){R2.back()=R[b];K2.back()+=K[b];continue;} }
      L2.push_back(L[b]);R2.push_back(R[b]);K2.push_back(K[b]);
    }
    int m=0; ll maxN=0; for(size_t b=0;b<K2.size();b++){ if(K2[b]>0)m++; maxN=max(maxN,K2[b]); }
    // diagnostics
    double near[7]={0,0,0,0,0,0,0};
    ll viol=0; double tube=0,dead=0,nulldead=0,badtube=0,prottube=0; int badbins=0,protbins=0,occ=0;
    vector<int> cellcount; // per cell count within bin
    for(size_t b=0;b<L2.size();b++){
      ll k=K2[b]; if(k==0) continue; occ++;
      int a=L2[b], c=R2[b]; ll q=c-a; ld v=(ld)k/(ld)q;
      // counts per cell
      cellcount.assign(q,0);
      int ia=lower_bound(oc.begin(),oc.end(),a)-oc.begin();
      for(int t=ia;t<M && oc[t]<c;t++) cellcount[oc[t]-a]+=cnt[t];
      vector<int> dang(q+1,0), ndang(q+1,0); // prefix sums over i'=1..q-1
      ld vnull=v*(1+(2*U01(rng)-1)/T);
      ll Ui=0; vector<ld> D(q+1,0);
      bool anyd=false;
      for(ll i=1;i<q;i++){
        Ui+=cellcount[i-1];
        ld strip=theta*(ld)i*(ld)(q-i);
        ll rmod=(k*i)%q; // {v i} = rmod/q
        int d=(rmod>0 && (ld)rmod/(ld)q < strip)?1:0; if(d)anyd=true;
        ld fr=vnull*(ld)i - floorl(vnull*(ld)i); int nd=(fr>0 && fr<strip)?1:0;
        dang[i]=dang[i-1]+d; ndang[i]=ndang[i-1]+nd;
        ll num=k*i-q*Ui; // q*(v i - U_i)
        if(num>0 && (ld)num < strip*(ld)q) viol++;
        D[i]=(ld)num/(ld)q;
      }
      dang[q]=dang[q-1]; ndang[q]=ndang[q-1];
      if(!anyd)protbins++;
      // D2-bad flag for base h
      bool bad=false; { double hb=hbase; if(hb<0.25){ int rmax=(int)(4/hb); for(int r=1;r<=rmax && !bad;r++){ ld vr=v*r; ll pp=llroundl(vr); if(pp>=1 && fabsl(vr-pp)<32.0L/((ld)r*hb*W)) bad=true; } } }
      if(bad)badbins++;
      ld tc=sqrtl(v*(ld)W); int Wi=(int)W; ll half=q/2;
      for(ll i=1;i<q;i++){ if(fabsl(D[i])>tc) continue; ll dd=min(i,q-i); for(int e=0;e<7;e++) if(dd<=(double)(1<<e)*qb) near[e]+=1; }
      for(ll i=1;i<q;i++){
        if(fabsl(D[i])>tc) continue;
        tube+=1; if(bad)badtube+=1; if(!anyd)prottube+=1;
        int has, nhas;
        if(i<=half){ ll e=min(i+(ll)Wi,half); if(e<=i){has=0;nhas=0;} else {has=dang[e]-dang[i]; nhas=ndang[e]-ndang[i];} }
        else { ll s=max(i-(ll)Wi,half); if(s>=i){has=0;nhas=0;} else {has=dang[i-1]-dang[s-1>=0?s-1:0]; nhas=ndang[i-1]-ndang[s-1>=0?s-1:0];} }
        if(has==0)dead+=1; if(nhas==0)nulldead+=1;
      }
    }
    printf("%d %d %.4f %.0f",rep,m,m/J,tube); for(int e=0;e<7;e++) printf(" %.4f",near[e]/max(1.0,tube)); printf("\n"); fflush(stdout);
  }
}
