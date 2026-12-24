// One cross-validation over several families of pilots, then the histogram closest to the chosen pilot.
// Families as in lean/SharpRisk/{FivePilots,AnySeries}.lean. All scores are exact leave-one-out least squares scores.
// gcc -O3 -march=native -o pools pools.c -lm;  ./pools density n reps seed   |   ./pools check   |   ./pools time
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
#include <time.h>
#define NT 65536
#define MAXK 1600
static uint64_t st;
static double unif(void){ uint64_t z=(st+=0x9E3779B97F4A7C15ULL); z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL; z=(z^(z>>27))*0x94D049BB133111EBULL; z^=z>>31; return ((z>>11)+.5)/9007199254740992.0; }
static double sq(double x){ return x*x; }
static double nor(double x,double m,double s){ return exp(-.5*sq((x-m)/s))/(s*sqrt(2*M_PI)); }
static double *vec(long n){ return calloc(n,sizeof(double)); }

// ---- densities: the feature sits at a random place in every sample (parameters a, b uniform on [0,1])
static double dens(const char*d,double x,double a,double b){
  if(!strncmp(d,"shift",5)) return 1+.7*cos(8*M_PI*(x-atoi(d+5)/32.0));          // the example of issue 6, fixed shift
  if(!strcmp(d,"wave"))  return 1+.7*cos(8*M_PI*(x-a));
  if(!strcmp(d,"chirp")) return 1+.7*cos(2*M_PI*((1.5+b)*x+2*x*x+a));            // waves that get shorter
  if(!strcmp(d,"bump"))  return .6+.4*nor(x,.2+.6*a,.04);
  if(!strcmp(d,"two"))   return .1+.5*nor(x,.1+.3*a,.03)+.4*nor(x,.6+.3*b,.1);
  if(!strcmp(d,"tent"))  { double c=.1+.8*a; return .2+1.6*(x<c?x/c:(1-x)/(1-c)); }
  if(!strcmp(d,"step"))  return .3+1/(1+exp(-(x-.2-.6*a)/.02));
  if(!strcmp(d,"expo"))  return exp(-(2+4*a)*x);
  if(!strcmp(d,"beta"))  return x*pow(1-x,2+2*a);
  fprintf(stderr,"density?\n"); exit(1); }
static double T[NT+1], norm2;                    // distribution function and integral of f^2, f constant on cells of width 1/NT
static void setup(const char*d){ double a=unif(),b=unif(),s=0,s2=0; T[0]=0; for(int i=0;i<NT;i++){ double v=dens(d,(i+.5)/NT,a,b); s+=v; s2+=v*v; T[i+1]=s; } for(int i=0;i<=NT;i++) T[i]/=s; norm2=s2/NT/sq(s/NT); }
static double cdf(double x){ double t=x*NT; int i=t; if(i>=NT) return 1; return T[i]+(t-i)*(T[i+1]-T[i]); }
static double draw(void){ double u=unif(); int l=0,h=NT; while(h-l>1){ int m=(l+h)/2; if(T[m]<=u) l=m; else h=m; } double x=(l+(u-T[l])/(T[h]-T[l]))/NT; return x<1?x:1-1e-16; }

// ---- pilots
typedef struct { int fam,J; double h,cv; double *c; int K; } Pilot;    // fam 0 spline 1 cosine 2 legendre 3 regular 4 gauss 5 bernstein
static int n; static double *X;
static double A[MAXK+1],D[MAXK+1],LA[MAXK+1],LD[MAXK+1];               // means of e_k(X) and e_k(X)^2
static void moments(int K){ memset(A,0,sizeof A); memset(D,0,sizeof D); 
  for(int i=0;i<n;i++){ double z=cos(M_PI*X[i]),a=1,b=z; for(int k=1;k<=K;k++){ A[k]+=b; D[k]+=b*b; double u=2*z*b-a; a=b; b=u; } }
  for(int k=0;k<=K;k++){ A[k]*=sqrt(2)/n; D[k]*=2.0/n; } }
static void lmoments(int K){ memset(LA,0,sizeof LA); memset(LD,0,sizeof LD); double r[MAXK+2],q[MAXK+2]; for(int k=1;k<=K;k++){ r[k]=(2*k+1.0)/(k+1); q[k]=k/(k+1.0); }
  for(int i=0;i<n;i++){ double t=2*X[i]-1,a=1,b=t; for(int k=1;k<=K;k++){ LA[k]+=b; LD[k]+=b*b; double u=r[k]*t*b-q[k]*a; a=b; b=u; } }
  for(int k=1;k<=K;k++){ LA[k]*=sqrt(2*k+1)/n; LD[k]*=(2*k+1.0)/n; } }
static double score(double in,double cross,double diag){ return in-2*(n*cross-diag)/(n-1.0); }   // int g^2 - 2/(n(n-1)) (n^2 cross - n diag)
static Pilot series(int fam,int J,double h){ Pilot p={fam,J,h,0,0,fam==4?(int)ceil(9/(M_PI*h)):J}; double*a=fam==2?LA:A,*d=fam==2?LD:D,in=1,cr=1,di=1; p.c=vec(p.K+1);
  for(int k=1;k<=p.K;k++){ double w=fam==4?exp(-.5*sq(M_PI*k*h)):1; in+=sq(w*a[k]); cr+=w*sq(a[k]); di+=w*d[k]; p.c[k]=w*a[k]; } p.cv=score(in,cr,di); return p; }
static Pilot regular(int J){ Pilot p={3,J,0,0,vec(J+1),J}; for(int i=0;i<n;i++) p.c[(int)(X[i]*J)+1]+=1.0/n; double in=0; for(int j=1;j<=J;j++){ in+=J*sq(p.c[j]); } for(int j=1;j<=J;j++) p.c[j]+=p.c[j-1]; p.cv=score(in,in,J); return p; }
static Pilot spline(int J){ Pilot p={0,J,0,0,vec(J+1),J}; int m=J+1; double*r=vec(m),*sd=vec(m),*so=vec(m),*iv=vec(m),*d=vec(m);   // least squares on hats, mass matrix tridiagonal
  for(int i=0;i<n;i++){ double t=X[i]*J; int k=t; double u=t-k; r[k]+=1-u; r[k+1]+=u; sd[k]+=sq(1-u); sd[k+1]+=u*u; so[k]+=u*(1-u); }
  double*v=p.c; iv[0]=.5; v[0]=.5*r[0]; for(int i=1;i<=J;i++){ iv[i]=1/((i==J?2:4)-iv[i-1]); v[i]=(r[i]-v[i-1])*iv[i]; }
  d[J]=iv[J]; for(int i=J-1;i>=0;i--){ v[i]-=iv[i]*v[i+1]; d[i]=iv[i]*(1+iv[i]*d[i+1]); }        // d: diagonal of the inverse, -iv[i]d[i+1]: next to it
  double in=0,di=0; for(int i=0;i<=J;i++){ v[i]*=6.0*J/n; in+=v[i]*r[i]/n; di+=6.0*J*sd[i]*d[i]; if(i<J) di-=12.0*J*so[i]*iv[i]*d[i+1]; }
  p.cv=score(in,in,di/n); free(r);free(sd);free(so);free(iv);free(d); return p; }
static double lf[40000];
static double lpmf(int N,int k,double lx,double ly){ return lf[N]-lf[k]-lf[N-k]+k*lx+(N-k)*ly; }
typedef struct { int m,W; double*g; } Gram; static Gram gr[64]; static int ngr=0;
static Gram* gram(int m){ for(int i=0;i<ngr;i++) if(gr[i].m==m) return gr+i; Gram*g=gr+ngr++; g->m=m; g->W=ceil(6*sqrt(m)); if(g->W>m-1) g->W=m-1; g->g=vec((long)m*(g->W+1));
  for(int i=0;i<m;i++) for(int e=0;e<=g->W&&i+e<m;e++){ int k=i+e; g->g[(long)i*(g->W+1)+e]=(double)m*m/(2*m-1.0)*exp(lf[m-1]-lf[i]-lf[m-1-i]+lf[m-1]-lf[k]-lf[m-1-k]-(lf[2*m-2]-lf[i+k]-lf[2*m-2-i-k])); } return g; }
static Pilot bern(int J,int M){ int m=M?M:4*J*J; Pilot p={5,J,0,0,vec(m+1),m}; double*q=vec(m); for(int i=0;i<n;i++) q[(int)(X[i]*m)]+=1.0/n; Gram*g=gram(m); double in=0,cr=0,di=0;
  for(int i=0;i<m;i++) if(q[i]>0) for(int e=0;e<=g->W&&i+e<m;e++) in+=(e?2:1)*q[i]*q[i+e]*g->g[(long)i*(g->W+1)+e];
  for(int i=0;i<n;i++){ double x=X[i]; if(x<1e-300) x=1e-300; double lx=log(x),ly=log1p(-x),o=x/(1-x); int N=m-1,k0=x*N; if(k0>N) k0=N; double b0=m*exp(lpmf(N,k0,lx,ly)),b=b0; int own=x*m;
    for(int k=k0;k<=N;k++){ cr+=q[k]*b; if(k==own) di+=b; b*=o*(N-k)/(k+1); if(b<1e-14) break; } b=b0; for(int k=k0-1;k>=0;k--){ b*=(k+1)/(o*(N-k)); cr+=q[k]*b; if(k==own) di+=b; if(b<1e-14) break; } }
  for(int i=0;i<m;i++) p.c[i+1]=p.c[i]+q[i]; free(q); p.cv=score(in,cr/n,di/n); return p; }
static double mass(Pilot*p,double t){                                  // integral of the pilot from 0 to t
  if(t<=0) return 0; if(t>=1&&p->fam!=0) return 1;
  switch(p->fam){
  case 0:{ int J=p->J,k; double s=0,u=t*J; k=u; if(k>=J) k=J-1; for(int i=0;i<k;i++) s+=(p->c[i]+p->c[i+1])/2; u-=k; return (s+u*(p->c[k]+u*(p->c[k+1]-p->c[k])/2))/J; }
  case 1: case 4:{ double s=t; double z=2*cos(M_PI*t),a=0,b=sin(M_PI*t); for(int k=1;k<=p->K;k++){ s+=sqrt(2)*p->c[k]*b/(M_PI*k); double u=z*b-a; a=b; b=u; } return s; }
  case 2:{ double y=2*t-1,a=1,b=y,s=t; for(int k=1;k<=p->K;k++){ double u=((2*k+1)*y*b-k*a)/(k+1); s+=p->c[k]*(u-a)/(2*sqrt(2*k+1)); a=b; b=u; } return s; }
  case 3:{ double u=t*p->J; int k=u; return p->c[k]+(u-k)*(p->c[k+1]-p->c[k]); }
  default:{ int m=p->K,k0=t*m; double lx=log(t),ly=log1p(-t),o=t/(1-t),b0=exp(lpmf(m,k0,lx,ly)),b=b0,s=0; for(int k=k0;k<=m;k++){ s+=b*p->c[k]; b*=o*(m-k)/(k+1.0); if(b<1e-17) break; } b=b0; for(int k=k0-1;k>=0;k--){ b*=(k+1)/(o*(m-k)); s+=b*p->c[k]; if(b<1e-17) break; } return s; } } }

// ---- the histogram on the grid closest to a target with distribution function q, and its loss
static double fit(int G,const double*p,const double*q,const double*F,int cap){ double*c=malloc((G+1)*sizeof(double)); int*pr=malloc((G+1)*sizeof(int)); double inv[G+1]; for(int i=1;i<=G;i++) inv[i]=(double)G/i; c[0]=0;
  for(int j=1;j<=G;j++){ double best=1e300; int bi=j-1; for(int i=j-cap>0?j-cap:0;i<j;i++){ double y=p[j]-p[i],v=c[i]+inv[j-i]*y*(y-2*(q[j]-q[i])); if(v<best-1e-15){best=v;bi=i;} } c[j]=best; pr[j]=bi; }
  double r=norm2; for(int j=G;j>0;j=pr[j]){ int i=pr[j]; double y=p[j]-p[i]; r+=inv[j-i]*y*(y-2*(F[j]-F[i])); } free(c); free(pr); return r; }
static void ecdf(int G,double*p){ for(int i=0;i<=G;i++) p[i]=0; for(int i=0;i<n;i++) p[(int)(X[i]*G)+1]++; for(int i=1;i<=G;i++) p[i]+=p[i-1]; for(int i=0;i<=G;i++) p[i]/=n; }
static int top(int n){ int m=floor(cbrt(n)+1e-9),k=0; while((2<<k)<=m) k++; return k; }

static double now(void){ struct timespec t; clock_gettime(CLOCK_MONOTONIC,&t); return t.tv_sec+1e-9*t.tv_nsec; }
static Pilot make(int f,int J){ return f==0?spline(J):f==3?regular(J):f==5?bern(J,0):series(f,J,1/(4.0*J)); }
#define NF 8
static const char*FN[NF]={"spline","cosine","legendre","regular","gauss","bernstein","allcos","allgauss"};
int main(int argc,char**argv){
  for(int i=1;i<40000;i++) lf[i]=lf[i-1]+log(i);
  if(argc>1&&!strcmp(argv[1],"check")){                                // scores and masses against sums over pairs and numerical integrals, fit against all partitions
    st=5; n=40; X=vec(n); setup("two"); for(int i=0;i<n;i++) X[i]=draw(); moments(400); lmoments(64); double worst=0,wm=0,wf=0; int Q=60000;
    for(int f=0;f<6;f++) for(int J=1;J<=6;J++){ Pilot p=make(f,J); double in=0; for(int i=0;i<Q;i++) in+=sq((mass(&p,(i+1.)/Q)-mass(&p,(double)i/Q))*Q)/Q;
      double cr=0; double*Y=X; int N=n; double x1[1]; for(int j=0;j<N;j++){ X=x1; x1[0]=Y[j]; n=1; moments(400); lmoments(64); double m=0; /* the kernel K(.,X_j) alone */ Pilot k=f==0?spline(J):f==3?regular(J):f==5?bern(J,0):series(f,J,1/(4.0*J)); X=Y; n=N;
        for(int i=0;i<N;i++) if(i!=j){ double e=1e-6,l=Y[i]-e,h=Y[i]+e; if(f==3){ l=floor(Y[i]*J)/J; h=l+1.0/J; } m+=(mass(&k,h)-mass(&k,l))/(h-l); } cr+=m; free(k.c); }
      moments(400); lmoments(64); double s=in-2*cr/(n*(n-1.0)); if(argc>2) printf("%s %d %.1e\n",(const char*[]){"spline","cosine","legendre","regular","gauss","bernstein"}[f],J,s-p.cv); if(fabs(s-p.cv)>worst) worst=fabs(s-p.cv); if(fabs(mass(&p,1)-1)>wm) wm=fabs(mass(&p,1)-1); 
      int G=10; double a[11],q[11],F[11]; ecdf(G,a); for(int i=0;i<=G;i++){ q[i]=mass(&p,i/10.); F[i]=cdf(i/10.); } double best=1e300,loss=0; for(int b=0;b<512;b++){ double v=0,l=norm2; int i=0; for(int j=1;j<=G;j++) if(j==G||(b>>(j-1)&1)){ double y=a[j]-a[i],w=(j-i)/10.; v+=y*(y-2*(q[j]-q[i]))/w; l+=y*(y-2*(F[j]-F[i]))/w; i=j; } if(v<best-1e-13){best=v;loss=l;} } double z=fabs(loss-fit(G,a,q,F,G)); if(z>wf) wf=z; free(p.c); }
    printf("largest differences: score %.2e, total mass %.2e, loss of the fit %.2e\n",worst,wm,wf); return 0; }
  if(argc>1&&!strcmp(argv[1],"time")){ st=7; printf("n,what,ms\n"); for(int e=0;e<4;e++){ n=(int[]){500,4000,32000,256000}[e]; X=vec(n); int t=top(n),R=(int[]){200,60,10,3}[e]; double ms[9]={0}; int G=(t+2)<<(t+1);
      for(int r=-1;r<R;r++){ setup("two"); for(int i=0;i<n;i++) X[i]=draw(); double s0;                    // the first round builds the tables
        #define TICK(k) if(r>=0) ms[k]+=1e3*(now()-s0)/R;
        for(int f=0;f<6;f++){ s0=now(); if(f==1) moments(2<<t); if(f==2) lmoments(2<<t); if(f==4) moments(ceil(36*(2<<t)/M_PI)); for(int k=0;k<=t+1;k++){ Pilot p=make(f,1<<k); free(p.c); } TICK(f) }
        Pilot p=spline(2<<t); double*a=vec(G+1),*q=vec(G+1),*F=vec(G+1); s0=now(); ecdf(G,a); for(int i=0;i<=G;i++) q[i]=mass(&p,(double)i/G); volatile double l=fit(G,a,q,F,G); (void)l; TICK(6) free(a);free(q);free(F);
        a=vec(16*G+1); q=vec(16*G+1); F=vec(16*G+1); s0=now(); ecdf(16*G,a); for(int i=0;i<=16*G;i++) q[i]=mass(&p,i/(16.0*G)); l=fit(16*G,a,q,F,16*G); TICK(7) free(a);free(q);free(F);free(p.c); }
      for(int k=0;k<8;k++) printf("%d,%s,%.3f\n",n,k<6?FN[k]:k==6?"fit":"fit16",ms[k]); free(X); } return 0; }
  const char*d=argv[1]; n=atoi(argv[2]); int reps=atoi(argv[3]); st=strtoull(argv[4],0,10)*1000003ULL; X=vec(n); double N3=cbrt(n); int t=top(n);
  int fine=n<=5000?4096:8192,b2=n<=5000; int base=(t+2)<<(t+1); int grids[6],ng=0; if(n==4000){ int g[6]={base/4,base/2,base,2*base,4*base,16*base}; for(int i=0;i<6;i++) grids[ng++]=g[i]; } else { grids[ng++]=base; grids[ng++]=4*base; }
  double*p=vec(fine*4),*q=vec(fine*4),*F=vec(fine*4);
  for(int r=0;r<reps;r++){ setup(d); for(int i=0;i<n;i++) X[i]=draw();
    int Jt=1<<(t+1+b2),KC=4*N3; int K=ceil(36*Jt/M_PI),K2=ceil(9*8*N3/M_PI); if(K2>K) K=K2; if(K>MAXK){ fprintf(stderr,"K\n"); return 1; } moments(K); lmoments(Jt);
    ecdf(fine,p); for(int i=0;i<=fine;i++) F[i]=cdf((double)i/fine); int cap=ceil(12/N3*fine); double orf=fit(fine,p,F,F,cap<fine?cap:fine);
    static Pilot P[6][200]; int lev[64],nl=0; for(int k=0;k<=t+1+b2;k++){ lev[nl++]=1<<k; if(k>=1&&k<=t) lev[nl++]=3<<(k-1); }   // half steps 3,6,12,... up to the level 2^(t+1)
    for(int f=0;f<6;f++) for(int l=0;l<nl;l++) P[f][l]=make(f,lev[l]);
    Pilot fc={0},fg={0}; fc.cv=fg.cv=1e300; for(int J=0;J<=KC;J++){ Pilot a=series(1,J,0); if(a.cv<fc.cv){ if(fc.c) free(fc.c); fc=a; } else free(a.c); }
    for(int k=0;pow(2,-k/4.)/4>=.999/(8*N3);k++){ Pilot a=series(4,0,pow(2,-k/4.)/4); if(a.cv<fg.cv){ if(fg.c) free(fg.c); fg=a; } else free(a.c); }
    const char*mn[4]={"b0","b1","b2","half"}; Pilot*ch[4][NF]; for(int m=0;m<4;m++){ for(int f=0;f<6;f++){ Pilot*best=0; for(int l=0;l<nl;l++){ int J=lev[l],dy=!(J&(J-1)); int ok=m==0?dy&&J<=(1<<t):m==1?dy&&J<=(2<<t):m==2?dy:J<=(2<<t); if(ok&&(!best||P[f][l].cv<best->cv)) best=&P[f][l]; } ch[m][f]=best; } ch[m][6]=&fc; ch[m][7]=&fg; }
    for(int g=0;g<ng;g++){ int G=grids[g]; ecdf(G,p); for(int i=0;i<=G;i++) F[i]=cdf((double)i/G); double org=fit(G,p,F,F,G); Pilot*seen[64]; double ls[64]; int ns=0;
      for(int m=0;m<4;m++){ if(m==2&&!b2) continue; if(m!=1&&G!=base) continue; printf("%s,%d,%d,%d,%s,%.8g,%.8g",d,n,r,G,mn[m],orf,org);
        for(int f=0;f<NF;f++){ Pilot*a=ch[m][f]; int k=0; while(k<ns&&seen[k]!=a) k++; if(k==ns){ for(int i=0;i<=G;i++) q[i]=mass(a,(double)i/G); ls[ns]=fit(G,p,q,F,G); seen[ns++]=a; } printf(",%.10g,%g,%.8g",a->cv,a->fam==4?a->h:a->J,ls[k]); } printf("\n"); } }
    for(int f=0;f<6;f++) for(int l=0;l<nl;l++) free(P[f][l].c); free(fc.c); free(fg.c); }
  return 0; }
