/* One block of [0,1] with blockwise affine trends. The block has g equal cells, cN: counts up to each cell edge.
   Among all partitions of the block with bins of at most W cells, minimize  A - Z^2,  where
     A = sum over bins of a N^2/(j-i),   Z = sum over bins of c N ((i+j)/2 - g/2).
   -Z^2 is concave, so the minimum is at a vertex of the lower convex hull of the points (Z,A). The vertices are the
   minimizers of A - 2 s Z for real s, each an additive shortest path. The search splits the slope interval and drops a
   piece when even the corner of the two supporting lines cannot improve the best value. Exact up to rounding. */
#include <math.h>
#include <stdlib.h>
#include <string.h>
typedef struct { double Z, A; } pt;
static int g, W, *from, *best, nbest, calls; static double *cN, a, c, *V, top;
static pt solve(double s){
  calls++; V[0]=0;
  for(int j=1;j<=g;j++){
    double b=INFINITY, Nj=cN[j]; int l=0;
    for(int k=(j>W?j-W:0);k<j;k++){ double N=Nj-cN[k], v=V[k]+N*(a*N/(j-k)-s*c*(j+k-g)); if(v<b){b=v;l=k;} }
    V[j]=b; from[j]=l;
  }
  pt p={0,0}; for(int j=g;j>0;j=from[j]){ int k=from[j]; double N=cN[j]-cN[k]; p.A+=a*N*N/(j-k); p.Z+=c*N*.5*(j+k-g); }
  double v=p.A-p.Z*p.Z;
  if(v<top){ top=v; int q=0; for(int j=g;;j=from[j]){ best[q++]=j; if(!j) break; } nbest=q; }
  return p;
}
static void split(pt p, double s, pt q, double t, int depth){            /* p minimizes at s, q at t, s<t, so p.Z<=q.Z */
  double tol=1e-12*(1+fabs(top));
  if(q.Z-p.Z<=1e-14*(1+fabs(p.Z))||depth>60) return;
  double Z=((q.A-2*t*q.Z)-(p.A-2*s*p.Z))/(2*(s-t)), A=p.A+2*s*(Z-p.Z);   /* corner of the two supporting lines */
  double lo=fmin(A-Z*Z,fmin(p.A-p.Z*p.Z,q.A-q.Z*q.Z)); if(lo>=top-tol) return;
  double u=.5*(q.A-p.A)/(q.Z-p.Z); if(u<=s||u>=t) return;
  pt r=solve(u);
  if(r.A-2*u*r.Z>=p.A-2*u*p.Z-tol) return;                               /* nothing below the chord */
  split(p,s,r,u,depth+1); split(r,u,q,t,depth+1);
}
void block(int *g_, double *cN_, double *a_, double *c_, int *W_, double *s0, int *cut, int *len, double *val, int *ncall){
  g=*g_; cN=cN_; a=*a_; c=*c_; W=*W_; calls=0; top=INFINITY;
  V=malloc((g+1)*sizeof(double)); from=malloc((g+1)*sizeof(int)); best=malloc((g+1)*sizeof(int));
  double S=0; for(int i=0;i<g;i++) S+=fabs(c)*(cN[i+1]-cN[i])*g*.5;      /* |Z| <= S, and the best s equals its own Z */
  solve(*s0); pt p=solve(-S-1e-9), q=solve(S+1e-9); split(p,-S-1e-9,q,S+1e-9,0);
  memcpy(cut,best,nbest*sizeof(int)); *len=nbest; *val=top; *ncall=calls; free(V); free(from); free(best);
}
