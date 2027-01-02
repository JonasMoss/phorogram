/* The steps of pmden (Davies and Kovac 2004, ftnonpar 0.1-88), written anew from a reading of the source.
   All arrays have length n and belong to the sorted sample x. F is 0 at x[0], 1 at x[n-1], linear in the rank. */
#include <math.h>
#include <stdlib.h>
/* Taut string between F-e and F+e at the observations, tied to F at both ends. Knots k, walls w (1 upper, -1 lower, 0 end). */
void vstring(int *pn, double *x, double *F, double *e, int *K, double *Y, int *w, int *len, double *S){
  int n=*pn, k=0, q=0; double y=F[0]; K[0]=0; Y[0]=y; w[0]=0;
  while(k<n-1){
    double L=-INFINITY, U=INFINITY; int iL=k, iU=k, i=k, s;
    for(;;){
      i++; double d=x[i]-x[k], a, b;
      if(i<n-1){ a=(F[i]-e[i]-y)/d; b=(F[i]+e[i]-y)/d; } else a=b=(F[i]-y)/d;
      if(a>U){ k=iU; y=F[k]+e[k]; s=1; break; }
      if(b<L){ k=iL; y=F[k]-e[k]; s=-1; break; }
      if(a>=L){ L=a; iL=i; }
      if(b<=U){ U=b; iU=i; }
      if(i==n-1){ k=i; y=F[i]; s=0; break; }
    }
    q++; K[q]=k; Y[q]=y; w[q]=s;
  }
  *len=q+1;
  for(int j=0;j<q;j++){ double v=(Y[j+1]-Y[j])/(x[K[j+1]]-x[K[j]]);
    for(int i=K[j];i<K[j+1];i++) S[i]=Y[j]+v*(x[i]-x[K[j]]); }
  S[n-1]=F[n-1];
}
/* Largest rise or fall of D on [l,r]; for a swing against the direction of D(l),D(r) set opp=1. */
static double swing(const double *D, int l, int r, int opp, int *a, int *b){
  int up = D[l]<D[r], i, m=l; double best=-1; *a=*b=l;
  if(!opp){ int lo=l, hi=l; for(i=l;i<=r;i++){ if(D[i]>D[hi]) hi=i; if(D[i]<D[lo]) lo=i; }
    *a = lo<hi?lo:hi; *b = lo<hi?hi:lo; return D[hi]-D[lo]; }
  for(i=l;i<=r;i++){ if(up ? D[i]>D[m] : D[i]<D[m]) m=i;
    double g = up ? D[m]-D[i] : D[i]-D[m]; if(g>best){ best=g; *a=m; *b=i; } }
  return best;
}
/* Increments of the generalized Kuiper metrics of order 1..kmax, by greedy insertion. */
void kuiper(int *pn, double *D, int *kmax, double *inc){
  int n=*pn, m=0; int *a=malloc((*kmax+1)*sizeof(int)), *b=malloc((*kmax+1)*sizeof(int));
  for(int k=0;k<*kmax;k++){
    double best=-1; int A=0,B=0,pos=0,split=0,u,v;
    for(int j=0;j<=m;j++){                                   /* gap before interval j */
      int l = j? b[j-1]:0, r = j<m? a[j]:n-1; double g=swing(D,l,r,0,&u,&v);
      if(g>best){ best=g; A=u; B=v; pos=j; split=0; }
      if(j<m){ g=swing(D,a[j],b[j],1,&u,&v); if(g>best){ best=g; A=u; B=v; pos=j; split=1; } } }
    inc[k]=best;
    if(split){ for(int i=m;i>pos+1;i--){ a[i]=a[i-1]; b[i]=b[i-1]; } a[pos+1]=B; b[pos+1]=b[pos]; b[pos]=A; }
    else { for(int i=m;i>pos;i--){ a[i]=a[i-1]; b[i]=b[i-1]; } a[pos]=A; b[pos]=B; }
    m++;
  }
  free(a); free(b);
}
/* Observations to squeeze: cells ((j-1)/n, j/n] of S with at least K observations, and runs of at least L empty cells. */
void flags(int *pn, double *S, int *pK, int *pL, int *out, int *clusters, int *gaps){
  int n=*pn, i=0, j=1, run=0; *clusters=*gaps=0;
  while(i<n){
    int c=0; double top=(double)j/(double)n; 
    while(i<n && S[i]<=top){ if(run>=*pL && i>0){ out[i]=out[i-1]=1; (*gaps)++; } run=0; c++; i++; }
    if(c==0) run++;
    if(c>=*pK){ int hi = i<n? i : n-1, lo = i<n? i-c+1 : n-c; for(int l=lo;l<=hi;l++) out[l]=1; (*clusters)++; }
    if(i>=n-1) break;
    j++;
  }
}
