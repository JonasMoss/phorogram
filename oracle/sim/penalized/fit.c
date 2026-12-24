/* Histogram on a grid of G cells of [0,1] that minimizes sum over bins of
   a N^2/(n^2 |I|) - 2 b N/(n|I|) * (integral of g over I).
   cN: counts up to each grid point (G+1), cg: integral of g up to each grid point. Exact, all bins of at most W cells. */
#include <math.h>
void path(int *G, double *cN, double *cg, double *n, double *a, double *b, int *W, int *cut, int *len, double *V, int *from){
  int g=*G; double A=*a*g/(*n**n), B=2**b*g/ *n; V[0]=0;
  for(int j=1;j<=g;j++){
    double best=INFINITY; int l=0, k; double Nj=cN[j], gj=cg[j];
    for(k=(j>*W?j-*W:0);k<j;k++){ double N=Nj-cN[k], v=V[k]+N*(A*N-B*(gj-cg[k]))/(j-k); if(v<best){best=v;l=k;} }
    V[j]=best; from[j]=l;
  }
  int q=0, j=g; cut[q++]=j; while(j>0){ j=from[j]; cut[q++]=j; } *len=q;
}
