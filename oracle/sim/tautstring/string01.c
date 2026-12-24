/* Taut string between walls lo and up at the points t. Knots k, heights y, walls side (1 upper, -1 lower, 0 end). */
#include <math.h>
void string01(int *m, double *t, double *lo, double *up, int *K, double *Y, int *side, int *len){
  int k=0, q=0, n=*m; double y=lo[0]; K[0]=0; Y[0]=y; side[0]=0;
  while(k<n-1){
    double L=-INFINITY, U=INFINITY; int iL=k, iU=k, i=k, s;
    for(;;){
      i++; double d=t[i]-t[k], a=(lo[i]-y)/d, b=(up[i]-y)/d;
      if(a>U){ k=iU; y=up[k]; s=1; break; }
      if(b<L){ k=iL; y=lo[k]; s=-1; break; }
      if(a>=L){ L=a; iL=i; }
      if(b<=U){ U=b; iU=i; }
      if(i==n-1){ k=i; y=lo[i]; s=0; break; }
    }
    q++; K[q]=k; Y[q]=y; side[q]=s;
  }
  *len=q+1;
}
