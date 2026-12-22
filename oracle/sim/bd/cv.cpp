// Least squares cross-validation for the Gaussian kernel.
// x sorted. For each bandwidth b[k] returns the integral of g_b^2 minus
// 2/(n(n-1)) times the sum of phi_b(x_i-x_j) over i != j.
// exact != 0: all pairs. Otherwise data are first rounded to cells of width b/128.
#include <vector>
#include <cmath>
#ifdef _WIN32
#define EXPORT extern "C" __declspec(dllexport)
#else
#define EXPORT extern "C"
#endif
EXPORT void lscv(int *n_, double *x, int *nb, double *b, int *exact, double *out){
 const double n=*n_, c=1/std::sqrt(2*M_PI);
 for(int k=0;k<*nb;k++){
  const double h=b[k], A=-.25/(h*h), D=-.5/(h*h);
  std::vector<double> z, w;
  double same=0;                                  // pairs in a common cell
  if(*exact){ z.assign(x,x+*n_); w.assign(*n_,1.); }
  else for(int i=0;i<*n_;i++){
   double r=std::floor(x[i]*128/h+.5)*h/128;
   if(!z.empty() && r==z.back()){ same+=w.back(); w.back()+=1; }
   else { z.push_back(r); w.push_back(1); }
  }
  const int m=z.size();
  double wide=same, narrow=same;                  // sums over i<j
  int e=0;
  for(int i=0;i<m;i++){
   if(e<i+1) e=i+1;
   while(e<m && z[e]-z[i]<12*h) e++;
   const double zi=z[i]; double s=0,t=0; const double *zz=z.data(), *ww=w.data();
   #pragma GCC ivdep
   for(int j=i+1;j<e;j++){ double u=zz[j]-zi; u*=u; s+=ww[j]*std::exp(A*u); t+=ww[j]*std::exp(D*u); }
   wide+=w[i]*s; narrow+=w[i]*t;
  }
  out[k]=c/h*((n+2*wide)/(n*n*std::sqrt(2.))-4*narrow/(n*(n-1)));
 }
}
