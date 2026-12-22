#include "solver.h"
#include <chrono>
int main(int c,char**v){ double N=atof(v[1]),T=atof(v[2]); int R=atoi(v[3]); double tol=c>4?atof(v[4]):1e-10; int div=c>5?atoi(v[5]):4;
 for(int rep=1;rep<=R;rep++){ mt19937_64 g(rep*7919+int(N*10)); vector<double> x; exponential_distribution<double> e(N);
  if(T>0){for(double t=e(g);t<T;t+=e(g))x.push_back(t);} else {uniform_real_distribution<double>u(0,1);for(int i=0;i<N;i++){double a=u(g);x.push_back(2*a/(.5+sqrt(.25+2*a)));}sort(x.begin(),x.end());}
  auto t0=chrono::steady_clock::now(); Result r;
  if(T>0){Solver<Local> s({N,T},x,tol,div);r=s.solve(getenv("V"));} else {Solver<Linear> s({N},x,tol,div);r=s.solve(getenv("V"));}
  printf("n %zu ub %.10g gap %.2g count %d..%d knots %zu stages %d cells %zu edges %zu ok %d pinned %d pieces %d sec %.3f\n",x.size(),r.ub,r.gap,r.cmin,r.cmax,r.t.size(),r.stages,r.cells,r.edges,r.ok,(int)count(r.pin.begin(),r.pin.end(),1),r.pieces,chrono::duration<double>(chrono::steady_clock::now()-t0).count());
 }}
