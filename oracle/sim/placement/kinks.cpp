// heuristic: phi(r)-C ~ r^{-1/2} * 2 beta gamma, beta = mean over knots per unit length of |jump of slope|,
// gamma = E min over a lattice with uniform phase of a two-sided 3d Bessel process from 0.
// beta from the optimum at mesh r. excess of the submeshes r/m of the same path against the prediction.
#include <bits/stdc++.h>
using namespace std;int main(int c,char**v){int r=atoi(v[1]),len=atoi(v[2]);double sec=atof(v[3]);mt19937_64 g(atoi(v[4]));normal_distribution<double>Z;int M=r*len;double h=1./r;auto t0=chrono::steady_clock::now();
 vector<double>be,sm;map<int,vector<double>>ex;vector<double>W(M+1);
 auto opt=[&](int st,vector<int>*K){int m=M/st,B=min(m,(int)(7*r/st));double H=h*st;vector<double>w(m+1),V(m+1),q(B+1),il(B+1);for(int i=0;i<=m;i++)w[i]=W[i*st];for(int l=1;l<=B;l++){double L=l*H;q[B-l]=L*L*L/12;il[B-l]=1/L;}vector<int>P(m+1);V[0]=0;
  for(int j=1;j<=m;j++){int lo=max(0,j-B),n=j-lo;double u=w[j],mi=1e30;const double*a=&q[B-n],*d=&il[B-n],*vv=&V[lo],*ww=&w[lo];
   #pragma omp simd reduction(min:mi)
   for(int i=0;i<n;i++){double x=u-ww[i],y=vv[i]+a[i]+x*x*d[i];mi=mi<y?mi:y;}
   V[j]=mi;if(K)for(int i=n-1;i>=0;i--){double x=u-ww[i];if(vv[i]+a[i]+x*x*d[i]<=mi*(1+1e-13)){P[j]=lo+i;break;}}}
  if(K){for(int j=m;j>0;j=P[j])K->push_back(j);K->push_back(0);reverse(K->begin(),K->end());}
  double s=0;if(K){for(size_t i=1;i<K->size();i++){double L=((*K)[i]-(*K)[i-1])*H,D=w[(*K)[i]]-w[(*K)[i-1]];s+=L*L*L/12+D*D/L;}return s;}return(double)V[m];};
 while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<sec){W[0]=0;for(int i=1;i<=M;i++)W[i]=W[i-1]+sqrt(h)*Z(g);vector<int>K;double o=opt(1,&K);double b=0,p=0;for(size_t i=1;i<K.size();i++){double s=(W[K[i]]-W[K[i-1]])/((K[i]-K[i-1])*h);if(i>1)b+=fabs(s-p);p=s;}be.push_back(b/len);for(int m:{2,4,8,16,32})ex[m].push_back((opt(m,0)-o)/len);}
 auto ms=[](vector<double>&x){double a=0,b=0;for(double y:x){a+=y;b+=y*y;}a/=x.size();b/=x.size();return make_pair(a,sqrt((b-a*a)/x.size()));};auto B=ms(be);printf("r=%d paths %zu beta %.4f +- %.4f\n",r,be.size(),B.first,B.second);
 for(auto&[m,x]:ex){auto e=ms(x);double k=(sqrt(m)-1)/sqrt(r);printf("  excess of r=%d over r=%d: %.4f +- %.4f, /(r1^-1/2 - r^-1/2) = %.4f\n",r/m,r,e.first,e.second,e.first/k);}}
