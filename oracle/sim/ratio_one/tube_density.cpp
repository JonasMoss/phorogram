// Occupation density of X=W-u at zero for the Gaussian lattice problem (price 0), natural units,
// against the count of knots. usage: tube_density u L reps seed
// prints count/unit * lambda^(-1/5) and P(|X|<=a)/(2a) with and without the knots, for several a.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <random>
using namespace std; typedef vector<double> V;
int main(int c,char**v){ double u=atof(v[1]),L=atof(v[2]);int reps=atoi(v[3]);mt19937_64 g(atoi(v[4]));normal_distribution<double> N;
 int n=L/u,M=9/u,m=6/u; double w=pow(u,0.4); V as={.02,.05,.1,.2,.3,.5}; V in(6,0.),ex(6,0.); double k=0,tot=0;
 for(int r=0;r<reps;r++){ V S(n+1,0.),D(n+1,1e300);vector<int>P(n+1,-1); for(int i=0;i<n;i++)S[i+1]=S[i]+sqrt(u)*N(g); D[0]=0;
  for(int j=1;j<=n;j++)for(int i=max(0,j-M);i<j;i++){double l=(j-i)*u,d=S[j]-S[i],q=D[i]+l*l*l/12+d*d/l;if(q<D[j]){D[j]=q;P[j]=i;}}
  for(int j=n;j>0;j=P[j]){int i=P[j];double l=(j-i)*u;for(int t=i+1;t<=j;t++)if(t>m&&t<n-m){double s=(t-i)*u;double X=S[t]-(S[i]+(S[j]-S[i])*s/l+s*(l-s)/2);tot++;if(t==j)k++;
    for(int q=0;q<6;q++)if(fabs(X)<=as[q]){in[q]++;if(t!=j)ex[q]++;}}}}
 printf("u=%g w=%.3f sqrt(w)=%.3f w^2=%.4f count=%.4f\n",u,w,sqrt(w),w*w,k/tot/u*pow(u,.2)); for(int q=0;q<6;q++)printf("  a=%.2f  %.3f  %.3f\n",as[q],in[q]/tot/2/as[q],ex[q]/tot/2/as[q]); }
