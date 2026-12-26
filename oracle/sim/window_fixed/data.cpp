// Lower bound for the data tree with the best pruning, cuts at fractions within eps of 1/2 (Proposition 1 of notes/window-fixed.md).
// ./data eps lmax nr nu m dt l...    F_{r,x,y}: distribution functions that bound P(K<=t) from above, for bins of length in [r,lmax]
// of which shares <=x, <=y at the two ends are known. r on the grid l 2^{-i/nr} (rounded down), shares on the grid eps/m (rounded up),
// cut positions in nu cells (worst corner of each), costs in units of dt (rounded down). Bins shorter than 0.4 get cost 0. All roundings lower the bound.
// Output: l, lower bound for the mean cost (without the noise of the root), the same per length
#include <bits/stdc++.h>
using namespace std;typedef vector<double> V;double e,dt,kap,L,h;int nr,nu;const double tiny=1e-9;
map<array<int,3>,V> memo;
const V&law(int i,int a,int b){if(a>b)swap(a,b);array<int,3>key{i,a,b};auto it=memo.find(key);if(it!=memo.end())return it->second;
 double r=L*pow(2,-(double)i/nr),x=a*h,y=b*h;if(r<.4||x+y>=1)return memo[key]=V{1};
 int B=floor(r*r*r/12/dt);if(B==0)return memo[key]=V{1};
 double d1=.5-e-x,d2=.5-e-y,s=d1>tiny&&d2>tiny?2*sqrt(d1*d2/(d1+d2)):0;V H(B+1,0.),z(B+1);
 for(int c=0;c<nu;c++){double u0=.5-e+2*e*c/nu,u1=.5-e+2*e*(c+1)/nu;
  auto child=[&](double lo,double old,double nw){int j=ceil(-log2(lo*r/L)*nr-tiny);return array<int,3>{j,(int)ceil(old/lo/h-tiny),(int)ceil(nw/lo/h-tiny)};};
  auto A=child(u0,x,u1-min(.5-e,1-y)),C=child(1-u1,y,max(.5+e,x)-u0);const V p=law(A[0],A[1],A[2]),q=law(C[0],C[1],C[2]);fill(z.begin(),z.end(),0.);
  for(size_t m=0;m<p.size()&&m<=(size_t)B;m++)if(p[m]>0)for(size_t n=0;n<q.size()&&m+n<=(size_t)B;n++)z[m+n]+=p[m]*q[n];
  double t=0;for(int k=0;k<=B;k++){t+=z[k];H[k]=max(H[k],t);}}
 V N(B+1),out(B+1,0.);double g0=0,pr=0;for(int k=0;k<=B;k++){double g=s>0?erf((sqrt((k+1)*dt)+kap)/s/sqrt(2.)):1;N[k]=g-g0;g0=g;}
 for(int k=0;k<B;k++){double t=0;for(int m=0;m<=k;m++)t+=N[m]*H[k-m];t=min(1.,max(t,pr));out[k]=t-pr;pr=t;}out[B]=1-pr;return memo[key]=out;}
int main(int c,char**v){e=atof(v[1]);double lm=atof(v[2]);nr=atoi(v[3]);nu=atoi(v[4]);h=e/atof(v[5]);dt=atof(v[6]);kap=pow(lm,1.5)/8*(1-sqrt(1-4*e*e));
 for(int j=7;j<c;j++){memo.clear();L=atof(v[j]);const V&p=law(0,0,0);double m=0;for(size_t k=0;k<p.size();k++)m+=k*dt*p[k];printf("%g,%.4f,%.4f\n",L,m,m/L);fflush(stdout);}}
