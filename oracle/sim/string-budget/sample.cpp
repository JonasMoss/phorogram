// Samples from f(x) = 1/2 + x on [0,1]. The taut string histogram against the best histogram with as many bins.
// Usage: sample n c seed0 reps cells    tube c n^{-1/2}, `cells` cells per length n^{-1/3}
// cells = 0: only the string, the first nine columns.
// Loss: sum L^3/12 + (F_n(I)-F(I))^2/L, exact for this f. Allowed edges of the best histogram: just before or just after
// the observations where F_n - F has its maximum and its minimum in each cell. All losses are times n^{2/3}/J.
// Output: n, c, seed, bins K of the string, bins with left end in [0,1/2), bins with midpoint in [1/5,4/5], loss of the string,
// its bias, sum of its heights over 2n, least loss with K bins, bins of that partition in [0,1/2), its bias, least loss with any number of bins,
// least k whose best histogram beats the string
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <random>
#include <algorithm>
using namespace std; typedef vector<double> V;
static double F(double x){return x/2+x*x/2;}
int main(int c,char**v){int n=atoi(v[1]);double eps=atof(v[2])/sqrt(n);int s0=atoi(v[3]),reps=atoi(v[4]),cells=atoi(v[5]);
  const double J=.6*(pow(1.5,5./3)-pow(.5,5./3)),T=cbrt(n),sc=1/(T*J);
  for(int s=s0;s<s0+reps;s++){mt19937_64 g(s);uniform_real_distribution<double>U;V t(n+2);t[0]=0;t[n+1]=1;
    for(int i=1;i<=n;i++)t[i]=(sqrt(1+8*U(g))-1)/2;sort(t.begin(),t.end());
    // string, the algorithm of ../tautstring/string01.c. side 1: upper wall, -1: lower wall
    vector<int>k{0},sd{0};int m=n+2;V lo(m),up(m);lo[m-1]=up[m-1]=1;for(int i=1;i<=n;i++){lo[i]=(double)i/n-eps;up[i]=(i-1.)/n+eps;}
    double y=0;for(int a=0;a<m-1;){double L=-INFINITY,H=INFINITY;int iL=a,iU=a,i=a,q;
      for(;;){i++;double d=t[i]-t[a],l=(lo[i]-y)/d,u=(up[i]-y)/d;if(l>H){a=iU;y=up[a];q=1;break;}if(u<L){a=iL;y=lo[a];q=-1;break;}
        if(l>=L){L=l;iL=i;}if(u<=H){H=u;iU=i;}if(i==m-1){a=i;y=1;q=0;break;}}k.push_back(a);sd.push_back(q);}
    int K=k.size()-1,left=0,mid=0;double bs=0,ns=0,hs=0;
    auto cnt=[&](int j){int i=k[j];return i==0?0.:i==m-1?1.:sd[j]==1?(i-1.)/n:(double)i/n;};
    for(int j=0;j<K;j++){double a=t[k[j]],b=t[k[j+1]],L=(b-a)*T,D=(cnt(j+1)-cnt(j)-F(b)+F(a))*T*T;bs+=L*L*L/12;ns+=D*D/L;hs+=(cnt(j+1)-cnt(j))/(b-a)/2;left+=a<.5;mid+=(a+b)/2>.2&&(a+b)/2<.8;}
    double str=(bs+ns)*sc;
    if(!cells){printf("%d %g %d %d %d %d %.5f %.5f %.5f\n",n,atof(v[2]),s,K,left,mid,str,bs*sc,hs*sc);continue;}
    // allowed edges
    V x{0},w{0};int i=1;for(int q=0;i<=n;q++){double e=(q+1)/(cells*T);double hi=-1e9,lw=1e9,th=0,tl=0;bool any=false;
      for(;i<=n&&t[i]<e;i++){any=true;double a=((double)i/n-F(t[i]))*T*T,b=((i-1.)/n-F(t[i]))*T*T;if(a>hi){hi=a;th=t[i]*T;}if(b<lw){lw=b;tl=t[i]*T;}}
      if(any){if(th<tl){x.push_back(th);w.push_back(hi);x.push_back(tl);w.push_back(lw);}
        else if(tl<th){x.push_back(tl);w.push_back(lw);x.push_back(th);w.push_back(hi);}
        else{x.push_back(th);w.push_back(hi);}}}
    x.push_back(T);w.push_back(0);int N=x.size();V A(N,1e300),B(N),C(N);A[0]=0;
    vector<vector<int>>p;int beat=0;double LK=0,bk=0;int lk=0;
    // best with exactly q bins, q = 1..K
    double low=1e300;for(int q=1;q<=K;q++){p.push_back(vector<int>(N,0));B.assign(N,1e300);
      for(int j=1;j<N;j++){double cap=max(6.,T/q*2.5),b=1e300,xj=x[j],wj=w[j];int l=lower_bound(x.begin(),x.begin()+j,xj-cap)-x.begin();
        double*Cp=&C[0];const double*X=&x[0],*W=&w[0],*Ap=&A[0];
        #pragma omp simd reduction(min:b)
        for(int h=l;h<j;h++){double L=xj-X[h],D=wj-W[h];Cp[h]=Ap[h]+L*L*L/12+D*D/L;b=Cp[h]<b?Cp[h]:b;}
        if(b<1e299){int h=l;while(C[h]!=b)h++;B[j]=b;p[q-1][j]=h;}}
      swap(A,B);low=min(low,A[N-1]);if(!beat&&low*sc<=str)beat=q;}
    LK=A[N-1]*sc;for(int j=N-1,q=K;q>0;q--){int h=p[q-1][j];lk+=x[h]<T/2;bk+=pow(x[j]-x[h],3)/12;j=h;}
    B[0]=0;for(int j=1;j<N;j++){int l=lower_bound(x.begin(),x.begin()+j,x[j]-6)-x.begin();double b=1e300,xj=x[j],wj=w[j];
      const double*X=&x[0],*W=&w[0],*Bp=&B[0];
      #pragma omp simd reduction(min:b)
      for(int h=l;h<j;h++){double L=xj-X[h],D=wj-W[h],z=Bp[h]+L*L*L/12+D*D/L;b=z<b?z:b;}B[j]=b;}
    printf("%d %g %d %d %d %d %.5f %.5f %.5f %.5f %d %.5f %.5f %d\n",n,atof(v[2]),s,K,left,mid,str,bs*sc,hs*sc,LK,lk,bk*sc,B[N-1]*sc,beat);}
}
