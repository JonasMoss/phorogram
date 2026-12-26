// Forests of split trees in the local model: dS = x dx + dW on [0,L], all of [0,L] counts, no shifts.
// Tree(M,s): a bin longer than 2s is cut at the best of M uniform points that leave pieces >= s. Best = largest gain in the data.
// M=0 means all allowed cuts (one tree). Points on a mesh of 1/m.
// ./forest L m paths seed B M...   prints M, s, cost per length of one tree, of B trees, and of infinitely many (unbiased from the first two)
#include <bits/stdc++.h>
using namespace std;
int main(int c,char**v){int L=atoi(v[1]),m=atoi(v[2]),R=atoi(v[3]);mt19937_64 g(atoi(v[4]));int B0=atoi(v[5]),N=L*m;normal_distribution<double>z;uniform_real_distribution<double>U;
 vector<double>W(N+1);vector<int>Ms;for(int i=6;i<c;i++)Ms.push_back(atoi(v[i]));vector<double>ss={1,1.5,2,3,4,6,8,12,16};
 vector<array<double,4>>A(Ms.size()*ss.size());
 for(int q=0;q<R;q++){for(int i=1;i<=N;i++)W[i]=W[i-1]+z(g)/sqrt(m);
  for(size_t a=0;a<Ms.size();a++)for(size_t b=0;b<ss.size();b++){int M=Ms[a],s=ss[b]*m,B=M?B0:1;if(2*s>=N)continue;vector<double>F(N,0.);double one=0;
   for(int t=0;t<B;t++){vector<pair<int,int>>st={{0,N}};double cost=0;while(!st.empty()){auto[x,y]=st.back();st.pop_back();double r=(double)(y-x)/m;
     if(y-x>2*s){int lo=x+s,n=y-x-2*s+1,k=lo;double best=-1;if(M==1)k=lo+(int)(U(g)*n);else for(int j=0;j<(M?M:n);j++){int w=lo+(M?(int)(U(g)*n):j);double p=(double)(w-x)/(y-x),pq=p*(1-p),G=.5*r*r*pq-(W[w]-W[x]-p*(W[y]-W[x]));G=G*G/pq;if(G>best)best=G,k=w;}
      st.push_back({x,k});st.push_back({k,y});}
     else{double d=(W[y]-W[x])/r,h=(x+y)/2./m+d;cost+=r*r*r/12+d*d*r;for(int i=x;i<y;i++)F[i]+=h;}}
    one+=cost/B;}
   double e=0;for(int i=0;i<N;i++){double d=F[i]/B-(i+.5)/m;e+=d*d/m;}double inf=B>1?(B*e-one)/(B-1):one;auto&x=A[a*ss.size()+b];x[0]+=one/L;x[1]+=e/L;x[2]+=inf/L;x[3]+=inf*inf/L/L;}}
 for(size_t a=0;a<Ms.size();a++)for(size_t b=0;b<ss.size();b++){auto x=A[a*ss.size()+b];if(x[0]>0)printf("%d,%d,%g,%.4f,%.4f,%.4f,%.4f\n",L,Ms[a],ss[b],x[0]/R,x[1]/R,x[2]/R,sqrt((x[3]/R-x[2]*x[2]/R/R)/R));}}
