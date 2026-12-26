// Long intervals: does the gain come back for fixed M? Local model on [0,Ks], W linear between points at distance s/m, cuts anywhere.
// ./long M s K m paths trees seed. Cost per length on the middle half (mid) and on all, infinite forest without bias. Also for trees that take the candidate nearest the middle.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <random>
#include <vector>
using namespace std;typedef vector<double> V;
int main(int c,char**v){int M=atoi(v[1]);double s=atof(v[2]);int K=atoi(v[3]),m=atoi(v[4]),R=atoi(v[5]),B=atoi(v[6]);mt19937_64 g(atoi(v[7]));normal_distribution<double>z;
 int N=K*m;double h=s/m,L=K*s;double S[2][2][2]={},sq=0;double dif=0,dcost=0;
 for(int r=0;r<R;r++){V W(N+1,0.);for(int i=1;i<=N;i++)W[i]=W[i-1]+z(g)*sqrt(h);
  V F[2]={V(N),V(N)};V D(N),D1(N);double one[2][2]={};
  for(int t=0;t<B;t++){V T[2]={V(N),V(N)};unsigned long long seed=g();
   for(int k=0;k<2;k++){ // k=0 data, k=1 nearest middle; same candidates when same bin (seed by bin)
    vector<pair<double,double>>st={{0,(double)N}};while(st.size()){auto[x,y]=st.back();st.pop_back();double l=(y-x)*h;auto w_=[&](double p){int i=min((int)p,N-1);return W[i]+(p-i)*(W[i+1]-W[i]);};double Wx=w_(x),Wy=w_(y);
     if(y-x>2*m){unsigned long long q=seed^((unsigned long long)(x*1048576)*0x9E3779B97F4A7C15ull)^((unsigned long long)(y*1048576)*0xC2B2AE3D27D4EB4Full);auto nx=[&](){q+=0x9E3779B97F4A7C15ull;auto a=q;a=(a^(a>>30))*0xBF58476D1CE4E5B9ull;a=(a^(a>>27))*0x94D049BB133111EBull;return a^(a>>31);};
      double n=y-x-2*m,best=-1;double bv=-1e300;double mean=(Wy-Wx)/l;for(int j=0;j<M;j++){double w=x+m+(nx()>>11)*0x1p-53*n;double a=(w-x)*h,b=(y-w)*h,val;if(k==0){double d=l/2+(Wy-w_(w))/b-(w_(w)-Wx)/a;val=d*d*a*b/l;}else val=a*b;if(val>bv)bv=val,best=w;}
      st.push_back({x,best});st.push_back({best,y});}
     else{double H=(x+y)*h/2+(Wy-Wx)/l;for(int i=max(0,(int)ceil(x-.5));i<y-.5&&i<N;i++)T[k][i]=H-(i+.5)*h;}}
    for(int i=0;i<N;i++){F[k][i]+=T[k][i];double e=T[k][i]*T[k][i]*h;one[k][1]+=e;if(i>=N/4&&i<3*N/4)one[k][0]+=e;}}
   for(int i=N/4;i<3*N/4;i++){double d=T[0][i]-T[1][i];D[i]+=d;D1[i]+=d*d;}}
  for(int k=0;k<2;k++)for(int a=0;a<2;a++){double e=0;for(int i=a?0:N/4;i<(a?N:3*N/4);i++)e+=F[k][i]*F[k][i]*h;double inf=(e-one[k][a])/(B*(B-1.));double len=a?L:L/2;S[k][a][0]+=inf/len;S[k][a][1]+=one[k][a]/B/len;if(!k&&!a)sq+=inf*inf/len/len;}
  double u=0,w=0;for(int i=N/4;i<3*N/4;i++){u+=(D[i]*D[i]-D1[i])*h;w+=D1[i]*h;}dif+=u/(B*(B-1.))/(L/2);dcost+=w/B/(L/2);}
 printf("M%d s%g L%g: data mid %.4f +- %.4f  all %.4f | nearest-middle mid %.4f all %.4f | difference of forests mid %.4f (single trees %.3f) | one tree %.3f\n",M,s,L,S[0][0][0]/R,sqrt((sq/R-S[0][0][0]*S[0][0][0]/R/R)/max(1,R-1)),S[0][1][0]/R,S[1][0][0]/R,S[1][1][0]/R,dif/R,dcost/R,S[0][0][1]/R);}
