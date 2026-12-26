// Local model: observed increments of W(t)+t^2/2 on [0,L]. Loss per unit length of the best
// histogram fitted to pilots made from the string (greatest convex minorant). usage: local reps seed step
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <random>
#include <algorithm>
using namespace std; typedef vector<double> V; typedef vector<int> I;
double st; int n,w; const double L=60,a0=15,a1=45;
I fit(const V&S,const V&P){V B(n+1,1e18);I A(n+1);B[0]=0;for(int j=1;j<=n;j++)for(int i=max(0,j-w);i<j;i++){double m=S[j]-S[i],c=B[i]+m*(m-2*(P[j]-P[i]))/((j-i)*st);if(c<B[j]){B[j]=c;A[j]=i;}}
  I k={n};while(k.back())k.push_back(A[k.back()]);reverse(k.begin(),k.end());return k;}
double loss(const V&S,const I&k,double&nb){double s=0;for(size_t j=1;j<k.size();j++){double x=k[j-1]*st,y=k[j]*st,h=(S[k[j]]-S[k[j-1]])/(y-x),u=max(x,a0),v=min(y,a1);
  if(v>u){s+=(pow(v-h,3)-pow(u-h,3))/3;nb+=(v-u)/(y-x)/(a1-a0);}}return s/(a1-a0);}
// chords over k bins, value at the midpoint, joined by straight lines; shorter chords at the ends
V chords(const V&S,const I&kn,int k,double&er){int J=kn.size()-1;V X,Y;for(int e=1;e<J+k;e++){int a=kn[max(0,e-k)],b=kn[min(J,e)];X.push_back((a+b)*st/2);Y.push_back((S[b]-S[a])/((b-a)*st));}
  V P(n+1);size_t j=0;er=0;for(int i=0;i<n;i++){double x=(i+.5)*st;while(j<X.size()&&X[j]<x)j++;double g=j==0?Y[0]:j==X.size()?Y.back():Y[j-1]+(Y[j]-Y[j-1])*(x-X[j-1])/(X[j]-X[j-1]);P[i+1]=P[i]+g*st;if(x>a0&&x<a1)er+=(g-x)*(g-x)*st/(a1-a0);}return P;}
int main(int c,char**v){int R=atoi(v[1]);mt19937_64 r(atoi(v[2]));st=atof(v[3]);n=lround(L/st);w=lround(7/st);normal_distribution<double>Z;
  I ks={1,2,3,4,6,8,12,16};int q=2+ks.size()+8;V s(q),s2(q),e(q),b(q);
  for(int rep=0;rep<R;rep++){V S(n+1),T(n+1);for(int i=1;i<=n;i++){double t=i*st;T[i]=t*t/2;S[i]=S[i-1]+T[i]-T[i-1]+sqrt(st)*Z(r);}
    I h;for(int i=0;i<=n;i++){while(h.size()>1){int y=h.back(),x=h[h.size()-2];if((S[y]-S[x])*(i-y)>=(S[i]-S[y])*(y-x))h.pop_back();else break;}h.push_back(i);}
    int m=0;auto rec=[&](const I&k,double er){double nb=0,l=loss(S,k,nb);s[m]+=l;s2[m]+=l*l;e[m]+=er;b[m]+=nb;m++;};
    rec(fit(S,T),0);rec(h,0);double er;for(int k:ks){V P=chords(S,h,k,er);rec(fit(S,P),er);}
    for(int k:{1,3}){I H=fit(S,chords(S,h,k,er));for(int t=0;t<4;t++){V P=chords(S,H,k,er);H=fit(S,P);rec(H,er);}}
  }
  for(int i=0;i<q;i++){double a=s[i]/R;if(i==0)printf("oracle");else if(i==1)printf("string");else if(i<2+(int)ks.size())printf("chords over %d",ks[i-2]);else{int u=i-2-ks.size();printf("refit %d times k=%d",u%4+1,u<4?1:3);}
    printf(",%.4f,%.4f,%.4f,%.3f\n",a,sqrt((s2[i]/R-a*a)/R),e[i]/R,b[i]/R);}}
