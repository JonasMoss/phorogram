// Search for an increasing truth of mean slope 1 at which the increasing least squares fit (the string) is worst.
// Truth: period P, jumps w_1..w_K >= 0 with sum P at K equally spaced places, constant between them.
// Random search with common random numbers, then fresh paths for the printed value. 1/m mesh, one long path of length L.
// Usage: ./worst m L P K steps seed
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>
using namespace std; typedef vector<double> V; int m,N,K,P; double h;
double risk(const V&w,const V&z,double*se=0){ int per=P*m; vector<double> c(per); int k=-1;double a=0; for(int i=0;i<per;i++){while(k+1<K&&(k+1)*per/K<=i){k++;a+=w[k];}c[i]=a;}
  static V S;static vector<int> H;S.assign(N+1,0);H.clear(); for(int i=0;i<N;i++)S[i+1]=S[i]+h*(c[i%per]+double(P)*(i/per)-(i+.5)*h)+z[i]; // minus the line t, added back below
  auto Y=[&](int i){double t=i*h;return S[i]+t*t/2;};
  for(int j=0;j<=N;j++){while(H.size()>1){int p=H[H.size()-2],b=H.back(); double l1=(b-p)*h,l2=(j-b)*h; if((S[b]-S[p])/l1+(b+p)*h/2>=(S[j]-S[b])/l2+(j+b)*h/2)H.pop_back();else break;}H.push_back(j);} (void)Y;
  double s=0;int B=10*m;V bl(20,0.);double bw=(N-2*B)/20.; for(size_t x=1;x<H.size();x++){double sl=(S[H[x]]-S[H[x-1]])/((H[x]-H[x-1])*h),mid=(H[x]+H[x-1])*h/2;for(int i=max(H[x-1],B);i<min(H[x],N-B);i++){double t=(i+.5)*h,d=sl+mid-t-(c[i%per]+double(P)*(i/per)-t);bl[min(19,int((i-B)/bw))]+=d*d/bw;}}
  for(double b:bl)s+=b/20; if(se){double v=0;for(double b:bl)v+=(b-s)*(b-s);*se=sqrt(v/20/19);} return s;}
int main(int n,char**A){m=atoi(A[1]);double L=atof(A[2]);P=atoi(A[3]);K=atoi(A[4]);int st=atoi(A[5]);mt19937_64 g(atoi(A[6]));h=1./m;N=int(L*m);normal_distribution<double> q;uniform_real_distribution<double> u;
  V z(N);auto fresh=[&]{for(auto&x:z)x=sqrt(h)*q(g);};fresh(); V w(K);double s=0;for(auto&x:w)s+=x=-log(u(g));for(auto&x:w)x*=P/s; double b=risk(w,z);
  for(int i=0;i<st;i++){V v=w;int a=g()%K,c=g()%K;if(a==c||w[a]==0)continue; double d=(u(g)<.4?1:u(g))*v[a];v[a]-=d;v[c]+=d;double r=risk(v,z);if(r>b){b=r;w=v;}}
  fresh();double se,r=risk(w,z,&se);printf("%d,%g,%d,%d,%.4f,%.4f,\"",m,L,P,K,r,se);for(double x:w)printf("%.2f ",x);puts("\"");}
