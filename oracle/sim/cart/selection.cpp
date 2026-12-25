// first bins of length <=2 (kept if >0.25) in grown trees; Z^2 at the cut chosen there. all cuts on the mesh. also: fresh bin of the same length; greedy with f known (same bins rule)
#include <bits/stdc++.h>
using namespace std;mt19937_64 g(5);normal_distribution<double>N;int r;double h;vector<double>W;
int pick(const vector<double>&W,int a,int b,int kind,double&Z2){int k=b-a;double d=W[b]-W[a],l=k*h,best=-1e9;int c=-1;for(int i=a+1;i<b;i++){double p=double(i-a)/k,q=1-p,s=sqrt(l*p*q),Z=(W[i]-W[a]-p*d)/s,ra=l*s/2,v=kind?ra*ra-Z*Z:fabs(ra-Z);if(v>best)best=v,c=i,Z2=Z*Z;}if(kind&&best<=0)return -1;return c;}
double s[3],q2[3];int ct[3];void add(int k,double z){s[k]+=z;q2[k]+=z*z;ct[k]++;}
void go(int a,int b,int kind){double z;if(b-a<2)return;int c=pick(W,a,b,kind,z);double l=(b-a)*h;
 if(l<=2){if(l>.25){ if(c<0){return;} add(kind,z);if(!kind){vector<double>F(b-a+1);for(int i=1;i<=b-a;i++)F[i]=F[i-1]+sqrt(h)*N(g);double y;pick(F,0,b-a,0,y);add(2,y);}}return;}
 if(c<0)return;go(a,c,kind);go(c,b,kind);}
int main(int c,char**v){r=atoi(v[1]);int R=atoi(v[2]);h=1./r;int n=32*r;for(int i=0;i<R;i++){W.assign(n+1,0);for(int j=1;j<=n;j++)W[j]=W[j-1]+sqrt(h)*N(g);go(0,n,0);go(0,n,1);}
 printf("mesh 1/%d",r);const char*nm[]={"data","known f (if cut)","fresh"};for(int k=0;k<3;k++){double m=s[k]/ct[k];printf(" | %s %.2f (%.2f) n=%d",nm[k],m,sqrt((q2[k]/ct[k]-m*m)/ct[k]),ct[k]);}puts("");}
