#include <bits/stdc++.h>
using namespace std;
int main(int c,char**v){double r=atof(v[1]),len=atof(v[2]);int R=atoi(v[3]);mt19937_64 g(atoi(v[4]));normal_distribution<double>N;double d=1/r;int m=len*r;vector<double>W(m+1),X(m+1);double s=0,s2=0,q=0,q2=0;
for(int k=0;k<R;k++){W[0]=X[0]=0;for(int i=1;i<=m;i++){W[i]=W[i-1]+sqrt(d)*N(g);double t=i*d;X[i]=W[i]+t*t/2;}
vector<int>h;for(int i=0;i<=m;i++){while(h.size()>1){int a=h[h.size()-2],b=h.back();if((X[b]-X[a])*(i-b)>=(X[i]-X[b])*(b-a))h.pop_back();else break;}h.push_back(i);}
double L=0,I=0;for(size_t j=1;j<h.size();j++){double w=(h[j]-h[j-1])*d,D=W[h[j]]-W[h[j-1]],u=w*w*w/12+D*D/w;L+=u;double mid=(h[j]+h[j-1])/2.*d;if(mid>10&&mid<len-10)I+=u;}
L/=len;I/=len-20;s+=L;s2+=L*L;q+=I;q2+=I*I;}
printf("mesh %g len %g: all %.4f (%.4f) interior %.4f (%.4f)\n",r,len,s/R,sqrt((s2/R-s*s/R/R)/R),q/R,sqrt((q2/R-q*q/R/R)/R));}
