#include <iostream>
#include <cmath>
#include <random>
#include <vector>
using namespace std;
int main(){
std::mt19937_64 eng(10);
std::normal_distribution<> n;
int g=512,N=10000;
double P=0, MN=0,S=0,MK=0;
for(int i=0;i<N;i++){
vector<double>x(g+1,0),y(g+1,0);double h=.01;
for(int j=1;j<=g;j++){x[j]=x[j-1]+n(eng)*sqrt(h);y[j]=y[j-1]+n(eng)*sqrt(h);}
double R[2]; for(int s=0;s<2;s++){
double l=-1,r=1,m;for(int k=0;k<20;k++){double d=(l+r)/2;double fx=0,fy=0;for(int j=1;j<=g;j++){
double a=max(0., (s?1:-1)*x[j]-d*h*j);fx=max(fx,a*a-h*h*j*j);a=max(0.,(s?1:-1)*y[j]+d*h*j);fy=max(fy,a*a-h*h*j*j);}
if(fx<fy)r=d;else l=d;
m=max(fx,fy);}R[s]=m;
}P+=R[0];MN+=min(R[0],R[1]);S+=max(R[0],R[1]);MK+=max(R[0],R[1])+min(R[0],R[1]);
}cerr<<P/N<<" "<<MN/N<<" "<<S/N<<" "<<MK/N<<endl;
}
