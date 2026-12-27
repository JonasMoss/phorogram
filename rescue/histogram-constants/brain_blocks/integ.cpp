#include <iostream>
#include <cmath>
#include <random>
#include <vector>
using namespace std;
int main(){
std::mt19937_64 eng(10);
std::normal_distribution<> n;
int g=200,N=20000;
double S=0;
for(int i=0;i<N;i++){
vector<double>x(2*g+1,0),a=x,b=x,c=x;
double h=.05;
for(int j=1;j<=2*g;j++){x[j]=x[j-1]+n(eng)*sqrt(h);a[j]=a[j-1]+x[j];b[j]=b[j-1]+x[j]*j; c[j]=c[j-1]+x[j]*x[j];}
double best=0;
for(int j=0;j<g;j++)for(int k=g+1;k<=2*g;k++){
double L=k-j,p=(x[k]-x[j])/L,q=x[j]-j*p,sq=(x[j]*x[j]+x[k]*x[k]+x[j]*x[k])/3 +(x[k]*x[k]-x[j]*x[j])/(2*L)+p*p/6;
double val=(c[k]-c[j]-2*q*(a[k]-a[j])-2*p*(b[k]-b[j]))/L+sq-L*L*h*h/6;
best=max(best,val);
}
S+=best;
}cerr<<S/N<<endl;
}
