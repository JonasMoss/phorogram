// unit slope: maximise sum (dY)^2/h - lam per bin over bins of length >= delta, cuts on a mesh 1/M. True loss B+N per length.
#include <bits/stdc++.h>
using namespace std; typedef double D;
int main(int a,char**v){int M=atoi(v[1]);D T=atof(v[2]);int reps=atoi(v[3]),seed=atoi(v[4]);
 vector<D> del,lam={0,.5,1,1.5,2,3,4,5,6,8,11,15};for(int i=5;i<a;i++)del.push_back(atof(v[i]));
 int K=T*M;D cap=9;int C=cap*M;mt19937_64 g(seed);normal_distribution<D>Z(0,sqrt(1./M));
 vector<vector<array<D,5>>>s(del.size()*lam.size());
 for(int r=0;r<reps;r++){vector<D>W(K+1),Y(K+1);for(int i=1;i<=K;i++)W[i]=W[i-1]+Z(g);
  for(size_t d=0;d<del.size();d++)for(size_t l=0;l<lam.size();l++){int w=lround(del[d]*M);
   vector<D>V(K+1,-1e18);vector<int>P(K+1);V[0]=0;
   for(int j=w;j<=K;j++){D b=-1e18;int p=0;for(int i=max(0,j-C);i<=j-w;i++){D h=(j-i)/(D)M;D m=(i+j)/(2.*M);D dw=W[j]-W[i];
      // score relative to fit of the true line: -(B-N+2X); use global score with centred drift: (h*m+dw)^2/h - (x^3)/3 increments
      D c=h*m*m+2*m*dw+dw*dw/h;D x=j/(D)M,y=i/(D)M;c-= (x*x*x-y*y*y)/3+2*(x*W[j]-y*W[i]);D q=V[i]+c;if(q>b)b=q,p=i;}V[j]=b-lam[l];P[j]=p;}
   array<D,5>z{};int lo=0;D len=0;for(int j=K;j>0;j=P[j]){int i=P[j];D h=(j-i)/(D)M,dw=W[j]-W[i];if(j>K-20*M||i<20*M)continue;len+=h;z[0]+=h*h*h/12;z[1]+=dw*dw/h;z[2]+=1;if(h>cap-.2)z[3]+=1;}
   for(D&q:z)q/=len;s[d*lam.size()+l].push_back(z);}}
 for(size_t d=0;d<del.size();d++)for(size_t l=0;l<lam.size();l++){D m[4]={},c=0,c2=0;auto&q=s[d*lam.size()+l];for(auto&z:q){for(int i=0;i<4;i++)m[i]+=z[i]/reps;D t=z[0]+z[1];c+=t/reps;c2+=t*t/reps;}
  printf("%d,%.3f,%.1f,%.4f,%.4f,%.4f,%.4f,%.4f,%.3f,%.4f\n",M,del[d],lam[l],c,sqrt(max(0.,c2-c*c)/max(1,reps-1)),m[0],m[1],m[2],m[1]/m[2],m[3]);}}
