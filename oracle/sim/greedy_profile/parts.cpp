// Mean bias and noise of plain greedy splitting in the local model on [0,64]. usage: parts mesh paths seed
// g++ -O3 -march=native -ffast-math -std=c++17 parts.cpp -o parts; runs: 64 20000 1, 256 5000 2, 1024 1200 3; output in parts.txt
#include <bits/stdc++.h>
using namespace std; int main(int c,char**v){int m=atoi(v[1]),T=64,N=m*T,R=atoi(v[2]);mt19937_64 r(atoi(v[3]));normal_distribution<double>g;vector<double>W(N+1);double sb=0,sn=0,d=0,d2=0;
for(int q=0;q<R;q++){for(int i=0;i<N;i++)W[i+1]=W[i]+g(r)/sqrt(m);double b=0,n=0;vector<pair<int,int>>st{{0,N}};while(st.size()){auto[a,e]=st.back();st.pop_back();double l=double(e-a)/m,D=W[e]-W[a],best=0;int k=0;
 for(int i=a+1;i<e;i++){double x=double(i-a)/m,br=W[i]-W[a]-D*x/l;double G=l*x*(l-x)/4-br*br*l/(x*(l-x));if(G>best){best=G;k=i;}}
 if(k){st.push_back({a,k});st.push_back({k,e});}else{b+=l*l*l/12;n+=D*D/l;}}
 b/=T;n/=T;sb+=b;sn+=n;double z=n-2*b;d+=z;d2+=z*z;}
printf("mesh %d loss %.4f bias %.4f noise %.4f noise-2bias %.4f se %.4f\n",m,(sb+sn)/R,sb/R,sn/R,d/R,sqrt((d2/R-d*d/R/R)/R));}
