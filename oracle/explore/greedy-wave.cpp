// Theorem 4 of greedy-wave.md, relative grid rule: a bin of length l may be cut at fractions i/n of itself. usage: rel n base paths seed
// build: g++ -O3 -march=native -std=c++17 greedy-wave.cpp -o rel. runs (n base paths seed) are listed in greedy-wave.txt
// eight jittered phases on one path, roots [0,base*2^((j+U)/8)], output: mean cost per length and first harmonic
#include <bits/stdc++.h>
using namespace std; typedef double D;
int main(int c,char**v){int n=atoi(v[1]);D base=atof(v[2]);long R=atol(v[3]);mt19937_64 r(atoi(v[4]));normal_distribution<D>g;uniform_real_distribution<D>u;
 D S[5]={0};
 for(long q=0;q<R;q++){map<D,D>W;W[0]=0;auto val=[&](D x){auto h=W.lower_bound(x);if(h!=W.end()&&fabs(h->first-x)<1e-12)return h->second;D y;
   auto lo=prev(h);if(fabs(lo->first-x)<1e-12)return lo->second;
   if(h==W.end())y=lo->second+sqrt(x-lo->first)*g(r);else{D a=lo->first,b=h->first,w=(x-a)/(b-a);y=lo->second*(1-w)+h->second*w+sqrt((x-a)*(b-x)/(b-a))*g(r);}
   W.emplace_hint(h,x,y);return y;};
  D U=u(r),Y[8],s[8],m=0;
  for(int j=0;j<8;j++){s[j]=(j+U)/8;D T=base*exp2(s[j]),F=0;vector<array<D,4>>st{{0,T,0,val(T)}};
   while(st.size()){auto[a,b,wa,wb]=st.back();st.pop_back();D l=b-a,best=0,bx=0,bw=0;
    for(int i=1;i<n;i++){D f=D(i)/n,x=a+f*l;if(l*l*l*f*(1-f)/4<=best)continue;D w=val(x),B=w-wa-(wb-wa)*f,G=(l*l*l*f*f*(1-f)*(1-f)/4-B*B/l)/(f*(1-f));if(G>best){best=G;bx=x;bw=w;}}
    if(best>0){st.push_back({a,bx,wa,bw});st.push_back({bx,b,bw,wb});}else F+=l*l*l/12+(wb-wa)*(wb-wa)/l;}
   Y[j]=F/T;m+=Y[j]/8;}
  D C=0,Q=0;for(int j=0;j<8;j++){C+=(Y[j]-m)*cos(2*M_PI*s[j])/4;Q+=(Y[j]-m)*sin(2*M_PI*s[j])/4;}
  S[0]+=m;S[1]+=C;S[2]+=Q;S[3]+=C*C;S[4]+=Q*Q;}
 D a=S[1]/R,b=S[2]/R;printf("n %d base %g paths %ld mean %.5f cos %.1f sin %.1f amplitude %.1f se %.1f (1e-6)\n",n,base,R,S[0]/R,a*1e6,b*1e6,hypot(a,b)*1e6,1e6*sqrt((S[3]/R-a*a)/R));}
