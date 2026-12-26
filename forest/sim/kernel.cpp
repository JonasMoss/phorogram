// The kernel of the parking forest far from the ends, s=1: jammed cars of length 1 on [0,40], cuts = car centres (distance >= 1).
// Prints: noise constant = int K^2 (cost per n is that over s), E(bin of x)-moments, bias constants. ./kernel runs seed
#include <bits/stdc++.h>
using namespace std;int main(int c,char**v){int R=atoi(v[1]);mt19937_64 g(atoi(v[2]));uniform_real_distribution<double>U;const int H=200;
 // K(t)=E[1{x+t in I(x)}/|I|], averaged over x in the middle: = rate * E[(l-t)^+/l] per bin
 vector<double>K(2*H+1);double tot=0,n=0,m3=0,near0=0,e2=0;const int G=400;vector<double>mid(G+1);
 for(int r=0;r<R;r++){double L=40;vector<pair<double,double>>st={{0,L}};while(!st.empty()){auto[a,b]=st.back();st.pop_back();double l=b-a;
   if(l>2){double k=a+1+U(g)*(l-2);st.push_back({a,k});st.push_back({k,b});}
   else{if(a>10&&a<30){n++;tot+=l;m3+=l*l*l;for(int i=0;i<=2*H;i++){double t=(double)i/H;if(l>t)K[i]+=(l-t)/l;}}
    for(int i=ceil(a*50);i<=G&&i<b*50;i++)mid[i]+=(a+b)/2-i/50.;}}}
 double s2=0,s0=0;for(int i=0;i<=2*H;i++){double w=(i==0||i==2*H?.5:1)/H,k=K[i]/tot;s0+=2*w*k;s2+=2*w*k*k;}
 double e=0;for(int i=0;i<=G;i++){double x=mid[i]/R;e+=(i==0?.5:1)*x*x/50;}
 printf("bins per s %.4f  int K %.4f  int K^2 %.4f  E l^2/12 at x (bias one tree) %.4f  int K t^2 %.4f  end int m^2 %.5f  m(0) %.4f\n",n/tot,s0,s2,m3/tot/12,m3/tot/6,e,mid[0]/R);}
