// Plain greedy splitting from one bin, f known, cuts at the observations (both allocations), empirical heights.
// usage: samples density n reps seed ; output: density,n,reps,mean loss*n^(2/3)/J,se,share of samples with one bin,
// largest loss*n^(2/3)/J, then for levels 0 to 4 the median over cuts and samples of T^2 * (width of the parent) *
// |cut - cut of the deterministic tree| (-1 if the deterministic tree is not unique)
#include <bits/stdc++.h>
using namespace std; typedef vector<double> V; typedef double D;
int id; const D PI=M_PI;
D f(D x){switch(id){case 0:return .5+x;case 1:return 3*exp(3*x)/(exp(3)-1);case 2:return 6*x*(1-x);
 case 3:return 1+.7*cos(2*PI*x+1);case 4:return x<.25?1+.9*sin(8*PI*x):x>.75?1+.9*sin(8*PI*(x-.75)):1;
 default:{D y=x-.5;return 1+4*(3*y*y*(.25-y*y)-2*y*y*y*y);}}}      // F(x)-x=4 (x-1/2)^3 x(1-x)
D F(D x){switch(id){case 0:return .5*x+.5*x*x;case 1:return expm1(3*x)/(exp(3)-1);case 2:return x*x*(3-2*x);
 case 3:return x+.7*(sin(2*PI*x+1)-sin(1))/(2*PI);case 4:return x<.25?x+.9*(1-cos(8*PI*x))/(8*PI):x>.75?x+.9*(1-cos(8*PI*(x-.75)))/(8*PI):x;
 default:{D y=x-.5;return x+4*y*y*y*(.25-y*y);}}}
D df(D x){D h=1e-6;D a=max(0.,x-h),b=min(1.,x+h);return (f(b)-f(a))/(b-a);}
D inv(D u){D a=0,b=1;for(int i=0;i<46;i++){D m=(a+b)/2;(F(m)<u?a:b)=m;}return (a+b)/2;}
const int G=1<<14;
D gain(D a,D c,D x){D p=(x-a)/(c-a);D g=F(x)-F(a)-p*(F(c)-F(a));return g*g/((c-a)*p*(1-p));}
D best(D a,D c){D b=-1,X=0;int K=400;for(int i=1;i<K;i++){D x=a+(c-a)*i/K,v=gain(a,c,x);if(v>b)b=v,X=x;}
 D l=X-(c-a)/K,r=X+(c-a)/K;for(int i=0;i<40;i++){D u=l+(r-l)*.382,v=l+(r-l)*.618;if(gain(a,c,u)<gain(a,c,v))l=u;else r=v;}return (l+r)/2;}
int main(int c,char**v){id=atoi(v[1]);long n=atof(v[2]);int R=atoi(v[3]);mt19937_64 g(atoi(v[4])*1000+id);uniform_real_distribution<D>U;
 D J=0,n2=0;for(int i=0;i<G;i++){D x=(i+.5)/G,s=fabs(df(x));J+=pow(max(f(x),0.)*s,2/3.)/G;n2+=f(x)*f(x)/G;}
 V cut(32);vector<V> er(5);bool uni=id==0||id==1||id==3;if(uni){V a(64),c(64);a[1]=0;c[1]=1;for(int h=1;h<32;h++){cut[h]=best(a[h],c[h]);a[2*h]=a[h];c[2*h]=cut[h];a[2*h+1]=cut[h];c[2*h+1]=c[h];}}D T=cbrt((D)n);V x(n),Fx(n);D s1=0,s2=0,mx=0;int one=0;
 for(int q=0;q<R;q++){for(auto&y:x)y=U(g);sort(x.begin(),x.end());for(long i=0;i<n;i++){Fx[i]=x[i];x[i]=inv(x[i]);}
  D L=n2;long bins=0;struct B{D a,c,Fa,Fc;long i,j,h;};vector<B>st{{0,1,0,1,0,n,1}};
  while(!st.empty()){B b=st.back();st.pop_back();D l=b.c-b.a,m=(D)(b.j-b.i)/n,P=b.Fc-b.Fa,base=(m*m-2*m*P)/l,bs=base-1e-15;long K=-1;D X=0,FX=0;
   for(long i=b.i;i<b.j;i++){D u=x[i]-b.a,w=b.c-x[i];if(u<=0||w<=0)continue;D p=Fx[i]-b.Fa,q2=b.Fc-Fx[i];
    for(int e=0;e<2;e++){D m1=(D)(i+e-b.i)/n,m2=m-m1,s=(m1*m1-2*m1*p)/u+(m2*m2-2*m2*q2)/w;if(s<bs)bs=s,K=i+e,X=x[i],FX=Fx[i];}}
   if(K<0){L+=base;bins++;}
   else{if(uni&&b.h<32)er[(int)log2(b.h)].push_back(T*T*l*fabs(X-cut[b.h]));st.push_back({b.a,X,b.Fa,FX,b.i,K,2*b.h});st.push_back({X,b.c,FX,b.Fc,K,b.j,2*b.h+1});}}
  D y=L*T*T/J;s1+=y;s2+=y*y;mx=max(mx,y);one+=bins==1;}
 s1/=R;s2=sqrt((s2/R-s1*s1)/R);printf("%d,%ld,%d,%.4f,%.4f,%.3f,%.3f",id,n,R,s1,s2,(D)one/R,mx);for(auto&e:er){if(e.empty())printf(",-1");else{nth_element(e.begin(),e.begin()+e.size()/2,e.end());printf(",%.2f",e[e.size()/2]);}}puts("");}
