// Test of oracle/notes/uneven-menus.md. One path W on a fine mesh 1/R, optimal free knots there.
// At each isolated knot of this optimum with a kink (both bins >= EPS, EPS <= |kink| <= 1/EPS) take the
// height that a menu of density r misses within ZETA of the knot. Menus of the same density r:
//  equal, 2-gap patterns, a cluster pattern, random points, and two local densities 1.6r and 0.4r.
// Columns: kink weighted and plain mean of sqrt(r)*missed height; sqrt(r)*(cost of the menu - cost of the
// fine mesh) per unit length; ratio of this to the value for equal gaps. Second line: standard errors.
// g++ -O3 -march=native -o uneven uneven.cpp && ./uneven r R length paths seed
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <random>
#include <string>
using namespace std; typedef vector<double> V; typedef vector<int> I;
const double EPS=0.1,ZETA=0.1,MAXL=3.5;
double opt(const V&W,const I&t,double d,I*knots){ // least cost over chains in t from t[0] to t.back()
  int m=t.size(),lo=0; V b(m,1e300); I pr(m,0); b[0]=0;
  V w(m),x(m); for(int i=0;i<m;i++){w[i]=W[t[i]];x[i]=t[i]*d;}
  for(int j=1;j<m;j++){ while(x[j]-x[lo]>MAXL&&lo<j-1)lo++;
    double best=1e300;
    for(int i=lo;i<j;i++){double L=x[j]-x[i],z=w[j]-w[i],c=b[i]+L*L*L/12+z*z/L; if(c<best)best=c;}
    b[j]=best;
    if(knots)for(int i=lo;i<j;i++){double L=x[j]-x[i],z=w[j]-w[i]; if(b[i]+L*L*L/12+z*z/L<=best){pr[j]=i;break;}}}
  if(knots){I k; for(int j=m-1;j>0;j=pr[j])k.push_back(t[j]); k.push_back(t[0]); knots->assign(k.rbegin(),k.rend());}
  return b[m-1];}
int main(int c,char**v){ int r=atoi(v[1]),R=atoi(v[2]),len=atoi(v[3]),np=atoi(v[4]); mt19937_64 g(atoi(v[5]));
  normal_distribution<double> N; uniform_real_distribution<double> U; int n=R*len,q=R/r; double d=1.0/R;
  vector<string> nm={"equal","gaps .5 1.5","gaps .1 1.9","gaps 1 1 1 1 16","random","1.6r and 0.4r"};
  int K=nm.size(); vector<vector<V>> S(K,vector<V>(np,V(4,0)));   // sum |k| a, sum a, sum |k|, count
  vector<V> E(K,V(np)); 
  for(int p=0;p<np;p++){ V W(n+1,0); for(int i=1;i<=n;i++)W[i]=W[i-1]+N(g)*sqrt(d);
    I all(n+1); for(int i=0;i<=n;i++)all[i]=i; I kn; double free_=opt(W,all,d,&kn);
    for(int m=0;m<K;m++){ I t; t.push_back(0); double x=U(g)*q*(m==3?4:2);
      if(m==5)x=0; vector<V> pat={{1},{.5,1.5},{.1,1.9},{.25,.25,.25,.25,4}}; int i=0;
      while(true){ double gap; if(m<4)gap=pat[m][i++%pat[m].size()]; else if(m==4)gap=-log(1-U(g));
        else gap=((int)(x*d))%2?1/1.6:1/0.4; 
        if(i>1||m>=4)x+=gap*q; int y=(int)floor(x+.5); if(y>=n)break; if(y>t.back())t.push_back(y);}
      t.push_back(n); E[m][p]=sqrt(r)*(opt(W,t,d,0)-free_)/len;
      vector<char> in(n+1,0); for(int y:t)in[y]=1;
      for(size_t j=1;j+1<kn.size();j++){ int A=kn[j-1],P=kn[j],B=kn[j+1]; double l=(P-A)*d,l2=(B-P)*d;
        if(l<EPS||l2<EPS)continue; double k=(W[B]-W[P])/l2-(W[P]-W[A])/l; if(fabs(k)<EPS||fabs(k)>1/EPS)continue;
        double a=1e300,s=k>0?1:-1; int z=(int)(ZETA*R);
        for(int y=max(0,P-z);y<=min(n,P+z);y++)if(in[y])a=min(a,s*(W[P]-W[y]));
        if(a>1e200)a=4/sqrt(r); S[m][p][0]+=fabs(k)*a*sqrt(r); S[m][p][1]+=a*sqrt(r); S[m][p][2]+=fabs(k); S[m][p][3]++; }}}
  printf("r %d  fine mesh %d  length %d  paths %d\n%-18s%12s%12s%12s%12s\n",r,R,len,np,"menu","weighted","plain","excess","ratio");
  for(int m=0;m<K;m++){ auto rat=[&](V a,V b){double x=0,y=0,s=0;for(int p=0;p<np;p++){x+=a[p];y+=b[p];}double q=x/y;
      for(int p=0;p<np;p++)s+=pow(a[p]-q*b[p],2);return pair<double,double>(q,sqrt(s)/fabs(y));};
    V a0(np),a1(np),a2(np),a3(np),one(np,1); for(int p=0;p<np;p++){a0[p]=S[m][p][0];a1[p]=S[m][p][1];a2[p]=S[m][p][2];a3[p]=S[m][p][3];}
    auto u=rat(a0,a2),w=rat(a1,a3),e=rat(E[m],one),h=rat(E[m],E[0]);
    printf("%-18s%12.3f%12.3f%12.4f%12.3f\n%-18s%12.3f%12.3f%12.4f%12.3f\n",nm[m].c_str(),u.first,w.first,e.first,h.first,"",u.second,w.second,e.second,h.second);
    if(m==0)printf("   (kinks counted: %.3f per unit length, sum of |kink| %.3f)\n",rat(a3,one).first/len,rat(a2,one).first/len);}
}
