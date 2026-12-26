// data-grown tree (largest T^2/(pql) of M candidates) down to length h; best pruning with f known, and penalised pruning
#include <bits/stdc++.h>
using namespace std; mt19937_64 rng; normal_distribution<double> N; uniform_real_distribution<double> U;
map<double,double> W; int M; double h; vector<double> lam; int nl;
double at(double x){auto r=W.lower_bound(x);if(r->first==x)return r->second;auto l=prev(r);double a=l->first,b=r->first,t=(x-a)/(b-a),w=l->second*(1-t)+r->second*t+sqrt((x-a)*(b-x)/(b-a))*N(rng);W.emplace_hint(r,x,w);return w;}
struct R{double opt;vector<double> g,c,s,n;};
R go(double a,double b){double l=b-a,wa=at(a),w=at(b)-wa,c=l*l*l/12+w*w/l;R r{c,vector<double>(nl,0.),vector<double>(nl,c),vector<double>(nl,c),vector<double>(nl,1)};if(l<h)return r;
 double best=-1,cut=0;for(int j=0;j<M;j++){double x=a+l*U(rng),p=(x-a)/l,q=1-p;if(p*q<=1e-9)continue;double T=at(x)-wa-p*w-l*l*p*q/2,s=T*T/(l*p*q);if(s>best)best=s,cut=x;}
 R u=go(a,cut),v=go(cut,b);r.opt=min(c,u.opt+v.opt);
 for(int i=0;i<nl;i++){double G=best-lam[i]+u.g[i]+v.g[i];if(G>0){r.g[i]=G;r.c[i]=u.c[i]+v.c[i];r.n[i]=u.n[i]+v.n[i];} if(best>lam[i])r.s[i]=u.s[i]+v.s[i];}return r;}
int main(int c,char**v){M=atoi(v[1]);double L=atof(v[2]);h=atof(v[3]);int reps=atoi(v[4]);rng.seed(atoi(v[5]));lam={2,3,4,5,6,8,10,12};nl=lam.size();
 vector<double> s(1+3*nl),t(1+3*nl);for(int i=0;i<reps;i++){W.clear();double l=L*pow(2,U(rng));W[0]=0;W[l]=sqrt(l)*N(rng);R r=go(0,l);auto add=[&](int k,double z){z/=l;s[k]+=z;t[k]+=z*z;};add(0,r.opt);for(int k=0;k<nl;k++){add(1+k,r.c[k]);add(1+nl+k,r.s[k]);add(1+2*nl+k,r.n[k]);}}
 auto e=[&](int k){return sqrt((t[k]/reps-s[k]*s[k]/reps/reps)/reps);};printf("M=%d L=%g h=%g opt %.4f (%.4f)\n",M,L,h,s[0]/reps,e(0));
 for(int k=0;k<nl;k++)printf("  lam %g pen %.3f (%.3f) stop %.3f bins %.2f\n",lam[k],s[1+k]/reps,e(1+k),s[1+nl+k]/reps,s[1+2*nl+k]/reps);}
