// Three checks for few-cuts.md. Paths are simple random walks, so that level crossings are exact.
// Compile with g++ -O3 -march=native -ffast-math. Usage: few-cuts price 1536 20, few-cuts zeros, few-cuts detour. Output: few-cuts.txt
#include <bits/stdc++.h>
using namespace std; typedef double D; mt19937_64 R(7);
int main(int c,char**v){ string m=c>1?v[1]:"";
 if(m=="price"){ // free optimum with a price th per knot: excess and number of knots per unit length
  D hi=c>2?atof(v[2]):1024; int L=32,n=L*hi,mx=5*hi,rep=c>3?atoi(v[3]):24; D h=1/hi;
  vector<D> th={0}; for(int i=0;i<=12;i++) th.push_back(0.3*pow(10,-0.5*i));
  vector<D> sf(th.size()),s2(th.size()),sn(th.size());
  vector<float> il(mx+1); vector<D> bi(mx+1);
  for(int i=1;i<=mx;i++){il[i]=1.0/i;bi[i]=pow(i*h,3)/12;}
  for(int r=0;r<rep;r++){ vector<D> W(n+1,0); for(int i=0;i<n;i++)W[i+1]=W[i]+((R()>>40)&1?1:-1);
   D base=0; for(size_t k=0;k<th.size();k++){ vector<D> V(n+1,1e18); vector<int> N(n+1,0); V[0]=-th[k];
    for(int j=1;j<=n;j++){ D b=1e18;int a=0; int lo=max(0,j-mx);
      static D tmp[1<<15]; for(int i=lo;i<j;i++){D d=W[j]-W[i]; tmp[i-lo]=V[i]+d*d/(j-i)+bi[j-i];}
      for(int i=lo;i<j;i++) if(tmp[i-lo]<b){b=tmp[i-lo];a=i;}
      V[j]=b+th[k];N[j]=N[a]+1;}
    if(k==0)base=V[n]; D e=(V[n]-base)/L; sf[k]+=e; s2[k]+=e*e; sn[k]+=(N[n]-1.0)/L; } }
  printf("h=1/%g paths=%d\n theta  excess  se  knots/length  slope_excess slope_knots\n",hi,rep);
  for(size_t k=1;k<th.size();k++){ D e=sf[k]/rep,se=sqrt(max(0.,s2[k]/rep-e*e)/rep);
   printf("%9.2e %9.3e %8.1e %7.3f",th[k],e,se,sn[k]/rep);
   if(k>1) printf("  %6.3f %6.3f",log(sf[k-1]/sf[k])/log(th[k-1]/th[k]),log(sn[k-1]/sn[k])/log(th[k-1]/th[k])); puts(""); } }
 if(m=="zeros"){ // bridge of length lam: is cutting at all zeros optimal? and price of using few knots
  int n=3000,rep=200; for(D lam:{1.,.5,.25,.125}){ int eq=0; D h=lam/n; vector<D> res(4,0); D zs=0;
   for(int r=0;r<rep;r++){ vector<int> s(n); for(int i=0;i<n;i++)s[i]=i<n/2?1:-1; shuffle(s.begin(),s.end(),R);
    vector<D> W(n+1,0); for(int i=0;i<n;i++)W[i+1]=W[i]+s[i]; D z=0;int last=0; for(int i=1;i<=n;i++)if(W[i]==0){z+=pow((i-last)*h,3)/12;last=i;}
    vector<D> V(n+1,1e18);V[0]=0; for(int j=1;j<=n;j++)for(int i=0;i<j;i++){D d=W[j]-W[i];V[j]=min(V[j],V[i]+d*d/(j-i)+pow((j-i)*h,1)*(j-i)*h*(j-i)*h/12);}
    if(V[n]>z*(1-1e-9))eq++; zs+=z; }
   printf("length %.3f: cutting at the zeros is optimal in %d of %d bridges; (1-share)/length^1.5 = %.2f\n",lam,eq,rep,(1-eq/(D)rep)/pow(lam,1.5)); } }
 if(m=="detour"){ // D a walk on [0,1/2], D(0)=0, node [0,3], q places. A detour is a cut with D^2/cell <= (g*3/q)^2.
  // How often does a tree with at most mm detours have a place within 0.02/q of a random target in [1.2,2.7]?
  // "if spread" is the share expected if all ends reached gave independent uniform places.
  for(int q:{200,400}) for(D g:{2.,8.,16.}){ D b=3; int Q=q+1,rep=400,n=1<<22; vector<D> hit(4,0),ends(4,0),pred(4,0); D eta=0.02/q;
   for(int r=0;r<rep;r++){ static vector<float> W; W.assign(n/2+1,0); D h=1.0/n,w=0,sh=sqrt(h); unsigned long long z=0; for(int i=0;i<n/2;i++){if(i%64==0)z=R(); w+=(z&1)?sh:-sh; z>>=1; W[i+1]=w;}
    D tol=g*b/q,x=1.2+1.5*(R()%1000000)/1e6; vector<D> A={0}; bool ok=false; D tot=0;
    for(int st=0;st<4;st++){ for(D a:A){D k=round((x-a)/(b-a)*Q); if(fabs(a+k/Q*(b-a)-x)<=eta)ok=true;}
     tot+=A.size(); hit[st]+=ok; ends[st]+=A.size(); pred[st]+=1-exp(-tot*2*eta*Q/b);
     vector<D> B; for(D a:A)for(int k=1;k<Q;k++){D t=a+(b-a)*k/Q; if(t>=.5)break; D d=W[(int)(t*n)]-W[(int)(a*n)]; if(d*d/(t-a)<=tol*tol)B.push_back(t);}
     sort(B.begin(),B.end()); A.clear(); for(D t:B) if(A.empty()||t-A.back()>1e-10)A.push_back(t); } }
   printf("q=%d g=%g:",q,g); for(int s=0;s<4;s++)printf("  m=%d ends %.1f hit %.3f if spread %.3f;",s,ends[s]/rep,hit[s]/rep,pred[s]/rep); puts(""); } }
}
