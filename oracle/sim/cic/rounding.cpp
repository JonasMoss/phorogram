// Block width in oracle/notes/one-sample-cic.md, "Rounding the block width". Written by the AI referee.
// g++ -O3 -std=c++17 -fopenmp rounding.cpp; ./a.out 32 1 4 1500 0 4242 (mode 0 rounds the width, mode 1 does not).
// Independent check. Raw observations, f=1/2+x. Args: q c r reps mode(0: B=round, 1: exact w_b, nearest j)
// modes 2: B=round, nearest j; 3: exact w_b, interpolation. Optional 6th arg: seed.
#include <bits/stdc++.h>
using namespace std; typedef vector<double> V;
double F(double x){return x*(1+x)/2;}
struct Fit{V R,cuts; vector<vector<int>> c; V g; };
// grid points g, floor in grid steps r (last cell may be short: compare lengths)
struct Fits{V g; vector<vector<int>> cut; V train; int K;};
Fits fit(const V&g,int r,int K,const V&P){ int m=g.size()-1; Fits f; f.g=g;f.K=K; f.cut.resize(K+1); f.train.assign(K+1,0);
 const double I=1e100; vector<V> C(K+1,V(m+1,I)); vector<vector<int>> A(K+1,vector<int>(m+1,-1)); C[0][0]=0;
 for(int k=1;k<=K;k++)for(int j=k*r;j<=m;j++)for(int i=(k-1)*r;i<=j-r;i++){ if(C[k-1][i]>=I)continue; double v=P[j]-P[i],s=C[k-1][i]-v*v/(g[j]-g[i]); if(s<C[k][j]){C[k][j]=s;A[k][j]=i;}}
 for(int k=1;k<=K;k++){f.train[k]=C[k][m]; int j=m; f.cut[k]={m}; for(int a=k;a>0;a--){j=A[a][j]; f.cut[k].push_back(j);} reverse(f.cut[k].begin(),f.cut[k].end());}
 return f;}
V cdf(const V&x,const V&g){V P; for(double t:g)P.push_back(t>=1?1.:double(lower_bound(x.begin(),x.end(),t)-x.begin())/x.size());return P;}
double loss(const Fits&f,int k,const V&P){double s=0;for(int a=1;a<=k;a++){int i=f.cut[k][a-1],j=f.cut[k][a];double l=f.g[j]-f.g[i],h=(P[j]-P[i])/l,m=(F(f.g[j])-F(f.g[i]))/l;s+=l*l*l/12+l*(h-m)*(h-m);}return s;}
V grid(double sp){V g;for(int i=0;i*sp<1-1e-9;i++)g.push_back(i*sp);g.push_back(1);return g;}
int main(int c_,char**v){int q=atoi(v[1]);double c=atof(v[2]);int r=atoi(v[3]),reps=atoi(v[4]),mode=atoi(v[5]);int n=q*q*q;long seed=c_>6?atol(v[6]):777;double s=q*q;double w=c/q;int T=floor(1/w+1e-9);
 double wb=(mode==1||mode==3)?w*cbrt(2.):1./round(T/cbrt(2.)); int Tb=floor(1/wb+1e-9); V gf=grid(w/r),gb=grid(wb/r);
 int NC=7; vector<V> res(reps); V og(T+1),oe(T+1),oe2(T+1),mx(1);
 #pragma omp parallel for num_threads(2)
 for(int it=0;it<reps;it++){mt19937_64 R(seed+it*1000003ULL);uniform_real_distribution<double>u;vector<V> bl(8);V all; for(auto&b:bl){for(int i=0;i<n/8;i++)b.push_back(-.5+sqrt(.25+2*u(R)));all.insert(all.end(),b.begin(),b.end());}
  double fsum=0;for(double x:all)fsum+=.5+x; double Rnf=13./12-2*fsum/n; sort(all.begin(),all.end()); V P=cdf(all,gf);Fits ff=fit(gf,r,T,P);
  V D(T+1),pen1(T+1),pen7(T+1),G(T+1);for(int k=1;k<=T;k++){D[k]=s*loss(ff,k,P);G[k]=D[k]-s*(ff.train[k]-Rnf);}
  for(int m=1;m<8;m++){V X,Y;for(int h=0;h<8;h++){auto&Z=__builtin_parity(m&h)?X:Y;Z.insert(Z.end(),bl[h].begin(),bl[h].end());}sort(X.begin(),X.end());sort(Y.begin(),Y.end());V PX=cdf(X,gb),PY=cdf(Y,gb);Fits a=fit(gb,r,Tb,PX),b=fit(gb,r,Tb,PY);
   V U(Tb+1);for(int j=1;j<=Tb;j++){double t=0;for(int e=1;e<=j;e++){int i=a.cut[j][e-1],l=a.cut[j][e];t+=(PX[l]-PX[i])*((PX[l]-PX[i])-(PY[l]-PY[i]))/(gb[l]-gb[i]);i=b.cut[j][e-1],l=b.cut[j][e];t-=(PY[l]-PY[i])*((PX[l]-PX[i])-(PY[l]-PY[i]))/(gb[l]-gb[i]);}U[j]=t;}
   for(int k=1;k<=T;k++){double z=k*w/wb;double val; if(mode==1||mode==2){int j=min(Tb,max(1,(int)lround(z)));val=U[j];}else{z=min(max(z,1.),(double)Tb);int l=z+1e-9;int h=min(l+1,Tb);val=U[l]+(z-l)*(U[h]-U[l]);}
    val*=s*.5*wb/w; if(m==1)pen1[k]=val; pen7[k]+=val/7;}}
  auto sel=[&](const V&p){int a=1;for(int k=1;k<=T;k++)if(s*ff.train[k]+p[k]<s*ff.train[a]+p[a])a=k;return a;};
  int a=sel(pen1),b=sel(pen7),o=min_element(D.begin()+1,D.end())-D.begin();
  double be=1e9,el=0,hl=1e9;for(int k=1;k<=T;k++){double ss=0,l=1./(12.*k*k);for(int i=1;i<=k;i++){double x0=double(i-1)/k,x1=double(i)/k;double p=((i==k?all.end():lower_bound(all.begin(),all.end(),x1))-lower_bound(all.begin(),all.end(),x0))/double(n);ss+=p*p*k;l+=k*pow(p-F(x1)+F(x0),2);}if(s*(-ss+2.*k/n)<be){be=s*(-ss+2.*k/n);el=s*l;}hl=min(hl,s*l);}
  double both=be<s*ff.train[b]+pen7[b]?el:D[b];
  res[it]={D[a],D[b],D[o],el,both,min(hl,D[o]),pen1[T/2],pen7[T/2],G[T/2]};
  #pragma omp critical
  for(int k=1;k<=T;k++){og[k]+=G[k]/reps;oe[k]+=pen1[k]/reps;oe2[k]+=pen1[k]*pen1[k]/reps;}}
 const char*nm[]={"CIC1","CIC7","hind","equal","both","joint","mid1","mid7","midgap"};printf("n=%d c=%g r=%d mode=%d T=%d Tb=%d\n",n,c,r,mode,T,Tb);
 for(int i=0;i<9;i++){double m=0,m2=0;for(auto&x:res){m+=x[i]/reps;m2+=x[i]*x[i]/reps;}printf("%s %.3f sd %.3f se %.4f\n",nm[i],m,sqrt(m2-m*m),sqrt((m2-m*m)/reps));}
 puts("k full-optimism pair-mean pair-sd (min f)(k-1)/(T c)");for(int k:{1,2,3,4,T/4,3*T/8,T/2,5*T/8,3*T/4,7*T/8,T-1,T})printf("%d %.3f %.3f %.3f %.3f\n",k,og[k],oe[k],sqrt(max(0.,oe2[k]-oe[k]*oe[k])),.5*(k-1)/T/c);
}
