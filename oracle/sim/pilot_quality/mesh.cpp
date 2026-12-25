// The model of response.cpp on several meshes at once, with paired steps between them. Written by a referee.
// Arguments: finest mesh, paths, length, longest bin, seed, mode (tilt | t2 | hf | misc), meshes
#include <bits/stdc++.h>
using namespace std;typedef vector<double> V;
struct E{string k;double w,a;};
int main(int c,char**v){const int MF=atoi(v[1]),R=atoi(v[2]),L=atoi(v[3]);const double cap=atof(v[4]);const int s0=atoi(v[5]);string mode=v[6];vector<int>Ms;for(int i=7;i<c;i++)Ms.push_back(atoi(v[i]));
 vector<E> es;
 if(mode=="hf")for(double w:{.4,1.6,5.,8.,12.,20.,40.})for(double a:{.1,.2})es.push_back({"wave",w,a});
 if(mode=="tilt"){for(double s:{.025,.05,.1,.2}){es.push_back({"tilt",0,s});es.push_back({"tilt",0,-s});}for(double w:{.05,.1,.15,.2,.3,.4})es.push_back({"wave",w,.15/max(w,.15)*.15/.15*.15});}
 if(mode=="t2"){es.push_back({"tilt",0,.1});es.push_back({"tilt",0,-.1});for(double w:{5.,12.,20.,40.})es.push_back({"wave",w,.1});}
 if(mode=="misc"){for(double b:{.5,1.,2.,3.,4.})for(double z:{0.,1.}){es.push_back({"kern",b,z});}for(double a:{.1,.2})es.push_back({"white",0,a});}
 int m=es.size(),K=Ms.size();const double A=20,Z=L-20;
 vector<vector<V>> X(K,vector<V>(m+1,V(R))),T=X;vector<V> cnt(K,V(4));vector<V> ed(K,V(4));
 #pragma omp parallel for schedule(dynamic) num_threads(2)
 for(int r=0;r<R;r++){mt19937_64 g(s0+r);normal_distribution<double>z;uniform_real_distribution<double>U(0,2*M_PI);
  int NF=L*MF;V bf(NF),ff(NF);for(int i=0;i<NF;i++){bf[i]=z(g)/sqrt(MF);ff[i]=z(g)/sqrt(MF);}double p1=U(g);
  for(int k=0;k<K;k++){const int M=Ms[k],N=L*M,W=cap*M,q=MF/M;const double d=1./M;V Y(N+1),Q(N+1),en(N+1),H(N),H0,Bw(N+1),b(N),f(N),O(N+1),buf(W+1),inv(W+1);vector<int>p(N+1);
   for(int i=1;i<=W;i++)inv[W-i]=1/(i*d); // inv idx: i=j-W+x -> len W-x
   for(int i=0;i<N;i++){for(int j=0;j<q;j++)b[i]+=bf[i*q+j],f[i]+=ff[i*q+j];Bw[i+1]=Bw[i]+b[i];Y[i+1]=Bw[i+1]+pow((i+1)*d,2)/2;}
   double GH=0,e1=0,e2=0,e3=0,ne=0;
   auto run=[&]{for(int i=0;i<=N;i++)Q[i]=pow(i*d,2)/2+en[i];
    for(int j=1;j<=N;j++){int lo=max(0,j-W),n=j-lo;const double*yy=&Y[lo],*qq=&Q[lo],*oo=&O[lo],*iv=&inv[W-n];double*u=&buf[0];double Yj=Y[j],Qj=Q[j],mn=1e300;
     #pragma omp simd reduction(min:mn)
     for(int i=0;i<n;i++){double y=Yj-yy[i];u[i]=oo[i]+y*(y-2*(Qj-qq[i]))*iv[i];mn=min(mn,u[i]);}
     int l=0;while(u[l]!=mn)l++;O[j]=mn;p[j]=lo+l;}
    double s=0;GH=0;e1=e2=e3=ne=0;double ph=0,pn=0;for(int j=N;j;j=p[j]){int i=p[j];double len=(j-i)*d,h=(Y[j]-Y[i])/len;fill(H.begin()+i,H.begin()+j,h);double x=max(i*d,A),y=min(j*d,Z);if(y>x)s+=(pow(y-h,3)-pow(x-h,3))/3;
     int a0=max(i,(int)(A*M)),b0=min(j,(int)(Z*M));for(int t=a0;t<b0;t++)GH+=(.5*(Y[t]+Y[t+1])-Y[i]-h*(t+.5-i)*d)*d;
     double nn=(Bw[j]-Bw[i])/len;if(j<Z*M&&i>A*M){double J=ph-h,D=pn-nn;ne++;e1+=J*J;if(fabs(D)<.1)e2+=J*J/.1;if(len>cap-1e-9)e3++; }ph=h;pn=nn;}
    GH/=Z-A;return s/(Z-A);};
   X[k][m][r]=run();T[k][m][r]=GH;H0=H;
   #pragma omp critical
   {ed[k][0]+=ne/(Z-A)/R;ed[k][1]+=e1/(Z-A)/R;ed[k][2]+=e2/(Z-A)/R;ed[k][3]+=e3/(Z-A)/R;}
   for(int y=0;y<m;y++){auto&S=es[y];V e(N);
    if(S.k=="tilt")for(int i=0;i<=N;i++)en[i]=S.a*pow(i*d,2)/2;
    if(S.k=="wave")for(int i=0;i<=N;i++)en[i]=-S.a/S.w*cos(S.w*i*d+p1);
    if(S.k=="white"){en[0]=0;for(int i=0;i<N;i++)en[i+1]=en[i]+S.a*f[i];}
    if(S.k=="kern"){const V&n=S.a==0?b:f;int KK=5*S.w*M;V w(KK+1);for(int i=0;i<=KK;i++)w[i]=exp(-.5*pow(i*d/S.w,2))/(S.w*sqrt(2*M_PI));en[0]=0;
      for(int i=0;i<N;i++){double s=0;for(int j=max(0,i-KK);j<min(N,i+KK+1);j++)s+=w[abs(i-j)]*n[j];en[i+1]=en[i]+s*d;}}
    X[k][y][r]=run();T[k][y][r]=GH;
    if(S.k!="tilt"){double u=0;for(int i=A*M;i<Z*M;i++)u+=(H[i]-H0[i])*(en[i+1]-en[i]);T[k][y][r]=u/(Z-A);}}}}
 auto ms=[&](const V&x){double a=0,b=0;for(double y:x)a+=y/R,b+=y*y/R;return make_pair(a,sqrt((b-a*a)/R));};
 printf("# %s MF=%d R=%d L=%d cap=%g seed=%d\n",mode.c_str(),MF,R,L,cap,s0);
 for(int k=0;k<K;k++){auto o=ms(X[k][m]);printf("M=%d oracle %.4f (%.4f) edges/len %.4f sumJ2 %.4f J2 densD0 %.4f capfrac %.6f\n",Ms[k],o.first,o.second,ed[k][0],ed[k][1],ed[k][2],ed[k][3]);}
 for(int y=0;y<m;y++){auto&S=es[y];if(S.k=="tilt"&&S.a<0)continue;V tp;for(int k=0;k<K;k++){V x(R),t(R),x3(R);double sc=S.k=="tilt"?S.a*S.a:S.k=="wave"?S.a*S.a/2:S.k=="white"?S.a*S.a:1;
   for(int r=0;r<R;r++){if(S.k=="tilt"){x[r]=((X[k][y][r]+X[k][y+1][r])/2-X[k][m][r])/sc;t[r]=(T[k][y][r]-T[k][y+1][r])/2/S.a;x3[r]=(X[k][y][r]-X[k][y+1][r])/2/pow(S.a,3);}else x[r]=(X[k][y][r]-X[k][m][r])/sc,t[r]=T[k][y][r]/sc;}
   auto a=ms(x),b=ms(t),q=ms(x3);if(k){V dd(R);for(int r=0;r<R;r++)dd[r]=t[r]-tp[r];auto z=ms(dd);printf("  [paired trace step %.4f (%.4f)]\n",z.first,z.second);}tp=t;printf("%-5s %5g %6.3f M=%-4d excess %8.4f (%.4f) trace %8.4f (%.4f)",S.k.c_str(),S.w,S.a,Ms[k],a.first,a.second,b.first,b.second);
   if(S.k=="tilt")printf(" cubic %.2f (%.2f)",q.first,q.second);if(S.k=="wave"&&S.w<=.4)printf(" /w2: %.3f (%.3f) %.3f (%.3f)",a.first/S.w/S.w,a.second/S.w/S.w,b.first/S.w/S.w,b.second/S.w/S.w);puts("");}}}
