// usage: sim n set(A|B) densityIndex reps seed out.bin response.txt
#include <bits/stdc++.h>
#include <omp.h>
using namespace std; typedef vector<double> V; const double pi=M_PI;
static double nor(double x,double m,double s){return exp(-.5*(x-m)*(x-m)/s/s)/(s*sqrt(2*pi));}
double dens(char S,int d,double x){ if(S=='A')switch(d){
 case 0:return .5+x; case 1:return exp(-3*x); case 2:return nor(x,.5,.15);
 case 3:return .1+.4*nor(x,.2,.06)+.3*nor(x,.5,.05)+.2*nor(x,.8,.04);
 case 4:return .7*12*x*(1-x)*(1-x)+.3*nor(x,.6,.015);
 case 5:return exp(-x)*(x>.4?2:1); case 6:return .2+1.6*(x<.3?x/.3:(1-x)/.7);
 case 7:return .6+.4*nor(x,.4,.05); case 8:return 1+.7*cos(2*pi*(2*x+2*x*x)+.5); case 9:return x*pow(1-x,4);}
 switch(d){case 0:return .1+.6*nor(x,.3,.12)+.3*nor(x,.75,.02); case 1:return .3+1/(1+exp(-(x-.6)/.02)); case 2:return exp(-8*x)+.6*exp(-5*(1-x))+.1;
 case 3:return exp(-fabs(x-.5)/.08)+.02; case 4:{double y=x+.02;return pow(y,-3)*exp(-.2/y);} case 5:return 1+.4*(x-.5);
 case 6:return .1+.25*(nor(x,.15,.05)+nor(x,.45,.035)+nor(x,.7,.025)+nor(x,.88,.0175)); case 7:return x<.5?.4+.8*x:1.6-1.2*(x-.5);} return 1;}
int n,G,W,NK,D=512; V RI; // RI: reversed G/len
double fit(const V&N,const V&Q,const V&T,V&O,vector<int>&p,V&b,int*nb=0){O[0]=0;for(int j=1;j<=G;j++){int a=max(0,j-W),m=j-a;const double*r=&RI[W-m],*o=&O[a],*nn=&N[a],*qq=&Q[a];double*bb=&b[0],Nj=N[j],Qj=Q[j],mn=1e300;
  #pragma omp simd reduction(min:mn)
  for(int i=0;i<m;i++){double y=Nj-nn[i];double u=o[i]+y*(y-2*(Qj-qq[i]))*r[i];bb[i]=u;mn=min(mn,u);} int i=0;while(bb[i]>mn)i++;O[j]=mn;p[j]=a+i;}
 double s=0;int c=0;for(int j=G;j;j=p[j]){int i=p[j];double y=N[j]-N[i];s+=y*(y-2*(T[j]-T[i]))*G/(j-i);c++;} if(nb)*nb=c;return s;}
V leff(const V&f){ // f on D cells
 V l(D);double fl=.02;for(int i=0;i<D;i++){double hi=max(f[i],0.),lo=hi,sm=hi;int a=i,b=i;double s=0,prev=0,ps=0;l[i]=.5;for(int k=1;k<=D/2;k++){ if(i-k>=0){a=i-k;double v=max(f[a],0.);hi=max(hi,v);lo=min(lo,v);sm+=v;} if(i+k<D){b=i+k;double v=max(f[b],0.);hi=max(hi,v);lo=min(lo,v);sm+=v;}
   s=(k)/(double)D;double cl=(b-a)/(double)D,hr=(hi-lo)/2*(2*s/cl);double z=n*s*hr*hr/max(sm/(b-a+1),fl); if(z>=1){double lp=k==1||prev<=0?log(max(z,1.))/3:0; if(k==1||prev<=0)l[i]=s*exp(-lp);else l[i]=exp(log(ps)+(log(s)-log(ps))*(0-log(prev))/(log(z)-log(prev)));break;} prev=z;ps=s;}}
 return l;}
struct L{int fam;double t;};
int main(int c,char**v){ n=atof(v[1]);char S=v[2][0];int d=atoi(v[3]),R=atoi(v[4]);long seed=atol(v[5]);G=n<=1000?2048:4096;double c3=cbrt(n);W=min(G,(int)(12/c3*G));RI.resize(W);for(int i=0;i<W;i++)RI[i]=(double)G/(W-i);
 V lw,lq;{ifstream f(v[7]);string s;while(getline(f,s))if(s.rfind("wave",0)==0){istringstream i(s);string k;double w,a,x,y,q;i>>k>>w>>a>>x>>y>>q;if(a==.2)lw.push_back(log(w)),lq.push_back(log(q));}}
 auto q=[&](double w){double l=log(w);if(l<=lw[0])return exp(lq[0]+2*(l-lw[0]));int m=lw.size()-1;if(l>=lw[m])return exp(lq[m]-(l-lw[m]));int i=upper_bound(lw.begin(),lw.end(),l)-lw.begin();return exp(lq[i-1]+(lq[i]-lq[i-1])*(l-lw[i-1])/(lw[i]-lw[i-1]));};
 // truth
 V fc(G),T(G+1);double tot=0,n2=0;for(int i=0;i<G;i++){double s=0;for(int k=0;k<16;k++){double z=dens(S,d,(i+(k+.5)/16)/G);s+=z/16;n2+=z*z/16/G;}fc[i]=s;tot+=s/G;}for(auto&x:fc)x/=tot;n2/=tot*tot;for(int i=0;i<G;i++)T[i+1]=T[i]+fc[i]/G;T[G]=1;
 int B=G/D;V fD(D);for(int i=0;i<G;i++)fD[i/B]+=fc[i]/B;V le=leff(fD);V w3(G);for(int i=0;i<G;i++)w3[i]=le[i/B]*le[i/B];
 // levels
 vector<L> lv;double hm=1/(16*c3)*.999;int nk=0;int top=0;while((2<<top)<=floor(c3+1e-9))top++;nk=top+2;for(int f=0;f<2;f++)for(int k=0;k<nk;k++)lv.push_back({f,pow(2,-k)/4});
 vector<int> M;for(int k=0;k<nk;k++)M.push_back(1<<k);for(int f=2;f<6;f++)for(int m:M)lv.push_back({f,(double)m});int NL=lv.size();
 NK=min(G/2,(int)(4.3/(pi*hm)));const int KP=min(512,NK),NC=2*KP;const int NA=max(NK,NC);int MM=M.back();
 vector<float> C((long)(NA+1)*G),Sn((long)(NA+1)*G);for(int k=0;k<=NA;k++)for(int i=0;i<G;i++){double a=pi*k*(i+.5)/G;C[(long)k*G+i]=cos(a);Sn[(long)k*G+i]=sin(a);}
 // Q basis: 1,x,x^2, then cosines, orthonormal on the mesh
 vector<V> E;{for(int k=0;k<MM+3;k++){V e(G);for(int i=0;i<G;i++){double x=(i+.5)/G;e[i]=k<3?pow(x-.5,k):C[(long)(k-2)*G+i];}for(int r=0;r<2;r++)for(auto&u:E){double s=0;for(int i=0;i<G;i++)s+=u[i]*e[i];s/=G;for(int i=0;i<G;i++)e[i]-=s*u[i];}double s=0;for(double z:e)s+=z*z/G;s=1/sqrt(s);for(auto&z:e)z*=s;E.push_back(e);}}
 vector<V> PL(MM+1,V(G));for(int i=0;i<G;i++){double y=2*(i+.5)/G-1,u=1,v=y;PL[0][i]=1;for(int k=1;k<=MM;k++){PL[k][i]=sqrt(2*k+1.)*v;double z=((2*k+1)*y*v-k*u)/(k+1);u=v;v=z;}}
 // kernel diagonals for reflected gaussian: K(x,x), d1 K, d11 K; L: diag
 vector<V> K0(nk,V(G)),K1(nk,V(G)),K2(nk,V(G)),L0(nk,V(G)),La(nk,V(G)),Lb(nk,V(G)),kk(nk),kj(nk);
 for(int l=0;l<nk;l++){double h=lv[l].t;for(int i=0;i<G;i++)K0[l][i]=1;for(int k=1;k<=NK;k++){double w=2*exp(-.5*pow(pi*k*h,2));if(w<1e-7)break;double a=pi*k;const float*cc=&C[(long)k*G],*s=&Sn[(long)k*G];for(int i=0;i<G;i++){K0[l][i]+=w*cc[i]*cc[i];K1[l][i]-=w*a*cc[i]*s[i];K2[l][i]-=w*a*a*cc[i]*cc[i];}}
  int m=min(G-1,(int)(4.5*h*G));kk[l].resize(2*m+1);kj[l].resize(2*m+1);for(int i=-m;i<=m;i++){double u=i/(h*G);kk[l][i+m]=nor(u,0,1)/h;kj[l][i+m]=u*nor(u,0,1)/h;}
  for(int i=0;i<G;i++){double A=-(i+.5)/G/h,Z=(1-(i+.5)/G)/h;auto P=[](double z){return .5*erfc(-z/sqrt(2.));};double s0=P(Z)-P(A),s1=nor(A,0,1)-nor(Z,0,1),s2=s0+A*nor(A,0,1)-Z*nor(Z,0,1),de=s0*s2-s1*s1;La[l][i]=s2/de;Lb[l][i]=-s1/de;L0[l][i]=La[l][i]*nor(0,0,1)/h;}}
 // formula 2 matrices
 const int NX=256,KQ=512,DE=1024;vector<float> A2((long)NX*KQ),C2((long)KQ*DE);for(int x=0;x<NX;x++)for(int k=1;k<=KQ;k++)A2[(long)x*KQ+k-1]=sqrt(q(pi*k*le[(2*x+1)*D/(2*NX)]))*cos(pi*k*(x+.5)/NX);for(int k=1;k<=KQ;k++)for(int i=0;i<DE;i++)C2[(long)(k-1)*DE+i]=2*cos(pi*k*(i+.5)/DE)/DE;
 const int F=12;double c5=.5*pow(n,-.2),c33=1/c3;V w5(G),w33(G);for(int i=0;i<G;i++){double l=le[i/B];w5[i]=pow(min(l,c5),2);w33[i]=pow(min(l,c33),2);}vector<float> out((long)R*(NL*F+2));
 #pragma omp parallel num_threads(2)
 {V N(G+1),Q(G+1),O(G+1),b(G+1),g(G),g1(G),g2(G),ct(G);vector<int>p(G+1);
 #pragma omp for schedule(dynamic)
 for(int r=0;r<R;r++){mt19937_64 rg(seed*1000003+r+1);{long left=n;double pp=1;for(int i=0;i<G;i++){double z=T[i+1]-T[i];long k=i==G-1?left:binomial_distribution<long>(left,min(1.,z/pp))(rg);ct[i]=(double)k/n;N[i+1]=N[i]+ct[i];left-=k;pp-=z;}}
  float*o=&out[(long)r*(NL*F+2)];int nb;o[0]=n2+fit(N,T,T,O,p,b,&nb);o[1]=nb;o+=2;
  V a(NA+1),dg(NA+1),qa(MM+3),qd(MM+3);for(int k=0;k<=NA;k++){const float*cc=&C[(long)k*G];double s=0,t=0;for(int i=0;i<G;i++)if(ct[i]){s+=ct[i]*cc[i];t+=ct[i]*cc[i]*cc[i];}a[k]=s*sqrt(2);dg[k]=2*t;}a[0]=dg[0]=1;
  for(int k=0;k<MM+3;k++)for(int i=0;i<G;i++)if(ct[i])qa[k]+=ct[i]*E[k][i],qd[k]+=ct[i]*E[k][i]*E[k][i];
  auto loo=[&](double cr,double di){return (n*cr-di)/(n-1.);};
  V wh;double best=1e300;vector<V> GK(nk),G1(nk),G2(nk);
  for(int l=0;l<NL;l++){int fam=lv[l].fam;double t=lv[l].t,cv=0,scv=NAN;fill(g.begin(),g.end(),0);
   if(fam==0||fam==3){int K=fam==3?(int)t:NK;fill(g.begin(),g.end(),1.);g1.assign(G,0);g2.assign(G,0);double in=1,cr=1,di=1,s1=0;for(int k=1;k<=K;k++){double w=fam==3?1:exp(-.5*pow(pi*k*t,2));if(w<1e-5)break;double u=w*a[k],pk=pi*k;in+=u*u;double cc=w*a[k]*a[k],dd=w*dg[k];cr+=cc;di+=dd;s1+=pk*pk*(u*u-2*loo(cc,dd));u*=sqrt(2);const float*cp=&C[(long)k*G],*sp=&Sn[(long)k*G];for(int i=0;i<G;i++)g[i]+=u*cp[i];if(fam==0)for(int i=0;i<G;i++)g1[i]-=u*pk*sp[i],g2[i]-=u*pk*pk*cp[i];}cv=in-2*loo(cr,di);scv=s1;if(fam==0){G1[l]=g1;G2[l]=g2;if(t>=.999/(8*c3)&&cv<best){best=cv;wh=g;}}}
   else if(fam==1){int k=l-nk,m=kk[k].size()/2;V A0(G),A1(G);for(int j=0;j<G;j++)if(ct[j]){int lo=max(0,j-m),hi=min(G-1,j+m);double z=ct[j];const double*u=&kk[k][0]+(m+j),*w=&kj[k][0]+(m+j);for(int i=lo;i<=hi;i++){A0[i]+=z*u[-i];A1[i]+=z*w[-i];}}double in=0,cr=0,di=0;for(int i=0;i<G;i++){g[i]=La[k][i]*A0[i]+Lb[k][i]*A1[i];in+=g[i]*g[i]/G;cr+=ct[i]*g[i];di+=ct[i]*L0[k][i];}cv=in-2*loo(cr,di);}
   else if(fam==2){int J=t,m=J+1;V rr(m),sd(m),so(m),iv(m),vv(m),dd(m);for(int i=0;i<G;i++)if(ct[i]){double y=(i+.5)/G*J;int k=y;double u=y-k,z=ct[i];rr[k]+=z*(1-u);rr[k+1]+=z*u;sd[k]+=z*(1-u)*(1-u);sd[k+1]+=z*u*u;so[k]+=z*u*(1-u);}
     iv[0]=.5;vv[0]=.5*rr[0];for(int i=1;i<=J;i++){iv[i]=1/((i==J?2:4)-iv[i-1]);vv[i]=(rr[i]-vv[i-1])*iv[i];}dd[J]=iv[J];for(int i=J-1;i>=0;i--){vv[i]-=iv[i]*vv[i+1];dd[i]=iv[i]*(1+iv[i]*dd[i+1]);}
     double in=0,di=0;for(int i=0;i<=J;i++){vv[i]*=6.*J;in+=vv[i]*rr[i];di+=6.*J*sd[i]*dd[i];if(i<J)di-=12.*J*so[i]*iv[i]*dd[i+1];}cv=in-2*loo(in,di);for(int i=0;i<G;i++){double y=(i+.5)/G*J;int k=y;g[i]=vv[k]+(y-k)*(vv[k+1]-vv[k]);}}
   else if(fam==5){double in=0,di=0;for(int k=0;k<=(int)t;k++){double u=0;for(int i=0;i<G;i++)if(ct[i])u+=ct[i]*PL[k][i],di+=ct[i]*PL[k][i]*PL[k][i];in+=u*u;for(int i=0;i<G;i++)g[i]+=u*PL[k][i];}cv=in-2*loo(in,di);}
   else {double in=0,di=0;for(int k=0;k<(int)t+3;k++){in+=qa[k]*qa[k];di+=qd[k];double u=qa[k];for(int i=0;i<G;i++)g[i]+=u*E[k][i];}cv=in-2*loo(in,di);}
   double is=0,sl=0,ws=0,wa=0,wb=0;for(int i=0;i<G;i++){double e=g[i]-fc[i];is+=e*e/G;Q[i+1]=Q[i]+g[i]/G;if(i){double z=(e-(g[i-1]-fc[i-1]))*G;sl+=z*z/G;ws+=z*z/G*w3[i];wa+=z*z/G*w5[i];wb+=z*z/G*w33[i];}}
   float eD[1024]={0},ek[512];for(int i=0;i<G;i++)eD[i/(G/DE)]+=(g[i]-fc[i])*DE/G;for(int k=0;k<KQ;k++){float s=0;const float*x=&C2[(long)k*DE];for(int i=0;i<DE;i++)s+=x[i]*eD[i];ek[k]=s;}double q2=0;for(int x=0;x<NX;x++){float s=0;const float*y=&A2[(long)x*KQ];for(int k=0;k<KQ;k++)s+=y[k]*ek[k];q2+=s*s/NX;}
   double H=n2+fit(N,Q,T,O,p,b,&nb);float*u=o+l*F;u[0]=cv;u[1]=is;u[2]=sl;u[3]=ws;u[4]=q2;u[5]=H;u[6]=scv;u[7]=NAN;u[8]=nb;u[9]=wa;u[10]=wb;u[11]=NAN;}
  // plug-in weighted slope CV for K; weight from the CV kernel estimate, smoothed twice by a box of width n^{-1/3}
  V gD(D);for(int i=0;i<G;i++)gD[i/B]+=wh[i]/B;V lh=leff(gD),w(G+1),w1(G);
  {vector<float> SS((long)KP*NX),P(NX),Mk(KP);for(int x=0;x<NX;x++)for(int k=1;k<=KP;k++)SS[(long)(k-1)*NX+x]=sqrt(q(pi*k*lh[(2*x+1)*D/(2*NX)]))*cos(pi*k*(x+.5)/NX);
   V H(KP+1);auto Ac=[&](int m){return m?a[m]/sqrt(2):1.;};
   for(int k=1;k<=KP;k++)for(int j=k;j<=KP;j++){float m=0;const float*y=&SS[(long)(k-1)*NX],*z=&SS[(long)(j-1)*NX];for(int x=0;x<NX;x++)m+=y[x]*z[x];double u=2*m/NX*(Ac(k+j)+Ac(j-k));H[k]+=u;if(j>k)H[j]+=u;}
   V tp(NX);for(int k=1;k<=KP;k++)for(int x=0;x<NX;x++)tp[x]+=sqrt(2)*a[k]*SS[(long)(k-1)*NX+x];
   for(int l=0;l<NL;l++)if(lv[l].fam==0||lv[l].fam==3){V tg(NX);double di=0;for(int k=1;k<=KP;k++){double wk=lv[l].fam==3?k<=lv[l].t:exp(-.5*pow(pi*k*lv[l].t,2));if(wk<1e-5)break;di+=wk*H[k];for(int x=0;x<NX;x++)tg[x]+=wk*sqrt(2)*a[k]*SS[(long)(k-1)*NX+x];}double A=0,X=0;for(int x=0;x<NX;x++)A+=tg[x]*tg[x]/NX,X+=tg[x]*tp[x]/NX;o[l*F+11]=A-2*loo(X,di);}}
for(auto&z:lh)z*=z;int hb=max(1,(int)(.5/c3*D));for(int s=0;s<2;s++){V z=lh;for(int i=0;i<D;i++){int A=max(0,i-hb),Z=min(D-1,i+hb);double y=0;for(int j=A;j<=Z;j++)y+=z[j];lh[i]=y/(Z-A+1);}}
  for(int i=0;i<G;i++){double y=(i+.5)/B-.5;int k=min(max((int)floor(y),0),D-2);w[i]=lh[k]+min(max(y-k,0.),1.)*(lh[k+1]-lh[k]);w1[i]=(lh[k+1]-lh[k])*D;}
  for(int l=0;l<nk;l++){double A=0,X=0,Y=0;for(int i=0;i<G;i++){A+=w[i]*G1[l][i]*G1[l][i]/G;if(ct[i]){X+=ct[i]*(w1[i]*G1[l][i]+w[i]*G2[l][i]);Y+=ct[i]*(w1[i]*K1[l][i]+w[i]*K2[l][i]);}}o[l*F+7]=A+2*loo(X,Y);}
 }}
 FILE*f=fopen(v[6],"wb");int hd[5]={n,R,NL,F,G};fwrite(hd,4,5,f);for(auto&z:lv){float x[2]={(float)z.fam,(float)z.t};fwrite(x,4,2,f);}fwrite(out.data(),4,out.size(),f);fclose(f);}
