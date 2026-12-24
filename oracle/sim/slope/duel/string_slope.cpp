// Taut string with a finite slope: the string gives the monotone stretches, windows of 2k+1 string
// pieces inside a stretch give the size of the slope, then the slope criterion is minimized.
// "+z": the size plus z standard errors. "cv": k by 5-fold cross-validation of the final histogram.
// Arguments: density n G samples dir [seed]. Seed 0 tries every k. Other seeds use k = round(n^{1/6}).
// Samples, grid and competitors are those of duel.cpp.
#include <bits/stdc++.h>
using namespace std; typedef vector<double> V;const int Z=65536;
int main(int c,char**v){string dn=v[1];int n=atof(v[2]),G=atoi(v[3]),R=atoi(v[4]);string dir=v[5];int seed=c>6?atoi(v[6]):0;bool all=!seed;
 mt19937_64 g(hash<string>{}(dn)+n+1000003ull*seed);uniform_real_distribution<double>U;
 auto ga=[](double x,double m,double s){return exp(-.5*pow((x-m)/s,2))/s;};
 V X={0,.2,.35,.7,1},Y={.3,1.8,.6,1.6,.4};
 auto f0=[&](double x)->double{if(dn=="linear")return 2*x;if(dn=="exponential")return exp(-5*x);if(dn=="normal")return ga(x,.5,.15);
  if(dn=="laplace")return exp(-fabs(x-.5)/.1);if(dn=="cosine")return 1+.8*cos(2*M_PI*x);if(dn=="wave")return 1+.8*cos(4*M_PI*x);
  if(dn=="bimodal")return .6*ga(x,.3,.12)+.4*ga(x,.72,.05);
  int i=0;while(i<3&&x>X[i+1])i++;return Y[i]+(Y[i+1]-Y[i])/(X[i+1]-X[i])*(x-X[i]);};
 V C(Z+1,0.);for(int i=0;i<Z;i++)C[i+1]=C[i]+(f0((double)i/Z)+4*f0((i+.5)/Z)+f0((i+1.)/Z))/6/Z;
 double tot=C[Z],n2=0;for(auto&x:C)x/=tot;
 for(int i=0;i<Z;i++){double a=f0((double)i/Z)/tot,m=f0((i+.5)/Z)/tot,b=f0((i+1.)/Z)/tot;n2+=(a*a+4*m*m+b*b)/6/Z;}
 double T=cbrt(n),d=1./G,cap=min(1.,12/T);V F(G+1),ft(G+1);
 for(int i=0;i<=G;i++)F[i]=C[i*(Z/G)],ft[i]=f0(i*d)/tot;
 ofstream out(dir+"/"+dn+"_"+to_string(n)+".csv");
 for(int q=0;q<R;q++){V N(G+1,0.);vector<int>k(G,0);const int A=5;vector<vector<int>>kf(A,vector<int>(G,0));
  for(int l=0;l<n;l++){double u=U(g);int i=upper_bound(C.begin(),C.end(),u)-C.begin()-1;i=min(i,Z-1);
   double y=min((i+(u-C[i])/(C[i+1]-C[i]))/Z,1-1e-12);k[(int)(y*G)]++;kf[l%A][(int)(y*G)]++;}
  for(int i=0;i<G;i++)N[i+1]=N[i]+k[i]/(double)n;
  // minimize int H^2 - 2 int H g over bins of at most cap, P = integral of g
  V O(G+1),inv(G+1);vector<int>p(G+1);for(int i=1;i<=G;i++)inv[i]=1/(i*d);
  auto fit=[&](const V&N,const V&P){int W=max(1,min(G,(int)(cap*G)));O[0]=0;
   for(int j=1;j<=G;j++){double m=1e300,Nj=N[j],Pj=P[j];int lo=max(0,j-W);
    for(int i=lo;i<j;i++){double D=Nj-N[i],z=O[i]+D*inv[j-i]*(D-2*(Pj-P[i]));m=min(m,z);}
    O[j]=m;for(int i=lo;i<j;i++){double D=Nj-N[i],z=O[i]+D*inv[j-i]*(D-2*(Pj-P[i]));if(z<=m+1e-13){p[j]=i;break;}}}
   vector<int>e{G};while(e.back()>0)e.push_back(p[e.back()]);reverse(e.begin(),e.end());return e;};
  auto put=[&](string s,const vector<int>&e){double L=n2;for(size_t i=1;i<e.size();i++){double D=N[e[i]]-N[e[i-1]],h=D*inv[e[i]-e[i-1]];
    L+=h*D-2*h*(F[e[i]]-F[e[i-1]]);}out<<dn<<","<<n<<","<<q<<","<<s<<","<<L*T*T<<","<<e.size()-1<<"\n";};
  put("oracle",fit(N,F));
  // cosine series, number of terms by leave-one-out
  {int K=T+1e-9,m1=1;V cc(K+1,0.);double b1=1e300,s1=0;for(int j=1;j<=K;j++){double a=0,b=0;
    for(int i=0;i<G;i++)if(k[i]){double z=sqrt(2.)*cos(M_PI*j*(i+.5)*d);a+=k[i]*z;b+=k[i]*z*z;}
    cc[j]=a/n;s1+=1./n-(a*a-b)/(n*(n-1.));if(s1<b1)b1=s1,m1=j;}
   V P(G+1);for(int i=0;i<=G;i++){double z=i*d,y=z;for(int j=1;j<=m1;j++)y+=cc[j]*sqrt(2.)*sin(M_PI*j*z)/(M_PI*j);P[i]=y;}
   put("cosine pilot",fit(N,P));}
  // P(k,data,z): integral of the pilot from the string of the sample N of size n
  struct Str{vector<int>e;int parts;function<V(int,bool,double)>P;};
  auto mk=[&](const V&N,double n,double rad){double ep=rad/sqrt(n);vector<int>e{0};V y{0.};double y0=0;int s=0;
   while(s<G){double L=-1e300,H=1e300;int iL=s,iH=s;bool cut=false;
    for(int j=s+1;j<=G;j++){double lo=N[j]-ep,hi=N[j]+ep;if(j==G)lo=hi=1;double a=(lo-y0)/(j-s),b=(hi-y0)/(j-s);
     if(a>H){s=iH;y0=N[s]+ep;cut=true;break;}if(b<L){s=iL;y0=N[s]-ep;cut=true;break;}
     if(a>=L){L=a;iL=j;}if(b<=H){H=b;iH=j;}}
    if(!cut)s=G,y0=1;e.push_back(s);y.push_back(y0);}
   int B=e.size()-1;V h(B);for(int i=0;i<B;i++)h[i]=(y[i+1]-y[i])*inv[e[i+1]-e[i]];
   // moments of the string and of the sample, for least squares slopes on windows
   V S(G+1),MS(G+1,0.),MN(G+1,0.);for(int i=0;i<B;i++)for(int j=e[i];j<=e[i+1];j++)S[j]=y[i]+h[i]*(j-e[i])*d;
   for(int j=0;j<G;j++){double x=(j+.5)*d;MS[j+1]=MS[j]+x*(S[j+1]-S[j]);MN[j+1]=MN[j]+x*(N[j+1]-N[j]);}
   // monotone stretches end in the middle of the extreme pieces
   struct St{vector<int>k;int sg;};vector<St>st;{St t{{0},0};
    for(int i=0;i<B;i++){int l=i?(h[i]>h[i-1]?1:-1):0,r=i+1<B?(h[i+1]>h[i]?1:-1):0;
     if(l)t.sg=l;if(l&&r&&l!=r){int m=(e[i]+e[i+1])/2;t.k.push_back(m);st.push_back(t);t={{m},0};}t.k.push_back(e[i+1]);}
    st.push_back(t);}
   return Str{e,(int)st.size(),[=,&G,&d](int kk,bool data,double se){const V&A=data?N:S,&M=data?MN:MS;V P(G+1,0.);double gg=0;
    for(auto&t:st){int b=t.k.size()-1;
     for(int i=0;i<b;i++){int w=min(b,2*kk+1),a=min(max(0,i-kk),b-w);int u=t.k[a],v=t.k[a+w];double z=0;
      if(v>u&&(b>1||t.sg)){double w=(v-u)*d,m=(u+v)*d/2,q=A[v]-A[u];z=12*(M[v]-M[u]-m*q)/(w*w*w)*t.sg;z=max(0.,z+se*sqrt(12*q/n)/(w*w))*t.sg;}
      for(int j=t.k[i];j<t.k[i+1];j++){P[j+1]=P[j]+d*(gg+z*d/2);gg+=z*d;}}}
    return P;}};};
  const vector<int>ks{3,5,8,12,20,1000};
  for(double rad:{1.,.5}){auto a=mk(N,n,rad);string tag=" r="+to_string(rad).substr(0,3);put("string"+tag,a.e);
   out<<dn<<","<<n<<","<<q<<",#pieces"<<tag<<","<<a.parts<<","<<a.e.size()-1<<"\n";
   if(!all){int kk=lround(pow(n,1/6.));for(int data:{0,1})for(int z:{0,1,2})put(string(data?"data":"string")+"+"+to_string(z)+tag,fit(N,a.P(kk,data,z)));continue;}
   vector<V>NN;vector<Str>as;for(int l=0;l<A;l++){V M(G+1,0.);int m=0;for(int i=0;i<G;i++)m+=k[i]-kf[l][i];
    for(int i=0;i<G;i++)M[i+1]=M[i]+(k[i]-kf[l][i])/(double)m;NN.push_back(M);}
   for(int l=0;l<A;l++)as.push_back(mk(NN[l],n*(A-1.)/A,rad));
   for(int data:{0,1})for(double se:{0.,1.}){string nm=string(data?"data":"string")+(se?"+1":"");double bs=1e300;vector<int>be;
    for(int kk:ks){auto e=fit(N,a.P(kk,data,se));if(kk<1000)put(nm+" k="+to_string(kk)+tag,e);
     double cv=0;for(int l=0;l<A;l++){auto f=fit(NN[l],as[l].P(kk,data,se));for(size_t i=1;i<f.size();i++){double D=NN[l][f[i]]-NN[l][f[i-1]],h=D*inv[f[i]-f[i-1]],t=0;
      for(int j=f[i-1];j<f[i];j++)t+=kf[l][j];cv+=h*D/A-2*h*t/n;}}
     if(cv<bs)bs=cv,be=e;}
    put(nm+" cv"+tag,be);}}
 }}
