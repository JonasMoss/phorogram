// f(x)=1+cos(pi x)/2 on [0,1]. Reflected Gaussian kernel pilot through the cosine series of the binned sample.
// Bins are capped at W=30G/T cells (no fit reached this in the referee's check).
// Exact minimizers on G cells by dynamic programming, for oracle and pilot, same sample.
#include <bits/stdc++.h>
using namespace std; typedef long double D;
int W;
vector<char> fit(const vector<double>&N,const vector<double>&g){int G=N.size();vector<double>S(G+1,0),A(G+1,0);
 for(int i=0;i<G;i++){S[i+1]=S[i]+N[i];A[i+1]=A[i]+g[i];}
 // S: empirical minus uniform mass is handled by centering the pilot: same minimizer
 vector<double>V(G+1,1e300);vector<int>P(G+1,0);V[0]=0;
 for(int j=1;j<=G;j++)for(int i=max(0,j-W);i<j;i++){double s=S[j]-S[i],h=s*G/(j-i);double c=V[i]+h*s-2*h*(A[j]-A[i]);if(c<V[j]){V[j]=c;P[j]=i;}}
 vector<char>K(G+1,0);for(int j=G;j>0;j=P[j])K[j]=1;return K;}
int main(int c,char**v){double n=atof(v[1]);int G=atoi(v[2]);int reps=atoi(v[3]);W=max(50,(int)(30*G/cbrt(n)));mt19937_64 r(atoi(v[4]));vector<double> cs;for(int i=5;i<c;i++)cs.push_back(atof(v[i]));
 vector<double>p(G);for(int i=0;i<G;i++)p[i]=1.0/G+(sin(M_PI*(i+1)/G)-sin(M_PI*i/G))/(2*M_PI);
 int q=cs.size();vector<double>m(q,0),d(q,0);double mo=0;vector<double>m0s;vector<vector<double>>ms(q);
 for(int t=0;t<reps;t++){vector<double>N(G);long left=(long)n;double pl=1;
  for(int i=0;i<G;i++){long k=i==G-1?left:binomial_distribution<long>(left,min(1.0,p[i]/pl))(r);N[i]=k/n;left-=k;pl-=p[i];}
  auto K0=fit(N,p);double m0=0;for(char k:K0)m0+=k;mo+=m0;m0s.push_back(m0);
  for(int a=0;a<q;a++){double b=cs[a]*pow(n,-0.2);int J=min(G-1,(int)ceil(6/(M_PI*b)));vector<double>g(G,1.0/G);
   for(int j=1;j<=J;j++){double w=0;for(int i=0;i<G;i++)w+=N[i]*cos(M_PI*j*(i+.5)/G);double s=sin(M_PI*j*.5/G)/(M_PI*j*.5/G);w/=s;w*=exp(-.5*pow(M_PI*j*b,2));
    for(int i=0;i<G;i++)g[i]+=2*w*cos(M_PI*j*(i+.5)/G)*s/G;}
   auto K=fit(N,g);double x=0,y=0;for(int i=0;i<=G;i++){x+=K[i];y+=K[i]!=K0[i];}m[a]+=x;d[a]+=y;ms[a].push_back(x);}}
 for(int a=0;a<q;a++){double R=m[a]/mo,v=0;for(int t=0;t<reps;t++)v+=pow(ms[a][t]-R*m0s[t],2);double se=sqrt(v/(reps-1)*reps)/mo;printf("n=%.0e G=%5d G/n^(1/3)=%6.2f b=%.2fn^-.2 nb3=%7.1f | oracle %7.1f pilot %7.1f ratio %.3f (se %.3f)  different knots/(sum of both) %.3f\n",n,G,G/cbrt(n),cs[a],pow(cs[a],3)*pow(n,.4),mo/reps,m[a]/reps,R,se,d[a]/(mo+m[a]));}}
