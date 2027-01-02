// What does a wrong derivative cost? Local model: target x^s/s!, white noise, separate pieces of order s, cells of at most cap units. Length T, mesh 1/K.
// The pieces are those closest to t x^s/s!. Prints, per unit of length: loss of the oracle (t=1), then for each t the excess loss over it, and the compromise (loss that every choice of cuts
// must have in sum for the two targets, beyond the two optima, divided by 2), all divided by the loss of the oracle; in brackets the standard error.
#include <bits/stdc++.h>
using namespace std;
int main(int c,char**v){int s=atoi(v[1]),T=atoi(v[2]),K=atoi(v[3]);double cap=atof(v[4]);int R=atoi(v[5]);mt19937_64 r(atoi(v[6]));normal_distribution<double>Z;int G=T*K,C=min(G,(int)(cap*K));double d=1./K;
 vector<double>ts{.5,.75,.9,1.1,1.25,1.5,2};vector<vector<double>>A(ts.size()),Q(ts.size());vector<double>L;double cs=s==1?1/12.:1/720.;
 for(int rep=0;rep<R;rep++){vector<double>W(G+1,0),X(G+1,0);for(int i=0;i<G;i++){double a=Z(r)*sqrt(d),b=Z(r)*sqrt(d*d*d/12);W[i+1]=W[i]+a;X[i+1]=X[i]+(i+.5)*d*a+b;}
  // on a cell the fit is P(target)+P(noise). For the target t the squared distance is |Pnoise|^2+2(1-t)<P noise, P tau>+(1-t)^2|P tau|^2+t^2 bias, up to what does not depend on the cuts
  auto run=[&](double t){vector<double>B(G+1,1e300),L1(G+1,0);B[0]=0;for(int j=1;j<=G;j++)for(int i=max(0,j-C);i<j;i++){double h=(j-i)*d,M=(i+j)*d/2-T/2.,w=W[j]-W[i],y=X[j]-X[i]-(M+T/2.)*w,e0=w/sqrt(h),e1=s>1?y*sqrt(12/(h*h*h)):0;
    double m0=s==1?sqrt(h)*M:sqrt(h)*(M*M+h*h/12)/2,m1=s==1?0:M*sqrt(h*h*h/12),b=cs*pow(h,2*s+1);
    // distance from g=P(tau)+P(noise) to t tau: |P noise+(1-t)P tau|^2+t^2 b
    double u0=e0+(1-t)*m0,u1=e1+(1-t)*m1,y2=B[i]+u0*u0+u1*u1+t*t*b;if(y2<B[j]){B[j]=y2;L1[j]=L1[i]+e0*e0+e1*e1+b;}}return make_pair(B[G],L1[G]);};
  double V=run(1).first;L.push_back(V/T);
  for(size_t k=0;k<ts.size();k++){double t=ts[k];auto a=run(t);double m=run((1+t)/2).first;
   // D_1(H)+D_t(H) >= 2V((1+t)/2)-V(1)-V(t) with V the criterion |g|^2-2<g,t tau> = distance - t^2|tau|^2
   double tt=0;{double l=T/2.;tt=s==1?2*l*l*l/3:2*pow(l,5)/5/4;}double u=(1+t)/2;A[k].push_back((a.second-V)/T);Q[k].push_back((2*(m-u*u*tt)-(V-tt)-(a.first-t*t*tt))/2/T);}}
 auto mean=[](const vector<double>&x){double a=0;for(double y:x)a+=y;return a/x.size();};auto se=[&](const vector<double>&x){double m=mean(x),a=0;for(double y:x)a+=(y-m)*(y-m);return sqrt(a/x.size()/(x.size()-1));};
 double o=mean(L);printf("s=%d T=%d mesh 1/%d cap %g paths %d: oracle %.3f (%.3f)\n",s,T,K,cap,R,o,se(L));
 for(size_t k=0;k<ts.size();k++)printf("  t=%.2f excess %.3f (%.3f) compromise %.3f (%.3f)\n",ts[k],mean(A[k])/o,se(A[k])/o,mean(Q[k])/o,se(Q[k])/o);}
