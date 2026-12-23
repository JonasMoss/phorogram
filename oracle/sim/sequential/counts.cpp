// cost per unit length in the Gaussian model on a mesh with r cells per unit: optimum, greedy merging, greedy splitting,
// local search, blocks, rolling look-ahead. ./rules r len seconds seed
#include <bits/stdc++.h>
using namespace std;typedef vector<int> VI;typedef vector<float> VF;
int r;double h;VF W;inline double co(int i,int j){double L=(j-i)*h,w=W[j]-W[i];return L*L*L/12+w*w/L;}
double tot(const VI&K){double s=0;for(size_t i=1;i<K.size();i++)s+=co(K[i-1],K[i]);return s;}
VI opt(int a,int b){int m=b-a,B=min(m,7*r);static VF q,il;if((int)il.size()<7*r+1||q.empty()){q.assign(7*r+1,0);il=q;for(int l=1;l<=7*r;l++){float L=l*h;q[7*r-l]=L*L*L/12;il[7*r-l]=1/L;}}
 VF V(m+1);VI P(m+1);V[0]=0;for(int j=1;j<=m;j++){int lo=max(0,j-B),n=j-lo;float u=W[a+j],mi=1e30f;const float*c=&q[7*r-n],*d=&il[7*r-n],*v=&V[lo],*w=&W[a+lo];
  #pragma omp simd reduction(min:mi)
  for(int i=0;i<n;i++){float x=u-w[i],y=v[i]+c[i]+x*x*d[i];mi=mi<y?mi:y;}
  V[j]=mi;for(int i=n-1;i>=0;i--){float x=u-w[i];if(v[i]+c[i]+x*x*d[i]<=mi*(1+1e-6f)+1e-9f){P[j]=lo+i;break;}}}
 VI K;for(int j=m;j>0;j=P[j])K.push_back(a+j);K.push_back(a);reverse(K.begin(),K.end());return K;}
VI merge(int M){VI L(M+1),R(M+1);vector<char>al(M+1,1);for(int i=0;i<=M;i++){L[i]=i-1;R[i]=i+1;}typedef tuple<double,int,int,int>T;priority_queue<T,vector<T>,greater<T>>Q;
 auto push=[&](int k){if(k>0&&k<M)Q.push({co(L[k],R[k])-co(L[k],k)-co(k,R[k]),k,L[k],R[k]});};for(int k=1;k<M;k++)push(k);
 while(!Q.empty()){auto[d,k,l,x]=Q.top();Q.pop();if(!al[k]||L[k]!=l||R[k]!=x)continue;if(d>=0)break;al[k]=0;R[l]=x;L[x]=l;push(l);push(x);}
 VI K;for(int k=0;k<=M;k=R[k])K.push_back(k);return K;}
void split(int a,int b,VI&K){double c=co(a,b),be=c;int s=-1;for(int k=a+1;k<b;k++){double y=co(a,k)+co(k,b);if(y<be-1e-9){be=y;s=k;}}if(s<0){K.push_back(b);return;}split(a,s,K);split(s,b,K);}
VI local(VI K){bool ch=true;while(ch){ch=false;for(size_t i=1;i+1<K.size();){int a=K[i-1],b=K[i+1];double cur=co(a,K[i])+co(K[i],b),be=co(a,b);int s=-1;for(int k=a+1;k<b;k++){double y=co(a,k)+co(k,b);if(y<be-1e-9){be=y;s=k;}}if(be<cur-1e-7){ch=true;if(s<0){K.erase(K.begin()+i);continue;}K[i]=s;}i++;}
  VI N{K[0]};for(size_t i=1;i<K.size();i++){double be=co(K[i-1],K[i])-1e-7;int s=-1;for(int k=K[i-1]+1;k<K[i];k++){double y=co(K[i-1],k)+co(k,K[i]);if(y<be){be=y;s=k;}}if(s>=0){N.push_back(s);ch=true;}N.push_back(K[i]);}K=N;}return K;}
int main(int c,char**v){r=atoi(v[1]);h=1./r;int len=atoi(v[2]),M=len*r;double sec=atof(v[3]);mt19937_64 g(atoi(v[4]));normal_distribution<float>Z;W.resize(M+1);map<string,array<double,3>>S;map<string,array<double,4>>N;int n=0;auto t0=chrono::steady_clock::now();
 while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<sec){n++;W[0]=0;for(int i=1;i<=M;i++)W[i]=W[i-1]+sqrt(h)*Z(g);VI KO=opt(0,M);double o=tot(KO)/len;map<string,int>dum;auto C=[&](string s,const VI&K){auto&e=N[s];double c=K.size()-1,b1=0,b5=0;for(size_t i=1;i<K.size();i++){double L=(K[i]-K[i-1])*h;b1+=L>.1;b5+=L>.5;}e[0]+=c/len;e[1]+=c*c/len/len;e[2]+=b1/len;e[3]+=b5/len;};C("optimum",KO);
  auto add=[&](string s,double x){auto&e=S[s];e[0]+=x;e[1]+=x*x;e[2]++;};add("optimum",o);auto A=[&](string s,const VI&K){C(s,K);add(s,tot(K)/len-o);};
  VI m=merge(M);A("merging",m);A("merging+local",local(m));VI K{0};split(0,M,K);A("splitting",K);A("splitting+local",local(K));
  for(int T:{2,4,8,16}){VI B{0};for(int a=0;a<M;a+=T*r){VI x=opt(a,min(M,a+T*r));B.insert(B.end(),x.begin()+1,x.end());}A("blocks "+to_string(T),B);}
  for(double l:{1.,2.,3.,4.,6.}){VI B{0};int a=0;while(a<M){VI x=opt(a,min(M,a+int(l*r)));a=x[1];B.push_back(a);}char s[30];sprintf(s,"look-ahead %g",l);A(s,B);}}
 for(auto&[k,e]:N){double m=e[0]/n;printf("%-16s r=%d paths %d bins/unit %.3f +- %.3f  /sqrt(r) %.4f  longer than .1: %.3f  .5: %.3f\n",k.c_str(),r,n,m,sqrt((e[1]/n-m*m)/n),m/sqrt(r),e[2]/n,e[3]/n);}}
